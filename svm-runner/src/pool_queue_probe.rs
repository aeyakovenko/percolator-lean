//! Attacks on the sentence "within the next D slots no more shares can leave than are requested now"
//! (insurance pool with a withdraw delay D > 0, no expiry, one pending request per receipt).
use super::*;

const D: u64 = 50;
const U: u64 = 1_000_000;

struct P {
    svm: LiteSVM,
    prog: Address,
    ins: Address,
    dex: Address,
    mint: Address,
    vault: Address,
    mkt: Address,
    pool: Address,
    payer: Keypair,
    admin: Keypair,
    slot: u64,
}

struct Lp {
    kp: Keypair,
    tok: Address,
    rec: Address,
}

impl P {
    fn new() -> P {
        P::with(D, 0)
    }
    /// `kind` 0 = insurance pool, 1 = buffer pool.
    fn with(delay: u64, kind: u8) -> P {
        let mut svm = mainnet_svm();
        let (prog, ins) = (Address::new_unique(), Address::new_unique());
        let load = |n: &str| std::fs::read(repo_root().join("build").join(n)).unwrap();
        svm.add_program(prog, &load("percolator.so")).unwrap();
        svm.add_program(ins, &load("insurance_module.so")).unwrap();
        set_slot(&mut svm, 100);
        let (payer, admin) = (Keypair::new(), Keypair::new());
        for kp in [&payer, &admin] {
            svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        }
        let mint = Address::new_unique();
        svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let dex = create_prog_acc(&mut svm, &prog, DEX_SIZE);
        let (vault, bump) = derive_dex_vault(&prog, &dex);
        send_ok(&mut svm, ix_init_dex(prog, dex, admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
            bump, 6, 0, SPL_TOKEN_RENT_MIN), &payer, &[&payer, &admin]);
        let mkt = create_prog_acc(&mut svm, &prog, MKT_SIZE);
        let (pool, pbump) = derive_pool_kind(&ins, &mkt, 0, delay, kind);
        let (ia, ba) = if kind == 0 { (Some(pool), None) } else { (None, Some(pool)) };
        send_ok(&mut svm, ix_create_market_full_buf(prog, dex, mkt, mint, admin.pubkey(), admin.pubkey(), 100 * U,
            1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0, None, ia, ba),
            &payer, &[&payer, &admin]);
        send_ok(&mut svm, ix_ins_init_pool_kind(ins, pool, payer.pubkey(), mkt, dex, mint, prog, pbump, 0,
            2_500_000, delay, kind), &payer, &[&payer]);
        P { svm, prog, ins, dex, mint, vault, mkt, pool, payer, admin, slot: 100 }
    }
    fn at(&mut self, slot: u64) {
        self.slot = slot;
        set_slot(&mut self.svm, slot);
        self.svm.expire_blockhash();
    }
    fn lp(&mut self, amount: u64) -> Lp {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), 2 * amount);
        let rec_kp = create_prog_acc_kp(&mut self.svm, &self.ins, INS_REC_SIZE);
        let lp = Lp { kp, tok, rec: rec_kp.pubkey() };
        let ix = ix_ins_deposit_signed(self.ins, self.pool, lp.rec, lp.kp.pubkey(), self.dex, self.mkt, lp.tok,
            self.mint, self.vault, TOKEN_PROGRAM_ID, self.prog, amount);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &rec_kp, &lp.kp]);
        lp
    }
    /// "ok" or the program's error.
    fn run(&mut self, ix: Instruction, lp: &Lp) -> String {
        self.svm.expire_blockhash();
        send_ixs_try(&mut self.svm, &[ix], &self.payer, &[&self.payer, &lp.kp]).map(|_| "ok".to_string())
            .unwrap_or_else(|e| e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next())
                .unwrap().to_string())
    }
    fn request(&mut self, lp: &Lp, shares: u64) -> String {
        let ix = ix_ins_request_withdraw(self.ins, self.pool, lp.rec, lp.kp.pubkey(), self.mkt, shares);
        self.run(ix, lp)
    }
    fn cancel(&mut self, lp: &Lp) -> String {
        let ix = ix_ins_cancel_withdraw(self.ins, lp.rec, lp.kp.pubkey());
        self.run(ix, lp)
    }
    fn top_up(&mut self, lp: &Lp, amount: u64) -> String {
        let ix = ix_ins_deposit(self.ins, self.pool, lp.rec, lp.kp.pubkey(), self.dex, self.mkt, lp.tok, self.mint,
            self.vault, TOKEN_PROGRAM_ID, self.prog, amount);
        self.run(ix, lp)
    }
    fn withdraw(&mut self, lp: &Lp, shares: u64) -> String {
        let ix = ix_ins_withdraw(self.ins, self.pool, lp.rec, lp.kp.pubkey(), self.dex, self.mkt, lp.tok, self.mint,
            self.vault, TOKEN_PROGRAM_ID, self.prog, shares);
        self.run(ix, lp)
    }
    fn total(&self) -> u64 { read_u64(&self.svm, &self.pool, INS_POOL_TOTAL_SHARES) }
    fn shares(&self, lp: &Lp) -> u64 { read_u64(&self.svm, &lp.rec, INS_REC_SHARES) }
}

/// Observation at slot T with 30 of 100 requested: every way to get more out before T + D.
#[test]
fn pool_queue_p1_no_more_shares_than_requested_leave_before_t_plus_d() {
    for kind in [0u8, 1] {
        println!("RESULT p1 pool kind {kind}");
        let mut p = P::with(D, kind);

        let (a, b) = (p.lp(60 * U), p.lp(40 * U));
        p.at(110);
        assert_eq!(p.request(&a, 30 * U), "ok");
        p.at(200);
        let t = p.slot;
        let start = p.total();
        println!("RESULT p1 pending at T: 30000000 of {start}");
        println!("RESULT p1 second request on a pending receipt: {}", p.request(&a, 10 * U));
        println!("RESULT p1 withdraw more than pending: {}", p.withdraw(&a, 30 * U + 1));
        println!("RESULT p1 top up the queued receipt: {}", p.top_up(&a, 10 * U));
        println!("RESULT p1 then withdraw more than pending: {}", p.withdraw(&a, 30 * U + 1));
        let c = p.lp(20 * U);
        println!("RESULT p1 newcomer requests: {}", p.request(&c, p.shares(&c)));
        println!("RESULT p1 holder without a request withdraws: {}", p.withdraw(&b, U));
        println!("RESULT p1 holder without a request requests: {}", p.request(&b, p.shares(&b)));
        let before = p.total();
        println!("RESULT p1 pending receipt leaves in full at T: {}", p.withdraw(&a, 30 * U));
        assert_eq!(before - p.total(), 30 * U);
        println!("RESULT p1 the same owner asks again: {}", p.request(&a, p.shares(&a)));
        p.at(t + D - 1);
        let left = p.total();
        for (name, lp) in [("asked again", &a), ("newcomer", &c), ("late request", &b)] {
            println!("RESULT p1 slot T+D-1, {name}: {}", p.withdraw(lp, U));
        }
        assert_eq!(p.total(), left);
        p.at(t + D);
        for (name, lp) in [("asked again", &a), ("newcomer", &c), ("late request", &b)] {
            println!("RESULT p1 slot T+D, {name} (requested in slot T): {}", p.withdraw(lp, U));
        }
    }
}

/// Cancel and ask again cannot shorten the wait; a standing request is not refused at any later time.
#[test]
fn pool_queue_p2_cancel_restarts_and_a_request_never_lapses() {
    let mut p = P::new();
    let a = p.lp(60 * U);
    let b = p.lp(40 * U);
    assert_eq!(p.request(&a, p.shares(&a)), "ok");
    assert_eq!(p.request(&b, p.shares(&b)), "ok");
    p.at(100 + D);
    println!("RESULT p2 matured, cancel + ask again: {} {}", p.cancel(&a), p.request(&a, p.shares(&a)));
    println!("RESULT p2 withdraw right after: {}", p.withdraw(&a, U));
    p.at(100 + 100 * D);
    println!("RESULT p2 request made 100 delays ago: {}", p.withdraw(&b, p.shares(&b)));
}

/// A buffer pool behaves the same, also after the market is resolved.
#[test]
fn pool_queue_p3_buffer_pool_and_resolved_market() {
    for kind in [0u8, 1] {
        let mut p = P::with(D, kind);
        let a = p.lp(60 * U);
        let b = p.lp(40 * U);
        assert_eq!(p.request(&a, 30 * U), "ok");
        p.at(100 + D);
        p.at(100 + D + 600); // the market price is stale by now
        let admin = p.admin.insecure_clone();
        send_ok(&mut p.svm, ix_start_wind_down(p.prog, p.mkt, admin.pubkey()), &p.payer, &[&p.payer, &admin]);
        p.at(100 + D + 700);
        send_ok(&mut p.svm, ix_resolve_market(p.prog, p.dex, p.mkt), &p.payer, &[&p.payer]);
        // No position was ever opened, so resolution has no dust or orphan balances to sweep.
        println!("RESULT p3 kind {kind}: market status {}", read_u8(&p.svm, &p.mkt, MKT_STATUS));
        let (vault0, a0, b0) = (token_amount(&p.svm, &p.vault), token_amount(&p.svm, &a.tok), token_amount(&p.svm, &b.tok));
        println!("RESULT p3 kind {kind}: holder without a request withdraws: {}", p.withdraw(&b, U));
        println!("RESULT p3 kind {kind}: more than pending: {}", p.withdraw(&a, 30 * U + 1));
        println!("RESULT p3 kind {kind}: the pending amount: {}", p.withdraw(&a, 30 * U));
        let (got_a, got_b) = (token_amount(&p.svm, &a.tok) - a0, token_amount(&p.svm, &b.tok) - b0);
        println!("RESULT p3 kind {kind}: tokens paid: requester {got_a}, other holder {got_b}, vault lost {}",
            vault0 - token_amount(&p.svm, &p.vault));
        assert_eq!((got_a, got_b, vault0 - token_amount(&p.svm, &p.vault)), (30 * U, 0, 30 * U));
        println!("RESULT p3 kind {kind}: asks after resolution: {}, withdraws at once: {}",
            p.request(&b, U), p.withdraw(&b, U));
    }
}

/// Waiting time 0: there is no request and everything can leave at once.
#[test]
fn pool_queue_p4_waiting_time_zero() {
    let mut p = P::with(0, 0);
    let a = p.lp(60 * U);
    println!("RESULT p4 request on a D = 0 pool: {}", p.request(&a, U));
    println!("RESULT p4 withdraw everything in the deposit slot: {}", p.withdraw(&a, p.shares(&a)));
}

/// Resolution of a market that had positions and a bankrupt loser: what the queued holder gets.
#[test]
fn pool_queue_p5_resolved_market_that_had_positions() {
    let mut p = P::with(D, 0);
    let a = p.lp(60 * U);
    let b = p.lp(40 * U);
    let mut traders = Vec::new();
    for dep in [200 * U, 100 * U] {
        let kp = Keypair::new();
        p.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut p.svm, &p.mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(&mut p.svm, &p.prog, PFL_SIZE);
        send_ok(&mut p.svm, ix_init_portfolio(p.prog, p.dex, pfl, kp.pubkey()), &p.payer, &[&p.payer, &kp]);
        send_ok(&mut p.svm, ix_deposit_collateral(p.prog, p.dex, pfl, kp.pubkey(), tok, p.mint, p.vault,
            TOKEN_PROGRAM_ID, dep), &p.payer, &[&p.payer, &kp]);
        traders.push((kp, pfl));
    }
    // Long 10 units at 100 against a short with 100 USDC.
    let ix = ix_trade(p.prog, p.dex, p.mkt, traders[0].1, traders[0].0.pubkey(), traders[1].1,
        traders[1].0.pubkey(), 0, 10 * U);
    send_ok(&mut p.svm, ix, &p.payer, &[&p.payer, &traders[0].0, &traders[1].0]);
    assert_eq!(p.request(&a, 30 * U), "ok");
    let admin = p.admin.insecure_clone();
    let (prog, mkt) = (p.prog, p.mkt);
    step_oracle(&mut p.svm, prog, mkt, &admin, 115 * U, &p.payer);
    let show = |p: &P, what: &str| println!("RESULT p5 {what}: insurance {} fronted {} unpaid gains {} status {}",
        read_u64(&p.svm, &p.mkt, MKT_INSURANCE), read_u64(&p.svm, &p.mkt, MKT_INS_FRONTED),
        read_u64(&p.svm, &p.mkt, MKT_TOTAL_POS_PNL), read_u8(&p.svm, &p.mkt, MKT_STATUS));
    for i in [0usize, 1] {
        let pfl = traders[i].1;
        let ix = if i == 0 {
            ix_refresh_leg(p.prog, p.dex, p.mkt, pfl, false)
        } else {
            // the loser cannot pay: bankrupt close (Liquidate mode 0)
            let liq_tok = create_tok_acc(&mut p.svm, &p.mint, &p.payer.pubkey(), 0);
            ix_liquidate_ext(p.prog, p.dex, p.mkt, pfl, liq_tok, p.mint, p.vault, TOKEN_PROGRAM_ID, 0, 0, None)
        };
        send_ok(&mut p.svm, ix, &p.payer, &[&p.payer]);
        show(&p, ["winner refreshed", "loser closed"][i]);
    }
    if read_u8(&p.svm, &p.mkt, MKT_STATUS) == 0 {
        send_ok(&mut p.svm, ix_start_wind_down(p.prog, p.mkt, admin.pubkey()), &p.payer, &[&p.payer, &admin]);
    }
    let now = get_slot(&p.svm);
    p.at(now + 100);
    for i in [0usize, 1] {
        let ix = ix_clear_dead_leg(p.prog, p.dex, p.mkt, traders[i].1);
        p.svm.expire_blockhash();
        let r = send_ixs_try(&mut p.svm, &[ix], &p.payer, &[&p.payer]).is_ok();
        println!("RESULT p5 clear position {i}: {r}");
    }
    send_ok(&mut p.svm, ix_resolve_market(p.prog, p.dex, p.mkt), &p.payer, &[&p.payer]);
    show(&p, "resolved");
    let before = (token_amount(&p.svm, &a.tok), token_amount(&p.svm, &b.tok));
    println!("RESULT p5 holder without a request: {}", p.withdraw(&b, U));
    println!("RESULT p5 the pending amount: {}", p.withdraw(&a, 30 * U));
    println!("RESULT p5 paid: requester {}, other {}", token_amount(&p.svm, &a.tok) - before.0,
        token_amount(&p.svm, &b.tok) - before.1);
    show(&p, "after the payout");
    let ix = ix_claim_resolved(p.prog, p.dex, p.mkt, traders[0].1);
    println!("RESULT p5 winner claims afterwards: {}", send_ixs_try(&mut p.svm, &[ix], &p.payer, &[&p.payer]).is_ok());
    show(&p, "after the claim");
}
