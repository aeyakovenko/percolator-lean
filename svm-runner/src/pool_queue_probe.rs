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
        P::front(delay, kind, None)
    }
    /// `front`: the share of the insurance fund the market may lend to winners, in basis points.
    fn front(delay: u64, kind: u8, front: Option<u16>) -> P {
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
            1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0, front, ia, ba),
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

/// A solvent loser's loan is repaid during the wind-down, even if nobody refreshed them: nothing is still lent at
/// resolution.
/// `settle_first`: refresh the loser before the wind-down (the control).
fn lent_then_resolved(settle_first: bool) -> (u64, u64) {
    let mut p = P::front(D, 0, Some(10_000));
    let a = p.lp(100 * U);
    let mut t = Vec::new();
    for dep in [200 * U, 1000 * U] {
        let kp = Keypair::new();
        p.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut p.svm, &p.mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(&mut p.svm, &p.prog, PFL_SIZE);
        send_ok(&mut p.svm, ix_init_portfolio(p.prog, p.dex, pfl, kp.pubkey()), &p.payer, &[&p.payer, &kp]);
        send_ok(&mut p.svm, ix_deposit_collateral(p.prog, p.dex, pfl, kp.pubkey(), tok, p.mint, p.vault,
            TOKEN_PROGRAM_ID, dep), &p.payer, &[&p.payer, &kp]);
        t.push((kp, pfl));
    }
    let ix = ix_trade(p.prog, p.dex, p.mkt, t[0].1, t[0].0.pubkey(), t[1].1, t[1].0.pubkey(), 0, 10 * U);
    send_ok(&mut p.svm, ix, &p.payer, &[&p.payer, &t[0].0, &t[1].0]);
    let admin = p.admin.insecure_clone();
    let (prog, mkt, dex) = (p.prog, p.mkt, p.dex);
    step_oracle(&mut p.svm, prog, mkt, &admin, 108 * U, &p.payer);
    let tag = if settle_first { "loser refreshed first" } else { "loser never refreshed" };
    let show = |p: &P, what: &str| println!("RESULT p6 [{tag}] {what}: insurance {} fronted {} status {}",
        read_u64(&p.svm, &p.mkt, MKT_INSURANCE), read_u64(&p.svm, &p.mkt, MKT_INS_FRONTED),
        read_u8(&p.svm, &p.mkt, MKT_STATUS));
    let mut go = |p: &mut P, ix: Instruction, what: &str| {
        p.svm.expire_blockhash();
        let r = send_ixs_try(&mut p.svm, &[ix], &p.payer, &[&p.payer]);
        println!("RESULT p6 [{tag}] {what}: {}", r.map(|_| "ok".to_string()).unwrap_or_else(|e|
            e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap_or("?").to_string()));
    };
    go(&mut p, ix_refresh_leg(prog, dex, mkt, t[0].1, false), "winner refresh");
    show(&p, "after the winner");
    if settle_first {
        go(&mut p, ix_refresh_leg(prog, dex, mkt, t[1].1, false), "loser refresh");
        show(&p, "after the loser");
    }
    // Nobody has published a price for longer than the market allows: anybody may start the wind-down.
    let now = get_slot(&p.svm);
    p.at(now + 600);
    send_ok(&mut p.svm, ix_start_wind_down(p.prog, p.mkt, admin.pubkey()), &p.payer, &[&p.payer, &admin]);
    let now = get_slot(&p.svm);
    p.at(now + 100);
    for i in [0usize, 1] {
        let ix = ix_clear_dead_leg(prog, dex, mkt, t[i].1);
        go(&mut p, ix, ["clear winner leg", "clear loser leg"][i]);
    }
    let ix = ix_resolve_market(prog, p.dex, mkt);
    go(&mut p, ix, "resolve");
    show(&p, "resolved");
    let capital = read_u64(&p.svm, &t[1].1, 88);
    println!("RESULT p6 [{tag}] loser capital {capital} locked {}", read_u64(&p.svm, &t[1].1, 16));
    println!("RESULT p6 [{tag}] insurance holder asks: {}", p.request(&a, p.shares(&a)));
    let now = get_slot(&p.svm);
    p.at(now + D);
    let before = token_amount(&p.svm, &a.tok);
    println!("RESULT p6 [{tag}] insurance holder takes all: {}", p.withdraw(&a, p.shares(&a)));
    let paid = token_amount(&p.svm, &a.tok) - before;
    println!("RESULT p6 [{tag}] insurance holder paid {paid}");
    let loser = t[1].0.insecure_clone();
    let tok = create_tok_acc(&mut p.svm, &p.mint, &loser.pubkey(), 0);
    let ix = ix_withdraw_collateral(p.prog, p.dex, t[1].1, loser.pubkey(), tok, p.mint, p.vault,
        TOKEN_PROGRAM_ID, capital);
    p.svm.expire_blockhash();
    let r = send_ixs_try(&mut p.svm, &[ix], &p.payer, &[&p.payer, &loser]).is_ok();
    println!("RESULT p6 [{tag}] loser withdraws: {r}, tokens {}", token_amount(&p.svm, &tok));
    assert!(r);
    (paid, token_amount(&p.svm, &tok))
}

#[test]
fn pool_queue_p6_lent_insurance_and_resolution() {
    // The holder gets everything but the 1000 locked shares, and the loser pays the 80 either way.
    assert_eq!(lent_then_resolved(true), (99_999_000, 920 * U));
    assert_eq!(lent_then_resolved(false), (99_999_000, 920 * U));
}

/// A queued exit that lands while the market has lent is paid from the cash only; the repayment then belongs to
/// whoever stayed. Anyone can choose the order, because refreshing a portfolio needs no signature.
/// `lend`: the winner is refreshed before the exit. `floor`: the exit names a least payout.
fn exit_around_a_loan(lend: bool, floor: bool) -> (u64, u64, String) {
    let mut p = P::front(D, 0, Some(10_000));
    let a = p.lp(100 * U);
    let b = p.lp(100 * U);
    let mut t = Vec::new();
    for dep in [200 * U, 1000 * U] {
        let kp = Keypair::new();
        p.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut p.svm, &p.mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(&mut p.svm, &p.prog, PFL_SIZE);
        send_ok(&mut p.svm, ix_init_portfolio(p.prog, p.dex, pfl, kp.pubkey()), &p.payer, &[&p.payer, &kp]);
        send_ok(&mut p.svm, ix_deposit_collateral(p.prog, p.dex, pfl, kp.pubkey(), tok, p.mint, p.vault,
            TOKEN_PROGRAM_ID, dep), &p.payer, &[&p.payer, &kp]);
        t.push((kp, pfl));
    }
    let ix = ix_trade(p.prog, p.dex, p.mkt, t[0].1, t[0].0.pubkey(), t[1].1, t[1].0.pubkey(), 0, 10 * U);
    send_ok(&mut p.svm, ix, &p.payer, &[&p.payer, &t[0].0, &t[1].0]);
    let sh = p.shares(&a);
    assert_eq!(p.request(&a, sh), "ok");
    let admin = p.admin.insecure_clone();
    let (prog, mkt, dex) = (p.prog, p.mkt, p.dex);
    let now = get_slot(&p.svm);
    p.at(now + D);
    step_oracle(&mut p.svm, prog, mkt, &admin, 108 * U, &p.payer);
    let refresh = |p: &mut P, i: usize| {
        p.svm.expire_blockhash();
        send_ok(&mut p.svm, ix_refresh_leg(prog, dex, mkt, t[i].1, false), &p.payer, &[&p.payer]);
    };
    if lend {
        refresh(&mut p, 0);
    }
    let before = (token_amount(&p.svm, &a.tok), token_amount(&p.svm, &b.tok));
    let mut ix = ix_ins_withdraw(p.ins, p.pool, a.rec, a.kp.pubkey(), p.dex, p.mkt, a.tok, p.mint, p.vault,
        TOKEN_PROGRAM_ID, p.prog, sh);
    if floor {
        ix.data.extend_from_slice(&(99 * U).to_le_bytes());
    }
    let r = p.run(ix, &a);
    if !lend {
        refresh(&mut p, 0);
    }
    refresh(&mut p, 1);
    let rest = p.shares(&b);
    assert_eq!(p.request(&b, rest), "ok");
    let now = get_slot(&p.svm);
    p.at(now + D);
    assert_eq!(p.withdraw(&b, rest), "ok");
    (token_amount(&p.svm, &a.tok) - before.0, token_amount(&p.svm, &b.tok) - before.1, r)
}

#[test]
fn pool_queue_p7_exit_while_the_market_has_lent() {
    for (lend, floor) in [(false, false), (true, false), (true, true)] {
        let (a, b, r) = exit_around_a_loan(lend, floor);
        println!("RESULT p7 lend-before-exit {lend} floor {floor}: exit {r}, requester got {a}, other got {b}");
        let want = match (lend, floor) {
            (false, _) => (99_999_000, 100 * U),
            (true, false) => (59_999_400, 139_999_200),
            (true, true) => (0, 100 * U),
        };
        assert_eq!((a, b), want);
    }
}

/// The loser cannot repay all of it, so insurance is still lent when the market is resolved.
/// A asked to leave before the loan, B did not. `a_first`: A leaves before the resolution (else after).
fn written_off(a_first: bool) {
    let mut p = P::front(D, 0, Some(10_000));
    let a = p.lp(100 * U);
    let b = p.lp(100 * U);
    let mut t = Vec::new();
    for dep in [200 * U, 100 * U] {
        let kp = Keypair::new();
        p.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut p.svm, &p.mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(&mut p.svm, &p.prog, PFL_SIZE);
        send_ok(&mut p.svm, ix_init_portfolio(p.prog, p.dex, pfl, kp.pubkey()), &p.payer, &[&p.payer, &kp]);
        send_ok(&mut p.svm, ix_deposit_collateral(p.prog, p.dex, pfl, kp.pubkey(), tok, p.mint, p.vault,
            TOKEN_PROGRAM_ID, dep), &p.payer, &[&p.payer, &kp]);
        t.push((kp, pfl, tok));
    }
    let ix = ix_trade(p.prog, p.dex, p.mkt, t[0].1, t[0].0.pubkey(), t[1].1, t[1].0.pubkey(), 0, 10 * U);
    send_ok(&mut p.svm, ix, &p.payer, &[&p.payer, &t[0].0, &t[1].0]);
    let sh = p.shares(&a);
    assert_eq!(p.request(&a, sh), "ok");
    let admin = p.admin.insecure_clone();
    let (prog, mkt, dex) = (p.prog, p.mkt, p.dex);
    let now = get_slot(&p.svm);
    p.at(now + D);
    step_oracle(&mut p.svm, prog, mkt, &admin, 115 * U, &p.payer);
    let buckets = |p: &P| (read_u64(&p.svm, &p.mkt, MKT_INSURANCE), read_u64(&p.svm, &p.mkt, MKT_INS_FRONTED));
    let go = |p: &mut P, ix: Instruction| {
        p.svm.expire_blockhash();
        send_ok(&mut p.svm, ix, &p.payer, &[&p.payer]);
    };
    go(&mut p, ix_refresh_leg(prog, dex, mkt, t[0].1, false));
    println!("RESULT p8 [{a_first}] after the winner: insurance, lent {:?}", buckets(&p));
    let now = get_slot(&p.svm);
    p.at(now + 600);
    let ix = ix_start_wind_down(prog, mkt, admin.pubkey());
    send_ok(&mut p.svm, ix, &p.payer, &[&p.payer, &admin]);
    let now = get_slot(&p.svm);
    p.at(now + 100);
    go(&mut p, ix_clear_dead_leg(prog, dex, mkt, t[0].1));
    go(&mut p, ix_clear_dead_leg(prog, dex, mkt, t[1].1));
    let lent = buckets(&p);
    println!("RESULT p8 [{a_first}] before resolve: insurance, lent {lent:?}");
    assert!(lent.1 > 0, "the state under test was not reached");
    let start = (token_amount(&p.svm, &a.tok), token_amount(&p.svm, &b.tok));
    if a_first {
        assert_eq!(p.withdraw(&a, sh), "ok");
    }
    go(&mut p, ix_resolve_market(prog, dex, mkt));
    println!("RESULT p8 [{a_first}] resolved: insurance, lent {:?}", buckets(&p));
    println!("RESULT p8 [{a_first}] deposit after resolution: {}", p.top_up(&b, U));
    if !a_first {
        assert_eq!(p.withdraw(&a, sh), "ok");
    }
    let rest = p.shares(&b);
    println!("RESULT p8 [{a_first}] B without a request: {}", p.withdraw(&b, rest));
    assert_eq!(p.request(&b, rest), "ok");
    let now = get_slot(&p.svm);
    p.at(now + D);
    assert_eq!(p.withdraw(&b, rest), "ok");
    println!("RESULT p8 [{a_first}] A got {}, B got {}", token_amount(&p.svm, &a.tok) - start.0,
        token_amount(&p.svm, &b.tok) - start.1);
    // 50 is written off; each holder bears half, whichever side of the resolution they leave on.
    assert_eq!((token_amount(&p.svm, &a.tok) - start.0, token_amount(&p.svm, &b.tok) - start.1),
        (74_999_250, 75 * U));
    // Every trader takes everything out: the exchange must cover it.
    for (i, (kp, pfl, tok)) in t.iter().enumerate() {
        let capital = read_u64(&p.svm, pfl, 88);
        let ix = ix_withdraw_collateral(p.prog, p.dex, *pfl, kp.pubkey(), *tok, p.mint, p.vault,
            TOKEN_PROGRAM_ID, capital);
        p.svm.expire_blockhash();
        let r = send_ixs_try(&mut p.svm, &[ix], &p.payer, &[&p.payer, kp]).is_ok();
        println!("RESULT p8 [{a_first}] trader {i} withdraws capital {capital}: {r}, tokens {}",
            token_amount(&p.svm, tok));
        assert!(capital == 0 || r);
    }
    println!("RESULT p8 [{a_first}] left in the exchange vault {}", token_amount(&p.svm, &p.vault));
    assert_eq!((token_amount(&p.svm, &t[0].2), token_amount(&p.svm, &p.vault)), (350 * U, 750));
}

#[test]
fn pool_queue_p8_lent_insurance_written_off_at_resolution() {
    written_off(true);
    written_off(false);
}
