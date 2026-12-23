//! Can a stranger keep the insurance lent, so that a holder who names a least payout is refused for ever?
use super::*;

const U: u64 = 1_000_000;
const D: u64 = 1_000;

struct W {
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
    rec: Address,
    holder: Keypair,
    tok: Address,
}

impl W {
    /// An insurance pool of 200 (the holder has half) on a market that may lend all of it.
    fn new() -> W {
        let mut svm = mainnet_svm();
        let (prog, ins) = (Address::new_unique(), Address::new_unique());
        let load = |n: &str| std::fs::read(repo_root().join("build").join(n)).unwrap();
        svm.add_program(prog, &load("percolator.so")).unwrap();
        svm.add_program(ins, &load("insurance_module.so")).unwrap();
        set_slot(&mut svm, 100);
        let (payer, admin, holder) = (Keypair::new(), Keypair::new(), Keypair::new());
        for kp in [&payer, &admin, &holder] {
            svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
        }
        let mint = Address::new_unique();
        svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let dex = create_prog_acc(&mut svm, &prog, DEX_SIZE);
        let (vault, bump) = derive_dex_vault(&prog, &dex);
        send_ok(&mut svm, ix_init_dex(prog, dex, admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
            bump, 6, 0, SPL_TOKEN_RENT_MIN), &payer, &[&payer, &admin]);
        let mkt = create_prog_acc(&mut svm, &prog, MKT_SIZE);
        let (pool, pbump) = derive_pool_kind(&ins, &mkt, 0, D, 0);
        send_ok(&mut svm, ix_create_market_full_buf(prog, dex, mkt, mint, admin.pubkey(), admin.pubkey(), 100 * U,
            1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0, Some(10_000), Some(pool), None),
            &payer, &[&payer, &admin]);
        send_ok(&mut svm, ix_ins_init_pool_kind(ins, pool, payer.pubkey(), mkt, dex, mint, prog, pbump, 0,
            2_500_000, D, 0), &payer, &[&payer]);
        let mut w = W { svm, prog, ins, dex, mint, vault, mkt, pool, payer, admin, rec: Address::default(),
            holder, tok: Address::default() };
        for who in 0..2 {
            let kp = if who == 0 { w.holder.insecure_clone() } else { Keypair::new() };
            if who == 1 {
                w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
            }
            let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), 100 * U);
            let rec = create_prog_acc_kp(&mut w.svm, &w.ins, INS_REC_SIZE);
            let ix = ix_ins_deposit_signed(w.ins, w.pool, rec.pubkey(), kp.pubkey(), w.dex, w.mkt, tok, w.mint,
                w.vault, TOKEN_PROGRAM_ID, w.prog, 100 * U);
            send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &rec, &kp]);
            if who == 0 {
                w.rec = rec.pubkey();
                w.tok = tok;
            }
        }
        w
    }
    fn trader(&mut self, dep: u64) -> (Keypair, Address) {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(&mut self.svm, &self.prog, PFL_SIZE);
        send_ok(&mut self.svm, ix_init_portfolio(self.prog, self.dex, pfl, kp.pubkey()), &self.payer,
            &[&self.payer, &kp]);
        send_ok(&mut self.svm, ix_deposit_collateral(self.prog, self.dex, pfl, kp.pubkey(), tok, self.mint,
            self.vault, TOKEN_PROGRAM_ID, dep), &self.payer, &[&self.payer, &kp]);
        (kp, pfl)
    }
    fn trade(&mut self, long: &(Keypair, Address), short: &(Keypair, Address), qty: u64) {
        let ix = ix_trade(self.prog, self.dex, self.mkt, long.1, long.0.pubkey(), short.1, short.0.pubkey(), 0, qty);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &long.0, &short.0]);
    }
    /// The holder asks to take everything out, waits, and the price moves to `price`.
    fn ask_then_move(&mut self, price: u64) {
        let sh = self.shares();
        let ix = ix_ins_request_withdraw(self.ins, self.pool, self.rec, self.holder.pubkey(), self.mkt, sh);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &self.holder]);
        let now = get_slot(&self.svm);
        set_slot(&mut self.svm, now + D);
        let admin = self.admin.insecure_clone();
        let (prog, mkt) = (self.prog, self.mkt);
        step_oracle(&mut self.svm, prog, mkt, &admin, price, &self.payer);
    }
    fn shares(&self) -> u64 { read_u64(&self.svm, &self.rec, INS_REC_SHARES) }
    fn refresh(&self, pfl: Address) -> Instruction { ix_refresh_leg(self.prog, self.dex, self.mkt, pfl, false) }
    fn exit(&self, least: u64) -> Instruction {
        let mut ix = ix_ins_withdraw(self.ins, self.pool, self.rec, self.holder.pubkey(), self.dex, self.mkt, self.tok,
            self.mint, self.vault, TOKEN_PROGRAM_ID, self.prog, self.shares());
        ix.data.extend_from_slice(&least.to_le_bytes());
        ix
    }
    fn lent(&self) -> u64 { read_u64(&self.svm, &self.mkt, MKT_INS_FRONTED) }
    fn try_exit(&mut self, before: &[Instruction], least: u64) -> (Result<u64, String>, usize) {
        let mut ixs = before.to_vec();
        ixs.push(self.exit(least));
        self.svm.expire_blockhash();
        let holder = self.holder.insecure_clone();
        let msg = Message::new(&ixs, Some(&holder.pubkey()));
        let wire = legacy_tx_wire_bytes(&Transaction::new(&[&holder], msg, self.svm.latest_blockhash()));
        let had = token_amount(&self.svm, &self.tok);
        let r = send_ixs_try(&mut self.svm, &ixs, &holder, &[&holder]);
        let r = r.map(|_| token_amount(&self.svm, &self.tok) - had).map_err(|e| {
            e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap_or(&e).to_string()
        });
        (r, wire)
    }
}

/// The losing side is split into 40 portfolios, more than fit in one transaction, and a second winner is kept in
/// reserve to lend again in the middle of the holder's work.
#[test]
fn pool_loan_q1_stranger_splits_the_losing_side() {
    let mut w = W::new();
    let winners = [w.trader(100 * U), w.trader(100 * U)];
    let losers: Vec<_> = (0..40).map(|_| w.trader(10 * U)).collect();
    for (i, l) in losers.iter().enumerate() {
        w.trade(&winners[i / 20], l, U / 4);
    }
    w.ask_then_move(108 * U);
    let least = 99 * U;
    let ix = w.refresh(winners[0].1);
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
    let (r, _) = w.try_exit(&[], least);
    println!("RESULT q1 lent {} exit alone: {r:?}", w.lent());
    assert!(r.unwrap_err().contains("Custom(515)"));
    // How many refreshes fit beside the withdrawal, with the holder paying the fee and no other signer.
    let mut fit = 0;
    for k in 1..=40 {
        let mut ixs: Vec<_> = losers[..k].iter().map(|l| w.refresh(l.1)).collect();
        ixs.push(w.exit(least));
        let msg = Message::new(&ixs, Some(&w.holder.pubkey()));
        let tx = Transaction::new(&[&w.holder], msg, w.svm.latest_blockhash());
        if legacy_tx_wire_bytes(&tx) <= 1232 {
            fit = k;
        }
    }
    println!("RESULT q1 refreshes that fit with the withdrawal: {fit}");
    // First batch on its own.
    let batch: Vec<_> = losers[..20].iter().map(|l| w.refresh(l.1)).collect();
    w.svm.expire_blockhash();
    send_ixs_ok(&mut w.svm, &batch, &w.payer, &[&w.payer]);
    println!("RESULT q1 after 20 losers: lent {}", w.lent());
    // The stranger lends again with the winner kept back.
    let ix = w.refresh(winners[1].1);
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
    println!("RESULT q1 after the reserve winner: lent {}", w.lent());
    let rest: Vec<_> = losers[20..].iter().map(|l| w.refresh(l.1)).collect();
    let (first, second) = rest.split_at(rest.len() - fit.min(rest.len()));
    if !first.is_empty() {
        send_ixs_ok(&mut w.svm, first, &w.payer, &[&w.payer]);
    }
    let (r, wire) = w.try_exit(second, least);
    println!("RESULT q1 last batch with the withdrawal ({wire} bytes): {r:?}, lent {}", w.lent());
    assert!(r.unwrap() >= least);
    assert_eq!(w.lent(), 0);
}

/// A loser who cannot pay: the market is wound down, the unpaid part stays lent until resolution writes it off,
/// and the full amount is not paid again. This loss is real.
#[test]
fn pool_loan_q2_bad_debt_is_a_real_loss() {
    let mut w = W::new();
    let long = w.trader(200 * U);
    let short = w.trader(100 * U);
    w.trade(&long, &short, 10 * U);
    w.ask_then_move(115 * U);
    let ix = w.refresh(long.1);
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
    let liq_tok = create_tok_acc(&mut w.svm, &w.mint, &w.payer.pubkey(), 0);
    let ix = ix_liquidate_ext(w.prog, w.dex, w.mkt, short.1, liq_tok, w.mint, w.vault, TOKEN_PROGRAM_ID, 0, 0, None);
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
    println!("RESULT q2 after the liquidation: lent {} status {}", w.lent(), read_u8(&w.svm, &w.mkt, MKT_STATUS));
    assert_eq!((w.lent(), read_u8(&w.svm, &w.mkt, MKT_STATUS)), (50 * U, 1));
    let (full, _) = w.try_exit(&[], 99 * U);
    let (less, _) = w.try_exit(&[], 74 * U);
    println!("RESULT q2 exit naming 99: {full:?}; naming 74: {less:?}");
    assert!(full.unwrap_err().contains("Custom(515)"));
    assert_eq!(less.unwrap(), 74_999_250);
}
