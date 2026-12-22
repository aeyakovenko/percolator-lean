//! Does a stranger's Op 9 (`SettleMaturedWithdrawVault`) pay a vault depositor less when the vault
//! portfolio holds unclaimed gains (leg `posPnl`)?
//!
//! Every state is reached through instructions; only the external Pyth price account is written directly.
//! The price moves through the permissionless OracleAdapter crank.
use super::*;

const DELAY: u64 = 40;
const U: u64 = POS_SCALE;
const PYTH: &str = "rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ";
const FID: [u8; 32] = [0x71u8; 32];

struct W {
    svm: LiteSVM,
    prog: Address, adp_prog: Address, pv_prog: Address, amm_prog: Address,
    payer: Keypair, mint: Address, dex: Address, dex_vault: Address,
    feed: Address, m: Address, adp: Address, orac: Address,
    vault: Address, pda: Address, pfl: Address, amm: Address,
    alice: Keypair, alice_tok: Address, alice_rec: Address,
    vic: Keypair, vic_tok: Address, vic_rec: Address,
    stranger: Keypair,
    taker: Keypair, taker_pfl: Address,
    slot: u64,
    price: u64,
}

#[derive(Clone, Copy)]
struct Cfg { units: u64, taker_dep: u64, front_bps: Option<u16>, fee_bps: u64, taker_long: bool, alice: u64, cooldown: u64 }

impl Default for Cfg {
    fn default() -> Cfg {
        Cfg { units: 80, taker_dep: 10_000 * U, front_bps: None, fee_bps: 0, taker_long: false, alice: 9_000 * U,
            cooldown: 0 }
    }
}

fn load(name: &str) -> Vec<u8> {
    std::fs::read(crate::repo_root().join("build").join(name)).unwrap()
}

impl W {
    /// Alice 9000 and the victim 1000 in the vault; the taker opens `units` short, so the vault is long.
    fn new(units: u64, taker_dep: u64) -> W {
        W::cfg(Cfg { units, taker_dep, ..Cfg::default() })
    }

    fn cfg(c: Cfg) -> W {
        let Cfg { units, taker_dep, front_bps, fee_bps, taker_long, alice: alice_amount, cooldown } = c;
        let mut svm = mainnet_svm();
        let ids: Vec<Address> = (0..4).map(|_| Address::new_unique()).collect();
        let (prog, adp_prog, pv_prog, amm_prog) = (ids[0], ids[1], ids[2], ids[3]);
        svm.add_program(prog, &load("percolator.so")).unwrap();
        svm.add_program(adp_prog, &load("oracle_adapter.so")).unwrap();
        svm.add_program(pv_prog, &load("percolator_vault.so")).unwrap();
        svm.add_program(amm_prog, &load("oracle_amm_matcher.so")).unwrap();
        let slot = 100u64;
        set_slot(&mut svm, slot);
        let mut clk: Clock = svm.get_sysvar();
        clk.unix_timestamp = 1_760_000_000;
        svm.set_sysvar(&clk);
        let [payer, admin, alice, vic, stranger, taker] = std::array::from_fn(|_| Keypair::new());
        for kp in [&payer, &admin, &alice, &vic, &stranger, &taker] {
            svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        }
        let mint = Address::new_unique();
        svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
        let dex = create_prog_acc(&mut svm, &prog, DEX_SIZE);
        let (dex_vault, bump) = derive_dex_vault(&prog, &dex);
        send_ok(&mut svm, ix_init_dex(prog, dex, admin.pubkey(), mint, dex_vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
            bump, 6, 0, SPL_TOKEN_RENT_MIN), &payer, &[&payer, &admin]);

        let adp_kp = create_prog_acc_kp(&mut svm, &adp_prog, ADP_SIZE);
        let adp = adp_kp.pubkey();
        let (orac, orac_bump) = Address::find_program_address(&[b"orac", adp.as_ref()], &adp_prog);
        let feed = create_prog_acc(&mut svm, &Address::from_str_const(PYTH), 133);
        let m = create_prog_acc(&mut svm, &prog, MKT_SIZE);
        let mut w = W {
            svm, prog, adp_prog, pv_prog, amm_prog, payer, mint, dex, dex_vault, feed, m, adp, orac,
            vault: Address::default(), pda: Address::default(), pfl: Address::default(), amm: Address::default(),
            alice, alice_tok: Address::default(), alice_rec: Address::default(),
            vic, vic_tok: Address::default(), vic_rec: Address::default(),
            stranger, taker, taker_pfl: Address::default(), slot, price: 100 * U,
        };
        w.publish(100 * U);
        let recipient = (fee_bps > 0).then(|| admin.pubkey());
        send_ok(&mut w.svm, ix_create_market_full_ext(prog, dex, m, mint, orac, admin.pubkey(), 100 * U, 1000, 500, 50,
            fee_bps, 75, 1_000_000 * U, 10, 500, 1, recipient, 0, front_bps), &w.payer, &[&w.payer, &admin]);
        let m_id = read_u64(&w.svm, &m, 8);
        let mut ia = vec![0u8; 60];
        ia[0] = 0; ia[1] = orac_bump; ia[2] = 1;
        ia[4..12].copy_from_slice(&60u64.to_le_bytes());
        ia[12..20].copy_from_slice(&100u64.to_le_bytes());
        ia[28..60].copy_from_slice(&FID);
        send_ok(&mut w.svm, Instruction { program_id: adp_prog, accounts: vec![
            AccountMeta::new(adp, true), AccountMeta::new_readonly(admin.pubkey(), false),
            AccountMeta::new_readonly(prog, false), AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(feed, false),
        ], data: ia }, &w.payer, &[&w.payer, &adp_kp]);

        let vault_kp = create_prog_acc_kp(&mut w.svm, &pv_prog, PV_SIZE);
        w.vault = vault_kp.pubkey();
        let (pda, pv_bump) = Address::find_program_address(&[b"pvlt", w.vault.as_ref()], &pv_prog);
        w.pda = pda;
        w.pfl = create_prog_acc(&mut w.svm, &prog, PFL_SIZE);
        let fee_tok = create_tok_acc(&mut w.svm, &mint, &pda, 0);
        let mut init = ix_init_pv_vault(pv_prog, w.vault, w.payer.pubkey(), dex, w.pfl, pda, fee_tok, prog, amm_prog,
            pv_bump, 0, 20_000 * U, U, &[m_id]);
        init.data.extend_from_slice(&DELAY.to_le_bytes());
        send_ok(&mut w.svm, init, &w.payer, &[&w.payer, &vault_kp]);

        for (who, amount) in [(0, alice_amount), (1, 1_000 * U)] {
            let kp = if who == 0 { w.alice.insecure_clone() } else { w.vic.insecure_clone() };
            let tok = create_tok_acc(&mut w.svm, &mint, &kp.pubkey(), amount);
            let rec_kp = create_prog_acc_kp(&mut w.svm, &pv_prog, PV_REC_SIZE);
            let ix = with_fresh_pv_receipt(ix_deposit_pv_mkts(pv_prog, w.vault, rec_kp.pubkey(), kp.pubkey(), tok, dex,
                w.pfl, mint, dex_vault, TOKEN_PROGRAM_ID, prog, amount, &[]));
            send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &kp, &rec_kp]);
            if who == 0 { w.alice_tok = tok; w.alice_rec = rec_kp.pubkey(); }
            else { w.vic_tok = tok; w.vic_rec = rec_kp.pubkey(); }
        }

        let amm_kp = create_prog_acc_kp(&mut w.svm, &amm_prog, ORACLE_AMM_SIZE);
        w.amm = amm_kp.pubkey();
        let mut init_amm = ix_init_oracle_amm(amm_prog, w.amm, w.pfl, prog, feed, m, adp, 0, 1, m_id, 5, 2, 7, 5,
            10_000, 200 * U, 200 * U, 20_000, 60, 100, Some(FID));
        init_amm.data.extend_from_slice(&cooldown.to_le_bytes());
        send_ok(&mut w.svm, init_amm, &w.payer, &[&w.payer, &amm_kp]);
        send_ok(&mut w.svm, ix_set_pv_matcher(pv_prog, w.vault, w.payer.pubkey(), w.pfl, pda, prog, Some(w.amm), None),
            &w.payer, &[&w.payer, &vault_kp]);

        let taker = w.taker.insecure_clone();
        let ttok = create_tok_acc(&mut w.svm, &mint, &taker.pubkey(), taker_dep);
        w.taker_pfl = create_prog_acc(&mut w.svm, &prog, PFL_SIZE);
        send_ok(&mut w.svm, ix_init_portfolio(prog, dex, w.taker_pfl, taker.pubkey()), &w.payer, &[&w.payer, &taker]);
        send_ok(&mut w.svm, ix_deposit_collateral(prog, dex, w.taker_pfl, taker.pubkey(), ttok, mint, dex_vault,
            TOKEN_PROGRAM_ID, taker_dep), &w.payer, &[&w.payer, &taker]);
        w.tick(1, 100 * U);
        let trade = ix_trade_with_matcher(prog, dex, m, w.taker_pfl, taker.pubkey(), w.pfl, amm_prog, w.amm, Some(feed),
            0, taker_long, units * U, if taker_long { 102 * U } else { 98 * U });
        send_ok(&mut w.svm, trade, &w.payer, &[&w.payer, &taker]);
        w
    }

    /// The external oracle publishes a price (the only direct account write).
    fn publish(&mut self, price: u64) {
        let clk: Clock = self.svm.get_sysvar();
        let mut d = vec![0u8; 133];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = 1; d[41..73].copy_from_slice(&FID);
        d[73..81].copy_from_slice(&(price as i64).to_le_bytes());
        d[81..89].copy_from_slice(&50_000u64.to_le_bytes());
        d[89..93].copy_from_slice(&(-6i32).to_le_bytes());
        d[93..101].copy_from_slice(&clk.unix_timestamp.to_le_bytes());
        d[125..133].copy_from_slice(&clk.slot.to_le_bytes());
        self.svm.set_account(self.feed, Account { lamports: 10_000_000, data: d,
            owner: Address::from_str_const(PYTH), executable: false, rent_epoch: 0 }).unwrap();
        self.price = price;
    }

    /// Permissionless crank of the adapter into the market.
    fn crank_ix(&self) -> Instruction {
        Instruction { program_id: self.adp_prog, accounts: vec![
            AccountMeta::new_readonly(self.adp, false), AccountMeta::new(self.m, false),
            AccountMeta::new_readonly(self.feed, false), AccountMeta::new_readonly(self.orac, false),
            AccountMeta::new_readonly(self.prog, false),
        ], data: vec![1] }
    }

    fn tick(&mut self, by: u64, price: u64) {
        self.slot += by;
        set_slot(&mut self.svm, self.slot);
        self.publish(price);
        let ix = self.crank_ix();
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer]);
    }

    fn mark(&self) -> u64 { read_u64(&self.svm, &self.m, MKT_MARK_PRICE) }

    /// Crank until the mark equals `price` exactly.
    fn mv(&mut self, price: u64) {
        let mut n = 0;
        while self.mark() != price {
            self.tick(2, price);
            n += 1;
            assert!(n < 200);
        }
        self.tick(1, price);
    }

    fn refresh_ix(&self, pfl: Address) -> Instruction { ix_refresh_leg(self.prog, self.dex, self.m, pfl, false) }
    fn refresh_vault(&mut self) {
        let ix = self.refresh_ix(self.pfl);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer]);
    }
    fn refresh_taker(&mut self) {
        let ix = self.refresh_ix(self.taker_pfl);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer]);
    }
    /// Loser first, then the vault: every gain ends up in vault capital.
    fn claim_all(&mut self) {
        self.refresh_taker();
        self.refresh_vault();
        assert_eq!(self.pos_pnl(), 0, "gains claimed");
    }

    fn pos_pnl(&self) -> u64 { read_u64(&self.svm, &self.pfl, LEG_HEADER + 64) }
    fn cap(&self) -> u64 { pfl_total_capital(&self.svm, &self.pfl) }

    fn request(&mut self) {
        let shares = read_u64(&self.svm, &self.vic_rec, PVR_SHARES);
        let vic = self.vic.insecure_clone();
        let ix = ix_request_withdraw_pv(self.pv_prog, self.vault, self.vic_rec, vic.pubkey(), self.pfl, self.prog,
            shares, &[self.m]);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &vic]);
    }
    /// 0 once the emptied receipt is closed.
    fn exit_cap(&self) -> u64 {
        if self.svm.get_account(&self.vic_rec).is_none_or(|a| a.data.is_empty()) { 0 } else { read_u64(&self.svm, &self.vic_rec, PVR_EXIT_CAP_PAYOUT) }
    }
    fn unlock(&self) -> u64 { read_u64(&self.svm, &self.vic_rec, PVR_WITHDRAW_UNLOCK_SLOT) }
    /// Time passes until the request has matured; the price stays where it is.
    fn mature(&mut self) {
        let u = self.unlock();
        while self.slot + 2 < u { self.tick(2, self.price); }
        while self.slot < u { self.tick(1, self.price); }
    }

    fn exit_ix(&self, alice: bool, shares: u64) -> Instruction {
        let (rec, kp, tok) = if alice { (self.alice_rec, &self.alice, self.alice_tok) }
            else { (self.vic_rec, &self.vic, self.vic_tok) };
        ix_withdraw_pv_open(self.pv_prog, self.vault, rec, kp.pubkey(), tok, self.dex, self.pfl, self.pda, self.mint,
            self.dex_vault, TOKEN_PROGRAM_ID, self.prog, shares, &[self.m], self.amm, &[self.feed])
    }
    /// Op 9: the victim does not sign.
    fn settle_ix(&self) -> Instruction {
        let mut ix = self.exit_ix(false, 0);
        ix.accounts[2].is_signer = false;
        ix.data = vec![9];
        ix
    }
    /// The stranger's transaction. Returns what reached the victim's token account.
    fn stranger_sends(&mut self, ixs: &[Instruction]) -> u64 {
        let before = token_amount(&self.svm, &self.vic_tok);
        let s = self.stranger.insecure_clone();
        send_ixs_ok(&mut self.svm, ixs, &s, &[&s]);
        token_amount(&self.svm, &self.vic_tok) - before
    }
    fn state(&self, label: &str) {
        println!("  [{label}] slot {} mark {} cap {} posPnl {} exitCap {} realizedPool {} totPosPnl {} insurance {}",
            self.slot, self.mark(), self.cap(), self.pos_pnl(), self.exit_cap(),
            read_u64(&self.svm, &self.m, MKT_REALIZED_POOL), read_u64(&self.svm, &self.m, MKT_TOTAL_POS_PNL),
            read_u64(&self.svm, &self.m, MKT_INSURANCE));
    }
    /// After the victim is out: claim what is left, the taker closes, and Alice takes all her shares
    /// through her own request and withdrawal.
    fn alice_drains(&mut self) -> u64 {
        self.tick(1, self.price);
        self.claim_all();
        let t = self.taker.insecure_clone();
        let close = ix_trade_with_matcher(self.prog, self.dex, self.m, self.taker_pfl, t.pubkey(), self.pfl,
            self.amm_prog, self.amm, Some(self.feed), 1, false, 80 * U, self.price * 102 / 100);
        send_ok(&mut self.svm, close, &self.payer, &[&self.payer, &t]);
        assert_eq!(read_u64(&self.svm, &self.pfl, 104), 0, "vault flat");
        let sh = read_u64(&self.svm, &self.alice_rec, PVR_SHARES);
        let a = self.alice.insecure_clone();
        let req = ix_request_withdraw_pv(self.pv_prog, self.vault, self.alice_rec, a.pubkey(), self.pfl, self.prog,
            sh, &[]);
        send_ok(&mut self.svm, req, &self.payer, &[&self.payer, &a]);
        let u = self.slot + DELAY;
        while self.slot < u { self.tick(2, self.price); }
        let before = token_amount(&self.svm, &self.alice_tok);
        let ix = ix_withdraw_pv(self.pv_prog, self.vault, self.alice_rec, a.pubkey(), self.alice_tok, self.dex,
            self.pfl, self.pda, self.mint, self.dex_vault, TOKEN_PROGRAM_ID, self.prog, sh);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &a]);
        token_amount(&self.svm, &self.alice_tok) - before
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Who { StrangerVaultOnly, StrangerClaimFirst, OwnerClaimFirst }

/// Request at $100, then `path` (price, whether the taker is refreshed there; the vault always is),
/// then `last` price and settlement by `who`. Returns (victim paid, Alice later, exit cap).
fn run(path: &[(u64, bool)], last: u64, who: Who) -> (u64, u64, u64) {
    let mut w = W::new(80, 10_000 * U);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.state("requested");
    for &(p, claim) in path {
        w.mv(p * U);
        w.refresh_vault();
        if claim { w.refresh_taker(); }
        w.state("path");
    }
    w.mature();
    // The ramp finishes here; the forced arm then settles one slot later with its own (price-preserving) crank.
    w.mv(last * U);
    let cap = w.exit_cap();
    let paid = match who {
        Who::StrangerVaultOnly => {
            w.slot += 1;
            set_slot(&mut w.svm, w.slot);
            w.publish(last * U);
            let ixs = [w.crank_ix(), w.refresh_ix(w.pfl), w.settle_ix()];
            let paid = w.stranger_sends(&ixs);
            w.state("after forced settle");
            paid
        }
        Who::StrangerClaimFirst => {
            w.claim_all();
            w.state("claimed");
            let ixs = [w.settle_ix()];
            w.stranger_sends(&ixs)
        }
        Who::OwnerClaimFirst => {
            let ixs = [w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl), w.exit_ix(false, read_u64(&w.svm, &w.vic_rec, PVR_SHARES))];
            let before = token_amount(&w.svm, &w.vic_tok);
            let v = w.vic.insecure_clone();
            send_ixs_ok(&mut w.svm, &ixs, &w.payer, &[&w.payer, &v]);
            token_amount(&w.svm, &w.vic_tok) - before
        }
    };
    let alice = w.alice_drains();
    (paid, alice, cap)
}

fn compare(label: &str, path: &[(u64, bool)], last: u64) -> (u64, u64) {
    println!("== {label}: forced");
    let f = run(path, last, Who::StrangerVaultOnly);
    println!("== {label}: control (claim first)");
    let c = run(path, last, Who::StrangerClaimFirst);
    let loss = c.0 as i64 - f.0 as i64;
    println!("RESULT {label}: exitCap {} forced {} fair {} victim loss {} ({:.3}% of fair); Alice gets {} vs {} (+{})",
        f.2, f.0, c.0, loss, 100.0 * loss as f64 / c.0 as f64, f.1, c.1, f.1 as i64 - c.1 as i64);
    println!("RESULT {label}: totals forced {} control {}", f.0 + f.1, c.0 + c.1);
    (f.0, c.0)
}

/// a: price only moves in the vault's favour after the request.
#[test]
fn forced_settle_a_pure_gain() {
    let (f, c) = compare("pure gain 100->105", &[], 105);
    assert_eq!(f, c);
}

/// a': the price falls (loss claimed by the counterparty), then recovers past the start.
#[test]
fn forced_settle_a2_loss_then_recovery() {
    let (f, c) = compare("100->95 (claimed)->100", &[(95, true)], 100);
    assert!(f < c);
    println!("== owner withdraws in the unlock slot, claiming first");
    let o = run(&[(95, true)], 100, Who::OwnerClaimFirst);
    println!("RESULT owner self-withdraw: {}", o.0);
    assert_eq!(o.0, c);
}

/// Without the counterparty claiming at the bottom the round trip heals itself.
#[test]
fn forced_settle_a3_loss_not_claimed_at_bottom() {
    let (f, c) = compare("100->95 (unclaimed)->100", &[(95, false)], 100);
    assert_eq!(f, c);
}

/// b: the recovery spread over several price moves, and a deeper fall.
#[test]
fn forced_settle_b_accumulates() {
    compare("100->90 (claimed)->94->97->100", &[(90, true), (94, false), (97, false)], 100);
    compare("100->90 (claimed)->105", &[(90, true)], 105);
    compare("100->95 (claimed)->100 (unclaimed)->90->100", &[(95, true), (100, false), (90, false)], 100);
    compare("100->95 (claimed)->100 (unclaimed)->90 (claimed)->100", &[(95, true), (100, false), (90, true)], 100);
}

/// d: the gain is already unclaimed when the victim requests.
#[test]
fn forced_settle_d_cap_at_request() {
    let go = |claim_at_request: bool| {
        let mut w = W::new(80, 10_000 * U);
        w.mv(105 * U);
        if claim_at_request { w.claim_all(); } else { w.refresh_vault(); }
        w.request();
        w.state("requested");
        w.mature();
        w.claim_all();
        let ixs = [w.settle_ix()];
        let paid = w.stranger_sends(&ixs);
        (paid, w.alice_drains())
    };
    let (plain, claimed) = (go(false), go(true));
    println!("RESULT d: request with gains unclaimed pays {}, claimed first {}; victim loss {}, Alice {} vs {}",
        plain.0, claimed.0, claimed.0 - plain.0, plain.1, claimed.1);
}

/// Not about unclaimed gains: a stranger may also settle at the bottom of a dip, with nothing pending.
#[test]
fn forced_settle_f_settle_at_the_bottom() {
    let mut w = dipped();
    w.mature();
    assert_eq!(w.pos_pnl(), 0);
    let ixs = [w.refresh_ix(w.pfl), w.settle_ix()];
    let paid = w.stranger_sends(&ixs);
    println!("RESULT f: settled at 95 with no gains pending: paid {paid}");
}

/// A request at $100, a fall to $95 that the counterparty claims.
fn dipped() -> W {
    let mut w = W::new(80, 10_000 * U);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mv(95 * U);
    w.refresh_vault();
    w.refresh_taker();
    w
}

impl W {
    /// One slot later the oracle publishes `price`; returns the atomic [crank, refresh vault, Op 9].
    fn bundle_at(&mut self, slot: u64, price: u64) -> u64 {
        self.slot = slot;
        set_slot(&mut self.svm, slot);
        self.publish(price);
        let ixs = [self.crank_ix(), self.refresh_ix(self.pfl), self.settle_ix()];
        let paid = self.stranger_sends(&ixs);
        assert_eq!(self.mark(), price, "the in-transaction crank reached the price");
        paid
    }
    fn owner_exit(&mut self, mut ixs: Vec<Instruction>) -> u64 {
        let v = self.vic.insecure_clone();
        ixs.push(self.exit_ix(false, read_u64(&self.svm, &self.vic_rec, PVR_SHARES)));
        let before = token_amount(&self.svm, &self.vic_tok);
        send_ixs_ok(&mut self.svm, &ixs, &self.payer, &[&self.payer, &v]);
        token_amount(&self.svm, &self.vic_tok) - before
    }
    /// A self-hedged pair of the stranger's own portfolios: `units` long against `units` short.
    fn stranger_pair(&mut self, qty: u64, dep: u64) -> (Address, Address) {
        let mut make = |w: &mut W| {
            let kp = Keypair::new();
            w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
            let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), dep);
            let pfl = create_prog_acc(&mut w.svm, &w.prog, PFL_SIZE);
            send_ok(&mut w.svm, ix_init_portfolio(w.prog, w.dex, pfl, kp.pubkey()), &w.payer, &[&w.payer, &kp]);
            send_ok(&mut w.svm, ix_deposit_collateral(w.prog, w.dex, pfl, kp.pubkey(), tok, w.mint, w.dex_vault,
                TOKEN_PROGRAM_ID, dep), &w.payer, &[&w.payer, &kp]);
            (kp, pfl)
        };
        let (a, pa) = make(self);
        let (b, pb) = make(self);
        self.tick(1, self.price);
        let t = ix_trade(self.prog, self.dex, self.m, pa, a.pubkey(), pb, b.pubkey(), 0, qty);
        send_ok(&mut self.svm, t, &self.payer, &[&self.payer, &a, &b]);
        (pa, pb)
    }
}

/// c: the recovery ends before the request matures.
#[test]
fn forced_settle_c1_at_unlock_slot() {
    let mut w = dipped();
    w.mv(100 * U);
    let u = w.unlock();
    assert!(w.slot + 1 < u);
    w.slot = u - 1;
    set_slot(&mut w.svm, w.slot);
    w.publish(100 * U);
    let early = [w.crank_ix(), w.refresh_ix(w.pfl), w.settle_ix()];
    let s = w.stranger.insecure_clone();
    assert!(send_ixs_try(&mut w.svm, &early, &s, &[&s]).unwrap_err().contains("Custom(514)"));
    let forced = w.bundle_at(u, 100 * U);

    let mut w = dipped();
    w.mv(100 * U);
    w.slot = w.unlock();
    set_slot(&mut w.svm, w.slot);
    w.publish(100 * U);
    let ixs = vec![w.crank_ix(), w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl)];
    let own = w.owner_exit(ixs);
    println!("RESULT c1 slot == unlock: stranger first pays {forced}; owner first (claiming) pays {own}");
}

/// c: a defender claims before the last price step, which the stranger bundles with the settlement.
#[test]
fn forced_settle_c2_claim_then_one_more_step() {
    let go = |final_price: u64, loser_only: Option<u64>| {
        let mut w = dipped();
        w.mv(99 * U + 7 * U / 10);
        match loser_only {
            None => w.claim_all(),
            Some(_) => {}
        }
        w.mature();
        if let Some(at) = loser_only {
            if at != w.price { w.mv(at); }
            w.refresh_taker();
        }
        w.state("before the bundle");
        let paid = w.bundle_at(w.slot + 1, final_price);
        w.state("after");
        paid
    };
    println!("RESULT c2 loser and vault claimed at 99.7, bundle moves to 100: paid {}", go(100 * U, None));
    println!("RESULT c2 loser only refreshed at 100 (vault not): paid {}", go(100 * U, Some(100 * U)));
    println!("RESULT c2 loser only refreshed at 99.7, bundle moves to 100: paid {}", go(100 * U, Some(99 * U + 7 * U / 10)));
}

/// c/d: `totalPosPnl` is market-wide, so a stranger's own unclaimed winner blocks the vault's claim.
#[test]
fn forced_settle_d2_stranger_pins_the_pool() {
    // d: the price rose before the request; the victim claims in the request transaction.
    let at_request = |poke: bool| {
        let mut w = W::new(80, 10_000 * U);
        w.mv(100 * U);
        let (long, _short) = w.stranger_pair(U / 10, 100 * U);
        w.mv(105 * U);
        if poke {
            let ix = w.refresh_ix(long);
            w.stranger_sends(&[ix]);
        }
        let v = w.vic.insecure_clone();
        let shares = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
        let ixs = [w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl), ix_request_withdraw_pv(w.pv_prog, w.vault,
            w.vic_rec, v.pubkey(), w.pfl, w.prog, shares, &[w.m])];
        send_ixs_ok(&mut w.svm, &ixs, &w.payer, &[&w.payer, &v]);
        w.state("requested");
        (w.exit_cap(), w.pos_pnl())
    };
    let (clean, poked) = (at_request(false), at_request(true));
    println!("RESULT d2 request: exitCap/posPnl without poke {:?}, with stranger's poke {:?}", clean, poked);

    // c: the owner claims their counterparty and withdraws; the pair was opened at the bottom.
    let at_exit = |defender_knows: bool| {
        let mut w = dipped();
        let (long, short) = w.stranger_pair(U / 10, 100 * U);
        w.mv(100 * U);
        w.mature();
        let ix = w.refresh_ix(long);
        w.stranger_sends(&[ix]);
        let mut ixs = vec![w.refresh_ix(w.taker_pfl)];
        if defender_knows { ixs.push(w.refresh_ix(short)); }
        ixs.push(w.refresh_ix(w.pfl));
        w.owner_exit(ixs)
    };
    println!("RESULT d2 owner exit: refreshing own counterparty only {}; also the stranger's loser {}",
        at_exit(false), at_exit(true));
}

#[path = "forced_settle_more.rs"]
mod more;
#[path = "forced_settle_design.rs"]
mod design;
#[path = "forced_settle_exit.rs"]
mod exit_gate;
#[path = "forced_settle_reopen.rs"]
mod reopen;
