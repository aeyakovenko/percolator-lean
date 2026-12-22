//! Follow-up measurements: preconditions, the attacker's own result, the size bound, the loss side and the
//! states in which a zero-`posPnl` rule could not be met.
use super::*;

/// A new funded portfolio.
pub(super) fn portfolio(w: &mut W, dep: u64) -> (Keypair, Address, Address) {
    let kp = Keypair::new();
    w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), dep);
    let pfl = create_prog_acc(&mut w.svm, &w.prog, PFL_SIZE);
    send_ok(&mut w.svm, ix_init_portfolio(w.prog, w.dex, pfl, kp.pubkey()), &w.payer, &[&w.payer, &kp]);
    send_ok(&mut w.svm, ix_deposit_collateral(w.prog, w.dex, pfl, kp.pubkey(), tok, w.mint, w.dex_vault,
        TOKEN_PROGRAM_ID, dep), &w.payer, &[&w.payer, &kp]);
    (kp, tok, pfl)
}

pub(super) fn trade(w: &mut W, kp: &Keypair, pfl: Address, mode: u8, is_long: bool, units: u64) {
    // A close (mode 1) trades against the position's side.
    let limit = if is_long != (mode == 1) { w.price * 102 / 100 } else { w.price * 98 / 100 };
    let ix = ix_trade_with_matcher(w.prog, w.dex, w.m, pfl, kp.pubkey(), w.pfl, w.amm_prog, w.amm, Some(w.feed),
        mode, is_long, units * U, limit);
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, kp]);
}

/// Request at $100, fall to $95 claimed by the counterparty, recovery to $100, request matured.
fn recovered(c: Cfg) -> W {
    let mut w = W::cfg(c);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mv(95 * U);
    w.refresh_vault();
    w.refresh_taker();
    w.mv(100 * U);
    w.mature();
    w
}

/// Preconditions: insurance fronting.
#[test]
fn forced_settle_p1_insurance_and_fronting() {
    for (front, insurance) in [(None, 1_000), (Some(10_000), 0), (Some(10_000), 399), (Some(10_000), 400),
        (Some(10_000), 1_000), (Some(5_000), 1_000), (Some(1_000), 1_000)]
    {
        let mut w = W::cfg(Cfg { front_bps: front, ..Cfg::default() });
        if insurance > 0 {
            let kp = Keypair::new();
            w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
            let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), insurance * U);
            send_ok(&mut w.svm, ix_deposit_insurance(w.prog, w.dex, w.m, kp.pubkey(), tok, w.mint, w.dex_vault,
                TOKEN_PROGRAM_ID, insurance * U), &w.payer, &[&w.payer, &kp]);
        }
        w.mv(100 * U);
        w.refresh_vault();
        w.request();
        w.mv(95 * U);
        w.refresh_vault();
        w.refresh_taker();
        w.mv(100 * U);
        w.mature();
        let paid = w.bundle_at(w.slot + 1, 100 * U);
        println!("RESULT p1 maxFrontBps {front:?} insurance {insurance}: paid {paid}, posPnl left {}", w.pos_pnl());
    }
}

/// Preconditions: two counterparties of 40 units each.
#[test]
fn forced_settle_p1_two_counterparties() {
    let go = |claim_low: usize, claim_high: usize| {
        let mut w = W::cfg(Cfg { units: 40, ..Cfg::default() });
        let (kp, _, pfl2) = portfolio(&mut w, 10_000 * U);
        trade(&mut w, &kp, pfl2, 0, false, 40);
        let takers = [w.taker_pfl, pfl2];
        w.mv(100 * U);
        w.refresh_vault();
        w.request();
        w.mv(95 * U);
        w.refresh_vault();
        for &t in &takers[..claim_low] { let ix = w.refresh_ix(t); send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]); }
        w.mv(100 * U);
        w.mature();
        for &t in &takers[..claim_high] { let ix = w.refresh_ix(t); send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]); }
        w.bundle_at(w.slot + 1, 100 * U)
    };
    for low in 0..=2 {
        for high in 0..=2 {
            println!("RESULT p1 two counterparties: {low} claimed at the bottom, {high} refreshed before settle: paid {}",
                go(low, high));
        }
    }
}

/// One attacker is both the counterparty and a shareholder (`pct` % of the shares that are not the victim's).
#[test]
fn forced_settle_p2_attacker_is_counterparty_and_shareholder() {
    for pct in [10u64, 50, 90] {
        let go = |force: bool| {
            let att_dep = 90 * pct * U;
            let others = 9_000 * U - att_dep;
            // `alice` is the attacker's vault stake; the taker is the attacker's trading account.
            let mut w = W::cfg(Cfg { units: 8, alice: att_dep, fee_bps: 10, ..Cfg::default() });
            // The other shareholders.
            let kp = Keypair::new();
            w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
            let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), others);
            let rec_kp = create_prog_acc_kp(&mut w.svm, &w.pv_prog, PV_REC_SIZE);
            w.mv(100 * U);
            w.claim_all();
            let ix = with_fresh_pv_receipt(ix_deposit_pv_open(w.pv_prog, w.vault, rec_kp.pubkey(), kp.pubkey(), tok,
                w.dex, w.pfl, w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, others, &[w.m], w.amm, &[w.feed]));
            send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &kp, &rec_kp]);
            // With all deposits in, the attacker's trading account takes the position to 80 units.
            let t = w.taker.insecure_clone();
            let tp = w.taker_pfl;
            trade(&mut w, &t, tp, 0, false, 72);
            w.mv(100 * U);
            w.claim_all();
            w.request();
            w.mv(95 * U);
            w.refresh_vault();
            w.refresh_taker();
            w.mv(100 * U);
            w.mature();
            let victim = if force {
                w.bundle_at(w.slot + 1, 100 * U)
            } else {
                w.claim_all();
                let ixs = [w.settle_ix()];
                w.stranger_sends(&ixs)
            };
            // Close the attacker's position and take everything out.
            w.tick(1, 100 * U);
            w.claim_all();
            let t = w.taker.insecure_clone();
            let tp = w.taker_pfl;
            trade(&mut w, &t, tp, 1, false, 80);
            let collateral = pfl_free_capital(&w.svm, &tp);
            let ttok = create_tok_acc(&mut w.svm, &w.mint, &t.pubkey(), 0);
            let ix = ix_withdraw_collateral(w.prog, w.dex, tp, t.pubkey(), ttok, w.mint, w.dex_vault,
                TOKEN_PROGRAM_ID, collateral);
            send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &t]);
            let mut out = Vec::new();
            for (who, rec, dest) in [(w.alice.insecure_clone(), w.alice_rec, w.alice_tok), (kp, rec_kp.pubkey(), tok)] {
                let sh = read_u64(&w.svm, &rec, PVR_SHARES);
                let req = ix_request_withdraw_pv(w.pv_prog, w.vault, rec, who.pubkey(), w.pfl, w.prog, sh, &[]);
                send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &who]);
                let u = w.slot + DELAY;
                while w.slot < u { w.tick(2, 100 * U); }
                let before = token_amount(&w.svm, &dest);
                let ix = ix_withdraw_pv(w.pv_prog, w.vault, rec, who.pubkey(), dest, w.dex, w.pfl, w.pda, w.mint,
                    w.dex_vault, TOKEN_PROGRAM_ID, w.prog, sh);
                send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &who]);
                out.push(token_amount(&w.svm, &dest) - before);
            }
            let taker_net = token_amount(&w.svm, &ttok) as i64 - 10_000 * U as i64;
            let share_net = out[0] as i64 - att_dep as i64;
            (victim, taker_net, share_net, out[1] as i64 - others as i64)
        };
        let (f, c) = (go(true), go(false));
        println!("RESULT p2 {pct}%: forced: victim {} attacker trade {} + shares {} = {}; others {}",
            f.0, f.1, f.2, f.1 + f.2, f.3);
        println!("RESULT p2 {pct}%: claimed first: victim {} attacker trade {} + shares {} = {}; others {}",
            c.0, c.1, c.2, c.1 + c.2, c.3);
        println!("RESULT p2 {pct}%: forcing changes: victim {} attacker {} others {}",
            f.0 as i64 - c.0 as i64, (f.1 + f.2) - (c.1 + c.2), f.3 - c.3);
    }
}

/// Request at `at` (vault long if the price only went through 100), a further adverse move to `low` claimed by
/// the counterparty, back to `at`, then the forced bundle. Prints the loss or the failure.
fn size(label: &str, c: Cfg, at: u64, low: u64) {
    size_at(label, c, at * U, low * U);
}

fn size_at(label: &str, c: Cfg, at: u64, low: u64) {
    let mut w = W::cfg(c);
    w.mv(at);
    w.claim_all();
    w.request();
    let start = w.slot;
    w.mv(low);
    w.claim_all();
    w.mv(at);
    let slots = w.slot - start;
    w.mature();
    let cap = w.exit_cap();
    w.slot += 1;
    set_slot(&mut w.svm, w.slot);
    w.publish(at);
    let ixs = [w.crank_ix(), w.refresh_ix(w.pfl), w.settle_ix()];
    let s = w.stranger.insecure_clone();
    let before = token_amount(&w.svm, &w.vic_tok);
    match send_ixs_try(&mut w.svm, &ixs, &s, &[&s]) {
        Ok(_) => {
            let paid = token_amount(&w.svm, &w.vic_tok) - before;
            println!("RESULT p3 {label} {}->{}->{} ({slots} slots): paid {paid} of {cap}, loss {:.2}%", at as f64 / 1e6, low as f64 / 1e6, at as f64 / 1e6,
                100.0 * (cap - paid) as f64 / cap as f64);
        }
        Err(e) => {
            let code = e.split("Custom(").nth(1).and_then(|r| r.split(')').next()).unwrap_or("?").to_string();
            println!("RESULT p3 {label} {}->{}->{}: forced settle refused, error {code}", at as f64 / 1e6, low as f64 / 1e6, at as f64 / 1e6);
        }
    }
}

/// `size` with the low price in tenths of a dollar.
fn size_deci(label: &str, c: Cfg, low: u64) {
    size_at(label, c, 100 * U, low * U / 10);
}

#[test]
fn forced_settle_p3_size_bound() {
    let long = Cfg { units: 99, ..Cfg::default() };
    for low in [935, 900, 800, 600, 560, 540] { size_deci("vault long 99", long, low); }
    let short = Cfg { units: 99, taker_long: true, ..Cfg::default() };
    for high in [110, 120, 140, 144, 148] { size("vault short 99", short, 100, high); }
    // A vault already geared up by an earlier adverse move, then the request.
    for high in [121, 132, 135, 138, 141] { size("vault short 99, geared", short, 110, high); }
    for high in [128, 134, 137] { size("vault short 99, geared", short, 120, high); }
}

/// The loss side: can an exit avoid a vault loss that the price already implies?
#[test]
fn forced_settle_q4_owner_cannot_leave_a_loss_behind() {
    let go = |name: &str, ixs: &dyn Fn(&mut W) -> Vec<Instruction>| {
        let mut out = vec![];
        for owner in [true, false] {
            let mut w = W::new(80, 10_000 * U);
            w.mv(100 * U);
            w.refresh_vault();
            w.request();
            w.mature();
            w.slot += 1;
            set_slot(&mut w.svm, w.slot);
            // The feed shows the lower price; the market has not been cranked yet.
            w.publish(99 * U + 7 * U / 10);
            let mut list = ixs(&mut w);
            list.push(if owner { w.exit_ix(false, read_u64(&w.svm, &w.vic_rec, PVR_SHARES)) } else { w.settle_ix() });
            let fee = w.stranger.insecure_clone();
            let v = w.vic.insecure_clone();
            let signers: Vec<&Keypair> = if owner { vec![&fee, &v] } else { vec![&fee] };
            let before = token_amount(&w.svm, &w.vic_tok);
            let res = send_ixs_try(&mut w.svm, &list, &fee, &signers);
            out.push(format!("{} {}", if owner { "Op 3" } else { "Op 9" }, match res {
                Ok(_) => format!("paid {}", token_amount(&w.svm, &w.vic_tok) - before),
                Err(e) => format!("refused {}", e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap_or("?")),
            }));
        }
        println!("RESULT q4 {name}: {}", out.join("; "));
    };
    go("feed moved, no crank, no refresh", &|_| vec![]);
    go("feed moved, no crank, refresh vault", &|w| vec![w.refresh_ix(w.pfl)]);
    go("crank, no refresh", &|w| vec![w.crank_ix()]);
    go("refresh, then crank", &|w| vec![w.refresh_ix(w.pfl), w.crank_ix()]);
    go("crank, then refresh", &|w| vec![w.crank_ix(), w.refresh_ix(w.pfl)]);
}

/// The zero-`posPnl` condition, state by state.
#[test]
fn forced_settle_e3_states_for_a_zero_pospnl_rule() {
    // a2 state: one transaction, loser then vault then Op 9.
    let mut w = recovered(Cfg::default());
    let ixs = [w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl), w.settle_ix()];
    let paid = w.stranger_sends(&ixs);
    println!("RESULT e3 a2 state, one tx [loser, vault, Op 9]: paid {paid}, posPnl {}", w.pos_pnl());

    // Bankrupt loser.
    let mut w = W::new(80, 830 * U);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mv(95 * U);
    w.refresh_vault();
    w.refresh_taker();
    w.mv(118 * U);
    w.mature();
    let s = w.stranger.insecure_clone();
    let ixs = [w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl), w.settle_ix()];
    let e = send_ixs_try(&mut w.svm, &ixs, &s, &[&s]).unwrap_err();
    println!("RESULT e3 bankrupt loser, [loser, vault, Op 9]: {}", e.split("InstructionError(").nth(1).unwrap().split("),").next().unwrap());
    let liq_tok = create_tok_acc(&mut w.svm, &w.mint, &w.stranger.pubkey(), 0);
    w.refresh_vault();
    let liq = ix_liquidate(w.prog, w.dex, w.m, w.taker_pfl, liq_tok, w.mint, w.dex_vault, TOKEN_PROGRAM_ID);
    send_ok(&mut w.svm, liq, &s, &[&s]);
    w.refresh_vault();
    println!("RESULT e3 after liquidation: market status {}, posPnl {}", read_u8(&w.svm, &w.m, MKT_STATUS), w.pos_pnl());
    // No further slot: does the clean-up need the exit window?
    let clear = ix_clear_dead_leg(w.prog, w.dex, w.m, w.pfl);
    send_ok(&mut w.svm, clear, &s, &[&s]);
    let res = ix_resolve_market(w.prog, w.dex, w.m);
    send_ok(&mut w.svm, res, &s, &[&s]);
    let status = read_u8(&w.svm, &w.m, MKT_STATUS);
    println!("RESULT e3 ClearDeadLeg and ResolveMarket in the same slot: status {status}, posPnl {}", w.pos_pnl());
    let ix = w.refresh_ix(w.pfl);
    println!("RESULT e3 refresh of the vault on the resolved market: {}",
        if send_ixs_try(&mut w.svm, &[ix], &s, &[&s]).is_ok() { "ok" } else { "refused" });
    let claim = ix_claim_resolved(w.prog, w.dex, w.m, w.pfl);
    send_ok(&mut w.svm, claim, &s, &[&s]);
    println!("RESULT e3 after ClaimResolved: posPnl {}", w.pos_pnl());
}

/// e: a bankrupt counterparty leaves the vault with gains that cannot be claimed while the market winds down.
/// With `dip`, the price first falls (claimed), so the live payout is also below the cap.
fn stuck(dip: bool, taker_dep: u64) {
    let mut w = W::new(80, taker_dep);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    if dip { w.mv(95 * U); w.refresh_vault(); w.refresh_taker(); }
    w.mv(118 * U);
    w.refresh_vault();
    w.state("vault refreshed, taker underwater");
    let liq_tok = create_tok_acc(&mut w.svm, &w.mint, &w.stranger.pubkey(), 0);
    let liq = ix_liquidate(w.prog, w.dex, w.m, w.taker_pfl, liq_tok, w.mint, w.dex_vault, TOKEN_PROGRAM_ID);
    let s = w.stranger.insecure_clone();
    send_ok(&mut w.svm, liq, &s, &[&s]);
    w.slot = w.unlock().max(w.slot + 1);
    set_slot(&mut w.svm, w.slot);
    w.refresh_vault();
    w.state("liquidated and matured");
    println!("  market status {} taker capital {}", read_u8(&w.svm, &w.m, MKT_STATUS), pfl_total_capital(&w.svm, &w.taker_pfl));
    assert!(w.pos_pnl() > 0, "gains stuck: the loser has nothing left to pay");

    // Every step below is permissionless: no signer but the fee payer.
    let clear = ix_clear_dead_leg(w.prog, w.dex, w.m, w.pfl);
    send_ok(&mut w.svm, clear, &s, &[&s]);
    let res = ix_resolve_market(w.prog, w.dex, w.m);
    send_ok(&mut w.svm, res, &s, &[&s]);
    if w.pos_pnl() > 0 {
        let claim = ix_claim_resolved(w.prog, w.dex, w.m, w.pfl);
        send_ok(&mut w.svm, claim, &s, &[&s]);
    }
    w.state("resolved and claimed");
    assert_eq!(w.pos_pnl(), 0);
    let mut ix = ix_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, w.vic.pubkey(), w.vic_tok, w.dex, w.pfl, w.pda,
        w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, 0);
    ix.accounts[2].is_signer = false;
    ix.data = vec![9];
    let cap = w.exit_cap();
    let paid = w.stranger_sends(&[ix]);
    println!("RESULT e dip={dip}: stranger settles after wind-down; paid {paid}, exitCap {cap}");
}

#[test]
fn forced_settle_e_stuck_gains_clear_after_wind_down() {
    stuck(false, 830 * U);
}

#[test]
fn forced_settle_e2_stuck_gains_below_cap() {
    stuck(true, 830 * U);
}

/// Fronting that covers the vault's gap, used up first by a stranger's own winner leg.
#[test]
fn forced_settle_p1_fronting_capacity_taken_by_a_stranger() {
    let go = |poke: bool| {
        let mut w = W::cfg(Cfg { front_bps: Some(10_000), ..Cfg::default() });
        let kp = Keypair::new();
        w.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), 1_000 * U);
        send_ok(&mut w.svm, ix_deposit_insurance(w.prog, w.dex, w.m, kp.pubkey(), tok, w.mint, w.dex_vault,
            TOKEN_PROGRAM_ID, 1_000 * U), &w.payer, &[&w.payer, &kp]);
        w.mv(100 * U);
        w.refresh_vault();
        w.request();
        w.mv(95 * U);
        w.refresh_vault();
        w.refresh_taker();
        let (long, _short) = w.stranger_pair(130 * U, 2_000 * U);
        w.mv(100 * U);
        w.mature();
        if poke {
            let ix = w.refresh_ix(long);
            w.stranger_sends(&[ix]);
        }
        w.state("before the bundle");
        w.bundle_at(w.slot + 1, 100 * U)
    };
    println!("RESULT p1 fronting 10000, insurance 1000: paid {}; stranger's winner refreshed first: paid {}",
        go(false), go(true));
}
