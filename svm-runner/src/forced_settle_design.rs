//! Attacks on a proposed rule: unsigned Op 9 only for an armed pre-arm request, after a grace period, with an
//! owner-named minimum on Op 3 and Op 5. No handler is changed; these show what today's binary lets a
//! stranger do around such a rule.
use super::more::trade;
use super::*;

fn arm_ix(w: &W) -> Instruction {
    ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm)
}
fn disarm_ix(w: &W) -> Instruction {
    ix_cancel_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm)
}
fn armed(w: &W) -> u64 { read_u64(&w.svm, &w.vault, PV_ARMED_PENDING_SHARES) }
fn code(e: &str) -> String {
    e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap_or("?").to_string()
}

/// The arm can be made long after the request matured, by another shareholder, and settlement follows at once.
#[test]
fn forced_settle_n1_arm_made_on_an_idle_request() {
    let mut w = W::new(80, 10_000 * U);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mature();
    for _ in 0..50 { w.tick(2, 100 * U); }
    w.mv(95 * U);
    w.refresh_vault();
    let s = w.stranger.insecure_clone();
    let arm = arm_ix(&w);
    let alone = send_ixs_try(&mut w.svm, &[arm.clone()], &s, &[&s]);
    println!("RESULT n1 arm with only the victim's request queued: {}", alone.map(|_| "ok".into()).unwrap_or_else(|e| code(&e)));
    // Alice (the attacker here) queues all of their shares.
    let a = w.alice.insecure_clone();
    let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    let ixs = [w.refresh_ix(w.pfl), req, arm];
    send_ixs_ok(&mut w.svm, &ixs, &s, &[&s, &a]);
    let armed0 = armed(&w);
    let v = w.vic.insecure_clone();
    let op6 = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey());
    let res = send_ixs_try(&mut w.svm, &[op6], &v, &[&v]).map(|_| "ok".into()).unwrap_or_else(|e| code(&e));
    println!("RESULT n1 slot {} unlock {}: victim's own Op 6 once armed: {res}", w.slot, w.unlock());
    let ixs = [w.refresh_ix(w.pfl), w.settle_ix()];
    let paid = w.stranger_sends(&ixs);
    let cancel = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey());
    let ixs = [cancel, disarm_ix(&w)];
    send_ixs_ok(&mut w.svm, &ixs, &s, &[&s, &a]);
    println!("RESULT n1 request long matured; [own request, arm], then Op 9 in the same slot pays {paid}; armed {armed0} -> {}; attacker cancels and Op 8 reopens", armed(&w));
}

/// The counterparty keeps the position open so the owner's exit fails the /5 gate, then closes and settles.
#[test]
fn forced_settle_n2_counterparty_holds_the_exit_gate() {
    let mut w = W::cfg(Cfg { units: 15, alice: 600 * U, ..Cfg::default() });
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mature();
    let s = w.stranger.insecure_clone();
    let ix = arm_ix(&w);
    send_ixs_ok(&mut w.svm, &[ix], &s, &[&s]);
    let v = w.vic.insecure_clone();
    let all = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, all)];
    let full = send_ixs_try(&mut w.svm, &ixs, &v, &[&v]).map(|_| "ok".into()).unwrap_or_else(|e| code(&e));
    println!("RESULT n2 victim 62% of the vault, armed {}, owner's Op 3 for all shares: {full}", armed(&w));
    // The most the owner can take while the position stands.
    let (mut lo, mut hi) = (0u64, all);
    while hi - lo > U {
        let mid = lo + (hi - lo) / 2;
        let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, mid)];
        let tx = Transaction::new(&[&v], Message::new(&ixs, Some(&v.pubkey())), w.svm.latest_blockhash());
        if w.svm.simulate_transaction(tx).is_ok() { lo = mid } else { hi = mid }
    }
    let before = token_amount(&w.svm, &w.vic_tok);
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, lo)];
    send_ixs_ok(&mut w.svm, &ixs, &v, &[&v]);
    let got = token_amount(&w.svm, &w.vic_tok) - before;
    println!("RESULT n2 owner can take at most {lo} of {all} shares ({got}); the rest is stuck while the position stands");
    let left = read_u64(&w.svm, &w.vic_rec, PVR_PENDING_WITHDRAW_SHARES);
    let cap_left = w.exit_cap();
    // Later, at a low price, the counterparty closes and settles the rest in one transaction.
    w.mv(90 * U);
    w.refresh_vault();
    w.refresh_taker();
    let t = w.taker.insecure_clone();
    let close = ix_trade_with_matcher(w.prog, w.dex, w.m, w.taker_pfl, t.pubkey(), w.pfl, w.amm_prog, w.amm,
        Some(w.feed), 1, false, 15 * U, w.price * 102 / 100);
    let mut flat = ix_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey(), w.vic_tok, w.dex, w.pfl, w.pda, w.mint,
        w.dex_vault, TOKEN_PROGRAM_ID, w.prog, 0);
    flat.accounts[2].is_signer = false;
    flat.data = vec![9];
    let before = token_amount(&w.svm, &w.vic_tok);
    send_ixs_ok(&mut w.svm, &[close, flat], &t, &[&t]);
    println!("RESULT n2 [close, Op 9] at 90: {left} shares, recorded cap {cap_left}, paid {}; armed {}",
        token_amount(&w.svm, &w.vic_tok) - before, armed(&w));
}

/// A stranger's pinned pool is undone for good by refreshing their loser in any earlier transaction.
#[test]
fn forced_settle_n3_pin_is_cleared_in_an_earlier_transaction() {
    let mut w = dipped();
    let pairs: Vec<(Address, Address)> = (0..2).map(|_| w.stranger_pair(U / 10, 100 * U)).collect();
    w.mv(100 * U);
    w.mature();
    for &(long, _) in &pairs { let ix = w.refresh_ix(long); w.stranger_sends(&[ix]); }
    for &(_, short) in &pairs {
        w.tick(1, 100 * U);
        let ix = w.refresh_ix(short);
        send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
    }
    w.tick(1, 100 * U);
    let ixs = vec![w.refresh_ix(w.taker_pfl), w.refresh_ix(w.pfl)];
    println!("RESULT n3 two pairs pinned; their losers refreshed one per earlier slot; owner then gets {}", w.owner_exit(ixs));
}

/// n1 and n2 together: the attacker's own queued shares hold the victim's request in the snapshot (no Op 6),
/// the position holds the gate, and 100 slots pass before the attacker closes and settles.
#[test]
fn forced_settle_n4_no_cancel_no_full_exit() {
    let mut w = W::cfg(Cfg { units: 15, alice: 600 * U, ..Cfg::default() });
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mature();
    let a = w.alice.insecure_clone();
    let s = w.stranger.insecure_clone();
    let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    let ixs = [w.refresh_ix(w.pfl), req, arm_ix(&w)];
    send_ixs_ok(&mut w.svm, &ixs, &s, &[&s, &a]);
    let arm_slot = w.slot;
    for _ in 0..50 { w.tick(2, 100 * U); }
    let v = w.vic.insecure_clone();
    let op6 = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey());
    let cancel = send_ixs_try(&mut w.svm, &[op6], &v, &[&v]).map(|_| "ok".into()).unwrap_or_else(|e| code(&e));
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, read_u64(&w.svm, &w.vic_rec, PVR_SHARES))];
    let full = send_ixs_try(&mut w.svm, &ixs, &v, &[&v]).map(|_| "ok".into()).unwrap_or_else(|e| code(&e));
    println!("RESULT n4 {} slots after the arm: owner's Op 6: {cancel}; Op 3 for all: {full}", w.slot - arm_slot);
}

/// The pin after the price moves again.
#[test]
fn forced_settle_n5_pin_returns_with_each_price_change() {
    let go = |include_loser: bool| {
        let mut w = dipped();
        let (long, short) = w.stranger_pair(U / 10, 100 * U);
        w.mv(995 * U / 10);
        w.mature();
        // The defender clears the pin at this price.
        for pfl in [long, short, w.taker_pfl, w.pfl] {
            let ix = w.refresh_ix(pfl);
            send_ok(&mut w.svm, ix, &w.payer, &[&w.payer]);
        }
        // One price step later the stranger refreshes the winner again.
        w.tick(1, 998 * U / 10);
        let ix = w.refresh_ix(long);
        w.stranger_sends(&[ix]);
        let mut ixs = vec![w.refresh_ix(w.taker_pfl)];
        if include_loser { ixs.push(w.refresh_ix(short)); }
        ixs.push(w.refresh_ix(w.pfl));
        w.owner_exit(ixs)
    };
    println!("RESULT n5 pin cleared at 99.5, price steps to 99.8, winner refreshed: owner without the loser {}, with it {}",
        go(false), go(true));
}
