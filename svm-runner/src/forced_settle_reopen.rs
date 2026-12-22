//! Facts that bear on letting Op 8 reopen the AMM after a grace period.
use super::more::{portfolio, trade};
use super::*;

/// With a matcher cooldown, an armed AMM keeps taking new risk until the cooldown ends.
#[test]
fn forced_settle_y1_cooldown_keeps_the_amm_open_after_the_arm() {
    y1(100);
    y1(0); // control
}

fn y1(cooldown: u64) {
    let mut w = W::cfg(Cfg { units: 40, cooldown, ..Cfg::default() });
    w.mv(100 * U);
    w.refresh_vault();
    // Alice queues enough to meet Op 7's shortfall condition.
    let a = w.alice.insecure_clone();
    let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &a]);
    w.request();
    let arm = ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
    send_ok(&mut w.svm, arm, &w.payer, &[&w.payer]);
    let armed_at = w.slot;
    let t = w.taker.insecure_clone();
    for after in [1u64, 50, 98, 101] {
        while w.slot < armed_at + after { w.tick(1, 100 * U); }
        w.claim_all();
        let ix = ix_trade_with_matcher(w.prog, w.dex, w.m, w.taker_pfl, t.pubkey(), w.pfl, w.amm_prog, w.amm,
            Some(w.feed), 0, false, U, 98 * U);
        let res = send_ixs_try(&mut w.svm, &[ix], &t, &[&t]).map(|_| "ok".to_string())
            .unwrap_or_else(|e| e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap().to_string());
        println!("RESULT y1 cooldown {cooldown}, {} slots after the arm: a new increasing fill: {res}", w.slot - armed_at);
    }
}

fn code(w: &mut W, ixs: &[Instruction], kp: &Keypair) -> String {
    w.svm.expire_blockhash();
    send_ixs_try(&mut w.svm, ixs, kp, &[kp]).map(|_| "ok".to_string())
        .unwrap_or_else(|e| e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap().to_string())
}

/// Victim queued, AMM not armed (the state after a reopening): a newcomer deposits, a fill grows with the
/// equity, the newcomer leaves. `lever = false` is the control.
#[test]
fn forced_settle_y2_deposit_lever_withdraw_locks_the_queued_owner() {
    y2(false);
    y2(true);
}

fn y2(lever: bool) {
    let mut w = W::cfg(Cfg { units: 80, ..Cfg::default() });
    w.mv(100 * U);
    w.claim_all();
    w.request();
    if lever {
        newcomer_lever(&mut w);
    }
    w.mature();
    println!("RESULT y2 lever {lever}: vault equity {} totalIm {}", w.cap(), read_u64(&w.svm, &w.pfl, 104));
    let v = w.vic.insecure_clone();
    let all = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, all)];
    let res = code(&mut w, &ixs, &v);
    println!("RESULT y2 lever {lever}: victim's full Op 3: {res}");
    if lever {
        let arm = ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
        let payer = w.payer.insecure_clone();
        let ixs = [w.refresh_ix(w.pfl), arm];
        let res = code(&mut w, &ixs, &payer);
        println!("RESULT y2 lever {lever}: refresh + Op 7 with only the victim's request queued: {res}");
        // Cooldown 0: a fill that would add risk, straight after the arm, same slot.
        let t = w.taker.insecure_clone();
        let fill = ix_trade_with_matcher(w.prog, w.dex, w.m, w.taker_pfl, t.pubkey(), w.pfl, w.amm_prog, w.amm,
            Some(w.feed), 0, false, U, 98 * U);
        let res = code(&mut w, &[fill], &t);
        println!("RESULT y2 lever {lever}: increasing fill in the arm's slot: {res}");
    }
}

/// Another depositor adds 9500, the taker's short (the vault's long) grows by 113 units, the depositor leaves again.
fn newcomer_lever(w: &mut W) {
    let (kp, _, _) = portfolio(w, 1);
    let ttok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), 9_500 * U);
    let rec = create_prog_acc_kp(&mut w.svm, &w.pv_prog, PV_REC_SIZE);
    w.tick(1, 100 * U);
    w.claim_all();
    let ix = with_fresh_pv_receipt(ix_deposit_pv_open(w.pv_prog, w.vault, rec.pubkey(), kp.pubkey(), ttok, w.dex,
        w.pfl, w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, 9_500 * U, &[w.m], w.amm, &[w.feed]));
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &kp, &rec]);
    let (t, tp) = (w.taker.insecure_clone(), w.taker_pfl);
    let e0 = w.cap();
    trade(w, &t, tp, 0, false, 113);
    println!("RESULT y2 vault equity before / after the 113-unit fill: {e0} / {}", w.cap());
    w.mv(100 * U);
    w.claim_all();
    let sh = read_u64(&w.svm, &rec.pubkey(), PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, rec.pubkey(), kp.pubkey(), w.pfl, w.prog, sh, &[w.m]);
    send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &kp]);
    let u = w.slot + DELAY;
    while w.slot < u { w.tick(2, 100 * U); }
    let ixs = [w.refresh_ix(w.pfl), ix_withdraw_pv_open(w.pv_prog, w.vault, rec.pubkey(), kp.pubkey(), ttok,
        w.dex, w.pfl, w.pda, w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, sh, &[w.m], w.amm, &[w.feed])];
    send_ixs_ok(&mut w.svm, &ixs, &w.payer, &[&w.payer, &kp]);
    println!("RESULT y2 newcomer deposited {}, got back {}", 9_500 * U, token_amount(&w.svm, &ttok));
}

/// What the queued owner is paid after a later price move, with and without the new position. The taker
/// closes everything at the new price, then the owner either keeps the old request or cancels and re-requests.
#[test]
fn forced_settle_y3_value_of_queued_shares_after_new_fills() {
    for price in [95 * U, 105 * U] {
        for lever in [false, true] {
            for requeue in [false, true] {
                y3(price, lever, requeue);
            }
        }
    }
}

fn y3(price: u64, lever: bool, requeue: bool) {
    let mut w = W::cfg(Cfg { units: 80, ..Cfg::default() });
    w.mv(100 * U);
    w.claim_all();
    w.request();
    if lever {
        newcomer_lever(&mut w);
    }
    w.mv(price);
    w.claim_all();
    let (t, tp) = (w.taker.insecure_clone(), w.taker_pfl);
    trade(&mut w, &t, tp, 1, false, if lever { 193 } else { 80 });
    let v = w.vic.insecure_clone();
    if requeue {
        let cancel = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey());
        send_ok(&mut w.svm, cancel, &w.payer, &[&w.payer, &v]);
        w.request();
    }
    w.mature();
    w.tick(1, price);
    let before = token_amount(&w.svm, &w.vic_tok);
    let all = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
    // The vault is flat after the close, so there is no leg to refresh.
    let ixs = [w.exit_ix(false, all)];
    let res = code(&mut w, &ixs, &v);
    println!("RESULT y3 price {} lever {lever} requeue {requeue}: Op 3 {res}, paid {}, vault equity left {}, unclaimed {}",
        price / U, token_amount(&w.svm, &w.vic_tok) - before, w.cap(), w.pos_pnl());
}

/// Cooldown 0: reopen and re-arm in one transaction leaves no room for a new position. Today's binary reaches
/// "armed AMM, nothing armed left, requests queued" by cancelling the whole armed request and queueing again.
#[test]
fn forced_settle_y4_reopen_and_rearm_in_one_transaction() {
    for rearm in [false, true] {
        let mut w = W::cfg(Cfg { units: 40, ..Cfg::default() });
        w.mv(100 * U);
        w.refresh_vault();
        let a = w.alice.insecure_clone();
        let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
        let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
        let cancel = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey());
        let arm = ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
        let reopen = ix_cancel_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
        send_ok(&mut w.svm, req.clone(), &w.payer, &[&w.payer, &a]);
        send_ok(&mut w.svm, arm.clone(), &w.payer, &[&w.payer]);
        send_ok(&mut w.svm, cancel, &w.payer, &[&w.payer, &a]);
        w.svm.expire_blockhash();
        send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &a]);
        w.tick(1, 100 * U);
        w.claim_all();
        let t = w.taker.insecure_clone();
        let fill = ix_trade_with_matcher(w.prog, w.dex, w.m, w.taker_pfl, t.pubkey(), w.pfl, w.amm_prog, w.amm,
            Some(w.feed), 0, false, U, 98 * U);
        let mut ixs = vec![reopen];
        if rearm { ixs.push(arm); }
        ixs.push(fill.clone());
        let res = code(&mut w, &ixs, &t);
        println!("RESULT y4 one tx [reopen{}, increasing fill]: {res}", if rearm { ", re-arm" } else { "" });
        if rearm {
            ixs.pop();
            let res = code(&mut w, &ixs, &t);
            println!("RESULT y4 one tx [reopen, re-arm]: {res}");
            let res = code(&mut w, &[fill], &t);
            println!("RESULT y4 increasing fill after it, same slot: {res}");
        }
    }
}

/// Alice (1500 of 2500, 60%) has a due request that cannot be paid. A newcomer's deposit makes it payable, a
/// small fill takes that away again; Alice can then arm. The AMM is not armed (the state after a reopening).
#[test]
fn forced_settle_y5_deposit_and_fill_after_a_reopening_blocks_a_majority_owner() {
    let mut w = W::cfg(Cfg { units: 24, alice: 1_500 * U, ..Cfg::default() });
    w.mv(100 * U);
    w.claim_all();
    let a = w.alice.insecure_clone();
    let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &a]);
    let unlock = w.slot + DELAY;
    while w.slot < unlock { w.tick(2, 100 * U); }
    let pay = |w: &mut W, label: &str| {
        let a = w.alice.insecure_clone();
        let ixs = [w.refresh_ix(w.pfl), w.exit_ix(true, shares)];
        // Simulated only: nothing is paid.
        let mut tx = Transaction::new_with_payer(&ixs, Some(&a.pubkey()));
        w.svm.expire_blockhash();
        tx.sign(&[&a], w.svm.latest_blockhash());
        let res = w.svm.simulate_transaction(tx).map(|_| "ok".to_string())
            .unwrap_or_else(|e| format!("{:?}", e.err));
        println!("RESULT y5 {label}: equity {} IM {}; 60% owner's full Op 3: {res}", w.cap(),
            read_u64(&w.svm, &w.pfl, 104));
    };
    pay(&mut w, "due, before anyone acts");

    let (kp, _, _) = portfolio(&mut w, 1);
    w.tick(1, 100 * U);
    w.claim_all();
    let ttok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), 300 * U);
    let rec = create_prog_acc_kp(&mut w.svm, &w.pv_prog, PV_REC_SIZE);
    let ix = with_fresh_pv_receipt(ix_deposit_pv_open(w.pv_prog, w.vault, rec.pubkey(), kp.pubkey(), ttok, w.dex,
        w.pfl, w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, 300 * U, &[w.m], w.amm, &[w.feed]));
    send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &kp, &rec]);
    pay(&mut w, "after a 300 deposit (all queued could be paid)");
    let (t, tp) = (w.taker.insecure_clone(), w.taker_pfl);
    trade(&mut w, &t, tp, 0, false, 3);
    pay(&mut w, "after a 3-unit fill");
    let arm = ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
    let ixs = [w.refresh_ix(w.pfl), arm];
    let res = code(&mut w, &ixs, &a);
    println!("RESULT y5 then refresh + Op 7: {res}");
}

/// Size of a reopen transaction on a vault with 8 markets and 8 feeds (dummy keys; nothing is executed).
#[test]
fn forced_settle_y6_reopen_transaction_size_with_eight_markets() {
    let k = Address::new_unique;
    let (perc, vault_prog, dex, pfl, payer) = (k(), k(), k(), k(), Keypair::new());
    let mkts: Vec<Address> = (0..8).map(|_| k()).collect();
    let mut metas = vec![AccountMeta::new(k(), false), AccountMeta::new_readonly(pfl, false),
        AccountMeta::new_readonly(k(), false), AccountMeta::new_readonly(k(), false), AccountMeta::new(k(), false),
        AccountMeta::new_readonly(perc, false)];
    metas.extend(mkts.iter().map(|m| AccountMeta::new_readonly(*m, false)));
    metas.extend((0..8).map(|_| AccountMeta::new_readonly(k(), false)));
    let reopen = Instruction { program_id: vault_prog, accounts: metas, data: vec![8] };
    let mut with_refresh: Vec<Instruction> = mkts.iter().map(|m| ix_refresh_leg(perc, dex, *m, pfl, false)).collect();
    with_refresh.push(reopen.clone());
    for (name, ixs) in [("reopen alone", vec![reopen]), ("8 refreshes + reopen", with_refresh)] {
        let tx = Transaction::new_with_payer(&ixs, Some(&payer.pubkey()));
        let m = &tx.message;
        // One signature, header, keys, blockhash, then the instructions.
        let size = 1 + 64 + 3 + 1 + 32 * m.account_keys.len() + 32 + 1
            + m.instructions.iter().map(|i| 1 + 1 + i.accounts.len() + 1 + i.data.len()).sum::<usize>();
        println!("RESULT y6 {name}: {} keys, {size} bytes of 1232", m.account_keys.len());
    }
}

/// A stranger pays straight into the vault's portfolio through Core (no vault deposit, no shares).
#[test]
fn forced_settle_y7_stranger_gift_to_the_vault_portfolio() {
    let mut w = W::cfg(Cfg { units: 24, alice: 1_500 * U, ..Cfg::default() });
    w.mv(100 * U);
    w.claim_all();
    let a = w.alice.insecure_clone();
    let shares = read_u64(&w.svm, &w.alice_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.alice_rec, a.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    send_ok(&mut w.svm, req, &w.payer, &[&w.payer, &a]);
    let unlock = w.slot + DELAY;
    while w.slot < unlock { w.tick(2, 100 * U); }
    let arm = ix_request_vault_amm_exit(w.pv_prog, w.vault, w.pfl, w.pda, w.amm_prog, w.amm);
    let short = |w: &mut W| {
        // Simulated: would Op 7 pass, i.e. is the vault short?
        let mut tx = Transaction::new_with_payer(&[w.refresh_ix(w.pfl), arm.clone()], Some(&w.payer.pubkey()));
        w.svm.expire_blockhash();
        tx.sign(&[&w.payer], w.svm.latest_blockhash());
        w.svm.simulate_transaction(tx).map(|_| "ok".to_string()).unwrap_or_else(|e| format!("{:?}", e.err))
    };
    let r = short(&mut w);
    println!("RESULT y7 Op 7 before the payment: {r}");
    let donor = Keypair::new();
    w.svm.airdrop(&donor.pubkey(), 1_000_000_000).unwrap();
    let tok = create_tok_acc(&mut w.svm, &w.mint, &donor.pubkey(), 500 * U);
    let e0 = w.cap();
    send_ok(&mut w.svm, ix_deposit_collateral(w.prog, w.dex, w.pfl, donor.pubkey(), tok, w.mint, w.dex_vault,
        TOKEN_PROGRAM_ID, 500 * U), &w.payer, &[&w.payer, &donor]);
    println!("RESULT y7 stranger's Core deposit into the vault portfolio: equity {e0} -> {}", w.cap());
    let r = short(&mut w);
    println!("RESULT y7 Op 7 after the payment: {r}");
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(true, shares)];
    w.svm.expire_blockhash();
    let meta = send_ixs_try_meta(&mut w, &ixs, &a);
    println!("RESULT y7 the queued owner's full Op 3 after it: {meta}");
}

fn send_ixs_try_meta(w: &mut W, ixs: &[Instruction], kp: &Keypair) -> String {
    let mut tx = Transaction::new_with_payer(ixs, Some(&kp.pubkey()));
    tx.sign(&[kp], w.svm.latest_blockhash());
    match w.svm.send_transaction(tx) {
        Ok(m) => format!("ok, {} CU for refresh + Op 3 on one market", m.compute_units_consumed),
        Err(e) => format!("{:?}", e.err),
    }
}
