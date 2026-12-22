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
        let (kp, _, _) = portfolio(&mut w, 1);
        let ttok = create_tok_acc(&mut w.svm, &w.mint, &kp.pubkey(), 9_500 * U);
        let rec = create_prog_acc_kp(&mut w.svm, &w.pv_prog, PV_REC_SIZE);
        w.tick(1, 100 * U);
        w.claim_all();
        let ix = with_fresh_pv_receipt(ix_deposit_pv_open(w.pv_prog, w.vault, rec.pubkey(), kp.pubkey(), ttok, w.dex,
            w.pfl, w.mint, w.dex_vault, TOKEN_PROGRAM_ID, w.prog, 9_500 * U, &[w.m], w.amm, &[w.feed]));
        send_ok(&mut w.svm, ix, &w.payer, &[&w.payer, &kp, &rec]);
        let (t, tp) = (w.taker.insecure_clone(), w.taker_pfl);
        let e0 = w.cap();
        trade(&mut w, &t, tp, 0, false, 113);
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
        let res = code(&mut w, &[arm], &payer);
        println!("RESULT y2 lever {lever}: Op 7 with only the victim's request queued: {res}");
    }
}
