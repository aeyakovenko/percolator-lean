//! The exit's exact-spot gate (`markPrice == feed price`, error 509) against feed updates and price jumps.
//! `publish` stands for an update of the pinned feed account.
use super::*;

/// `None` when the transaction succeeds, else its error. Sends it only on success.
fn attempt(w: &mut W, ixs: &[Instruction], signer: &Keypair) -> Option<String> {
    w.svm.expire_blockhash();
    send_ixs_try(&mut w.svm, ixs, signer, &[signer]).err().map(|e| {
        e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next()).unwrap_or("?").to_string()
    })
}
fn show(r: Option<String>) -> String { r.map(|e| format!("refused {e}")).unwrap_or_else(|| "ok".into()) }

fn matured() -> W {
    let mut w = W::new(80, 10_000 * U);
    w.mv(100 * U);
    w.refresh_vault();
    w.request();
    w.mature();
    w
}
fn next_slot(w: &mut W) {
    w.slot += 1;
    set_slot(&mut w.svm, w.slot);
}
/// The owner's two ways to leave in the current slot: with and without their own crank.
fn owner_tries(w: &mut W) -> (Option<String>, Option<String>) {
    let v = w.vic.insecure_clone();
    let all = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
    let plain = [w.refresh_ix(w.pfl), w.exit_ix(false, all)];
    let cranked = [w.crank_ix(), w.refresh_ix(w.pfl), w.exit_ix(false, all)];
    let a = attempt(w, &plain, &v);
    if a.is_none() { return (None, None); }
    (a, attempt(w, &cranked, &v))
}

#[test]
fn forced_settle_x1_update_after_the_crank() {
    let mut w = matured();
    next_slot(&mut w);
    let s = w.stranger.insecure_clone();
    let crank = w.crank_ix();
    send_ixs_ok(&mut w.svm, &[crank], &s, &[&s]);
    w.publish(100 * U + 1); // one millionth of a dollar
    let (plain, cranked) = owner_tries(&mut w);
    println!("RESULT x1 update by 0.000001 after the slot's crank: owner without crank {}, with crank {}",
        show(plain), show(cranked));
    next_slot(&mut w);
    let (plain, cranked) = owner_tries(&mut w);
    println!("RESULT x1 next slot: without crank {}, with own crank {}", show(plain), show(cranked));
}

/// The stranger takes the market's one price of each slot first, then updates the feed.
#[test]
fn forced_settle_x2_block_slot_after_slot() {
    for (label, stranger_cranks) in [("feed updates only", false), ("crank then update", true)] {
        let mut w = matured();
        let s = w.stranger.insecure_clone();
        let mut blocked = 0;
        for i in 0..20u64 {
            next_slot(&mut w);
            if stranger_cranks {
                let crank = w.crank_ix();
                send_ixs_ok(&mut w.svm, &[crank], &s, &[&s]);
            }
            w.publish(100 * U + 1 + (i & 1));
            let (plain, cranked) = owner_tries(&mut w);
            if cranked.is_none() { break; }
            assert!(plain.as_deref().unwrap().contains("509"), "{plain:?}");
            assert!(cranked.as_deref().unwrap().contains(if stranger_cranks { "126" } else { "509" }), "{cranked:?}");
            blocked += 1;
        }
        println!("RESULT x2 {label}: owner blocked in {blocked} of 20 slots");
    }
}

/// No attacker: the feed jumps once and stays. Count the slots in which the owner's own bundle is refused.
#[test]
fn forced_settle_x3_jump() {
    for (every, pct) in [(1u64, -1i64), (1, -5), (1, -10), (1, -20), (1, 10), (2, -1), (2, -10)] {
        let mut w = matured();
        let target = (100 * U as i64 + pct * U as i64) as u64;
        next_slot(&mut w);
        w.publish(target);
        let s = w.stranger.insecure_clone();
        let mut slots = 0;
        loop {
            let (_, cranked) = owner_tries(&mut w);
            if cranked.is_none() { break; }
            assert!(cranked.as_deref().unwrap().contains("509"), "{cranked:?}");
            // A keeper cranks every `every` slots.
            if slots % every == 0 {
                let crank = w.crank_ix();
                send_ixs_ok(&mut w.svm, &[crank], &s, &[&s]);
            }
            slots += 1;
            next_slot(&mut w);
            assert!(slots < 500);
        }
        println!("RESULT x3 jump {pct}%, keeper crank every {every} slot(s): exit closed for {slots} slots");
    }
}

/// What stays open while the mark is on its way.
#[test]
fn forced_settle_x4_other_ops_during_a_ramp() {
    let mut w = matured();
    next_slot(&mut w);
    w.publish(90 * U);
    let s = w.stranger.insecure_clone();
    let ixs = [w.crank_ix(), w.refresh_ix(w.pfl), w.settle_ix()];
    println!("RESULT x4 mid-ramp Op 9: {}", show(attempt(&mut w, &ixs, &s)));
    let v = w.vic.insecure_clone();
    let cancel = ix_cancel_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey());
    println!("RESULT x4 mid-ramp Op 6: {}", show(attempt(&mut w, &[cancel], &v)));
    let shares = read_u64(&w.svm, &w.vic_rec, PVR_SHARES);
    let req = ix_request_withdraw_pv(w.pv_prog, w.vault, w.vic_rec, v.pubkey(), w.pfl, w.prog, shares, &[w.m]);
    next_slot(&mut w);
    let ixs = [w.crank_ix(), w.refresh_ix(w.pfl), req];
    println!("RESULT x4 mid-ramp Op 5: {} (mark {}, feed {})", show(attempt(&mut w, &ixs, &v)), w.mark(), w.price);
}

/// Between the stranger's crank and the feed update, the same slot is still open without a crank.
#[test]
fn forced_settle_x5_between_crank_and_update() {
    let mut w = matured();
    next_slot(&mut w);
    let s = w.stranger.insecure_clone();
    let crank = w.crank_ix();
    send_ixs_ok(&mut w.svm, &[crank], &s, &[&s]);
    let v = w.vic.insecure_clone();
    let ixs = [w.refresh_ix(w.pfl), w.exit_ix(false, read_u64(&w.svm, &w.vic_rec, PVR_SHARES))];
    println!("RESULT x5 after the stranger's crank, before the update: owner without a crank {}",
        show(attempt(&mut w, &ixs, &v)));
}
