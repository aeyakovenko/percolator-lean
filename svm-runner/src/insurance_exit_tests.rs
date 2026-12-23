//! Insurance Ops 4 (`RequestWithdraw`), 5 (`CancelWithdraw`) and 6 (`Forfeit`) on the certified ELF.
//!
//! Spot checks: what is refused, with a control that differs in one thing. A refused instruction changes no account.
use super::insurance_deposit_tests::World;
use super::*;

const DELAY: u64 = 50;

/// A pool with a waiting time, and an LP who holds shares.
fn world() -> World {
    let mut w = World::with_delay(DELAY);
    let ix = w.deposit();
    w.accepted(ix);
    w
}

fn request(w: &World, shares: u64) -> Instruction {
    ix_ins_request_withdraw(w.ins, w.pool, w.receipt.pubkey(), w.lp.pubkey(), w.mkt, shares)
}

fn cancel(w: &World) -> Instruction {
    ix_ins_cancel_withdraw(w.ins, w.receipt.pubkey(), w.lp.pubkey())
}

fn forfeit(w: &World) -> Instruction {
    ix_ins_forfeit(w.ins, w.pool, w.receipt.pubkey(), w.lp.pubkey(), w.mkt)
}

fn ok(w: &mut World, ix: Instruction) {
    send_ok(&mut w.e.svm, ix, &w.e.payer, &[&w.e.payer, &w.lp]);
}

fn refused(w: &mut World, ix: Instruction, code: &str, label: &str) {
    let before = w.accounts();
    w.e.svm.expire_blockhash();
    let tx = Transaction::new(
        &[&w.e.payer, &w.lp], Message::new(&[ix], Some(&w.e.payer.pubkey())), w.e.svm.latest_blockhash(),
    );
    let err = w.e.svm.send_transaction(tx).expect_err(label);
    assert_eq!(format!("{:?}", err.err), format!("InstructionError(0, {code})"), "{label}");
    assert_eq!(before, w.accounts(), "a refused instruction changed an account: {label}");
}

fn field(w: &World, offset: usize) -> u64 {
    read_u64(&w.e.svm, &w.receipt.pubkey(), offset)
}

/// Overwrite one u64 of the market.
fn set_market(w: &mut World, offset: usize, value: u64) {
    let mut mkt = w.e.svm.get_account(&w.mkt).unwrap();
    mkt.data[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    w.e.svm.set_account(w.mkt, mkt).unwrap();
}

#[test]
fn cancel_needs_a_request() {
    let mut w = world();
    let ix = cancel(&w);
    refused(&mut w, ix.clone(), "Custom(511)", "nothing is requested");
    let ask = request(&w, 1_000);
    ok(&mut w, ask);
    assert_eq!(field(&w, INS_REC_PENDING), 1_000);
    ok(&mut w, ix);
    assert_eq!(field(&w, INS_REC_PENDING), 0);
}

#[test]
fn extra_accounts_are_refused() {
    let mut w = world();
    let extra = AccountMeta::new_readonly(Keypair::new().pubkey(), false);
    let mut five = request(&w, 1_000);
    five.accounts.push(extra.clone());
    refused(&mut w, five, "InvalidArgument", "a fifth account for a request");
    let ask = request(&w, 1_000);
    ok(&mut w, ask);
    let mut three = cancel(&w);
    three.accounts.push(extra.clone());
    refused(&mut w, three, "InvalidArgument", "a third account for a cancellation");
    set_market(&mut w, MKT_INSURANCE, 0);
    let mut five = forfeit(&w);
    five.accounts.push(extra);
    refused(&mut w, five, "InvalidArgument", "a fifth account for a Forfeit");
    let ix = forfeit(&w);
    ok(&mut w, ix);
}

/// Shares can be given up only while they are worth nothing. An open request goes with them, and nothing has to be
/// waited for. Lent money counts, as it does for a request.
#[test]
fn forfeit_only_worthless_shares() {
    let mut w = world();
    let (shares, total) = (w.shares(), read_u64(&w.e.svm, &w.pool, INS_POOL_TOTAL_SHARES));
    let ask = request(&w, 1_000);
    ok(&mut w, ask);
    let ix = forfeit(&w);
    refused(&mut w, ix.clone(), "Custom(516)", "the shares are worth something");
    // One share is worth less than one unit, so all shares together must be measured.
    let one_unit = total.div_ceil(shares);
    set_market(&mut w, MKT_INSURANCE, one_unit);
    refused(&mut w, ix.clone(), "Custom(516)", "all shares together are worth one unit");
    set_market(&mut w, MKT_INSURANCE, 0);
    set_market(&mut w, MKT_INS_FRONTED, one_unit);
    refused(&mut w, ix.clone(), "Custom(516)", "all insurance is lent out, and it is worth one unit");
    set_market(&mut w, MKT_INS_FRONTED, one_unit - 1);
    ok(&mut w, ix);
    for offset in [INS_REC_SHARES, INS_REC_PENDING, INS_REC_UNLOCK, INS_REC_REQ_SLOT, INS_REC_EXIT_CAP] {
        assert_eq!(field(&w, offset), 0);
    }
    assert_eq!(read_u64(&w.e.svm, &w.pool, INS_POOL_TOTAL_SHARES), total - shares);
    let close = ix_ins_close_receipt(w.ins, w.receipt.pubkey(), w.lp.pubkey());
    let mut three = close.clone();
    three.accounts.push(AccountMeta::new_readonly(w.pool, false));
    refused(&mut w, three, "InvalidArgument", "a close names exactly two accounts");
    ok(&mut w, close);
}

/// All shares can be requested exactly when they cannot be given up.
#[test]
fn request_or_forfeit() {
    for (insurance, lent, buffer) in [(0, 0, 0), (0, 0, 9), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 2, 0), (1, 1, 0)] {
        let accepted = |ix: fn(&World) -> Instruction| {
            let mut w = world();
            set_market(&mut w, MKT_INSURANCE, insurance);
            set_market(&mut w, MKT_INS_FRONTED, lent);
            set_market(&mut w, MKT_BUFFER, buffer);
            let tx = Transaction::new(
                &[&w.e.payer, &w.lp], Message::new(&[ix(&w)], Some(&w.e.payer.pubkey())), w.e.svm.latest_blockhash(),
            );
            w.e.svm.send_transaction(tx).is_ok()
        };
        let (can_request, can_forfeit) = (accepted(|w| request(w, w.shares())), accepted(forfeit));
        // The locked first shares make one share worth a little less than its unit.
        assert_eq!(can_request, insurance + lent >= 2, "insurance {insurance}, lent {lent}");
        assert_ne!(can_request, can_forfeit, "insurance {insurance}, lent {lent}, buffer {buffer}");
    }
}

#[test]
fn only_the_owner_can_forfeit() {
    let mut w = world();
    set_market(&mut w, MKT_INSURANCE, 0);
    let ix = forfeit(&w);
    let owner = std::mem::replace(&mut w.lp, Keypair::new());
    let other = forfeit(&w);
    refused(&mut w, other, "Custom(111)", "someone else");
    w.lp = owner;
    ok(&mut w, ix);
}
