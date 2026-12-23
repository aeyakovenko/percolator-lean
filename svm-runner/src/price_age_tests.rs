//! How old may a price get? Each market chooses its own `maxStaleness`, at most a week.
//!
//! Spot checks on the compiled program: the largest value a market may choose, and that a silent market can be wound
//! down after its own limit and not before.
use super::*;

/// About a week, at 400 ms for one slot.
const WEEK: u64 = 1_512_000;
const HOUR: u64 = 9_000;

fn env() -> BoringEnv {
    BoringEnv::new(&std::fs::read(repo_root().join("build/percolator.so")).expect("run ./scripts/build-and-test.sh"))
}

/// Send a CreateMarket with this limit. Returns the market if it was accepted.
fn create(e: &mut BoringEnv, max_staleness: u64) -> Result<Address, String> {
    let mkt = create_prog_acc(&mut e.svm, &e.prog_id, MKT_SIZE);
    let ix = ix_create_market(
        e.prog_id, e.dex, mkt, e.mint, e.oracle.pubkey(), e.admin.pubkey(), 100 * POS_SCALE, 20, max_staleness,
        1000, 500, 100, 0, 50, 1_000_000 * POS_SCALE,
    );
    send(e, ix).map(|()| mkt)
}

fn wind_down(e: &mut BoringEnv, mkt: Address) -> Result<(), String> {
    let ix = ix_start_wind_down(e.prog_id, mkt, e.admin.pubkey());
    send(e, ix)
}

fn send(e: &mut BoringEnv, ix: Instruction) -> Result<(), String> {
    e.svm.expire_blockhash();
    let tx = Transaction::new(
        &[&e.payer, &e.admin], Message::new(&[ix], Some(&e.payer.pubkey())), e.svm.latest_blockhash(),
    );
    e.svm.send_transaction(tx).map(|_| ()).map_err(|f| format!("{:?}", f.err))
}

const TOO_YOUNG: &str = "InstructionError(0, Custom(105))";
const BAD_SETTING: &str = "InstructionError(0, Custom(103))";

#[test]
fn a_market_may_choose_up_to_a_week() {
    let mut e = env();
    let mkt = create(&mut e, WEEK).expect("a week is allowed");
    assert_eq!(read_u64(&e.svm, &mkt, MKT_MAX_STALENESS), WEEK);
    assert_eq!(create(&mut e, WEEK + 1), Err(BAD_SETTING.into()), "one slot more is refused");
    assert_eq!(create(&mut e, 0), Err(BAD_SETTING.into()), "zero is refused");
}

/// The market falls silent. Anybody may start the wind-down once its price is older than its own limit.
fn silent_until(limit: u64) {
    let mut e = env();
    let mkt = create(&mut e, limit).expect("market");
    e.advance_slot(limit);
    assert_eq!(wind_down(&mut e, mkt), Err(TOO_YOUNG.into()), "limit {limit}: the price is exactly as old as allowed");
    assert_eq!(read_u8(&e.svm, &mkt, MKT_STATUS), 0);
    e.advance_slot(1);
    assert_eq!(wind_down(&mut e, mkt), Ok(()), "limit {limit}: one slot later");
    assert_eq!(read_u8(&e.svm, &mkt, MKT_STATUS), 1);
}

#[test]
fn a_silent_market_ends_after_an_hour() {
    silent_until(HOUR);
}

#[test]
fn a_patient_market_waits_for_its_own_limit() {
    silent_until(WEEK);
}
