//! Core on the real virtual machine: a position without contracts that waits for an unpaid gain, on a side that was cut.
//! Its price counter is that of the market and not 0, and it must not stop its owner from anything elsewhere.
use super::*;
use crate::amm::*;
use crate::new_market::Terms;
use crate::world::*;

/// The smallest amount a position can be: a millionth of a contract. After a cut it is worth no contracts.
const CRUMB: u64 = 1;

struct State {
    w: World,
    a: Address,
    b: Address,
    p: Owner,
    bob: Owner,
}

/// P is short a crumb in market A and buys `in_b` in market B from Bob. Ann goes broke in A, which cuts the short side.
/// A, which winds down with that, has P's position cleared before the losers have paid.
fn state(money: u64, in_b: u64) -> State {
    let mut w = World::new();
    let a = w.market_with(&Terms { im_bps: 1_050, ..w.terms() });
    let b = w.market();
    let p = w.owner(money);
    let (ann, cat) = (w.owner(46 * U), w.owner(300 * U));
    let (amm, dan, eve, bob) = (w.owner(1_000 * U), w.owner(300 * U), w.owner(300 * U), w.owner(1_000 * U));
    w.trade(b, &p, &bob, in_b).unwrap();
    w.trade(a, &ann, &amm, 4 * U).unwrap();
    w.trade(a, &cat, &amm, 6 * U).unwrap();
    w.trade(a, &eve, &dan, 3 * U).unwrap();
    w.trade(a, &cat, &p, CRUMB).unwrap();
    w.prices_without_keeper(&[(a, 88 * U)]);
    w.send(w.whole_portfolio_ix(vec![12], ann.pfl), &[]).unwrap();
    // only winners are refreshed: the market owes more than it has
    for o in [&amm, &dan] {
        w.refresh(o.pfl);
    }
    // A winds down by itself; B's price must be young for what follows
    assert_ne!(w.of_market(a, "status"), 0, "the market is not active");
    w.refresh(p.pfl);
    w.send(w.clear_ix(a, p.pfl), &[]).unwrap();
    assert!(w.position(p.pfl, a).is_some(), "the record stays");
    assert_eq!(w.contracts(&p, a), 0);
    assert!(w.of_position(&p, a, "posPnl") > 0, "a gain that is not paid");
    assert!(w.of_position(&p, a, "entryK") != 0, "otherwise this tests nothing");
    assert!(w.of_market(a, "totalPosPnl") > w.of_market(a, "realizedPool"), "the market cannot pay");
    State { w, a, b, p, bob }
}

/// Op 11: P trades in the other market.
#[test]
fn a_waiting_record_does_not_stop_a_trade() {
    let State { mut w, a, b, p, bob } = state(100 * U, U);
    let before = w.position(p.pfl, a);
    w.trade(b, &p, &bob, U).unwrap();
    assert_eq!((w.contracts(&p, b), w.position(p.pfl, a)), (2 * U, before));
    w.check();
}

/// Op 23: P asks a matcher.
#[test]
fn a_waiting_record_does_not_stop_a_taker() {
    let State { mut w, a, b, p, .. } = state(100 * U, U);
    let before = w.position(p.pfl, a);
    let amm = prop_amm(&mut w, 1_000 * U, &[b]);
    fill(&mut w, &amm, &p, &[buy(b, U)]).unwrap();
    assert_eq!((w.contracts(&p, b), w.position(p.pfl, a)), (2 * U, before));
    w.check();
}

/// Op 23: P is the one whose matcher is asked.
#[test]
fn a_waiting_record_does_not_stop_a_maker() {
    let State { mut w, a, b, p, bob } = state(100 * U, U);
    let before = w.position(p.pfl, a);
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("propamm.so")).unwrap();
    let context = create_prog_acc_kp(&mut w.svm, &program, PROP_AMM_SIZE);
    let ids = [w.of_market(b, "marketId")];
    let adapters = [Address::new_unique()];
    let ix = ix_init_prop_amm(program, context.pubkey(), p.kp.pubkey(), 0, 50, 10, 20 * U, &ids,
        Address::new_unique(), &adapters, 1_000, 0);
    w.send(ix, &[&p.kp, &context]).unwrap();
    let context = context.pubkey();
    w.send(ix_set_portfolio_matcher(w.core, p.pfl, p.kp.pubkey(), Some(context)), &[&p.kp]).unwrap();
    let amm = Amm { program, context, owner: p };
    fill(&mut w, &amm, &bob, &[buy(b, U / 2)]).unwrap();
    assert_eq!((w.contracts(&amm.owner, b), w.position(amm.owner.pfl, a)), (U / 2, before));
    w.check();
}

/// Op 15: P's lock in the other market is short and P has nothing free, so somebody takes the position over.
#[test]
fn a_waiting_record_does_not_stop_a_takeover() {
    let State { mut w, a, b, p, .. } = state(10 * U + 1_000, U);
    let before = w.position(p.pfl, a);
    let taker = w.owner(1_000 * U);
    w.prices_without_keeper(&[(b, 93 * U)]);
    w.refresh(p.pfl);
    assert!(w.of_position(&p, b, "lockedMm") < w.of_position(&p, b, "cachedMm"), "the lock is short");
    w.takeover(b, &p, &taker).unwrap();
    assert!(w.contracts(&p, b) < U && w.contracts(&taker, b) > 0);
    assert_eq!(w.position(p.pfl, a), before);
    w.check();
}
