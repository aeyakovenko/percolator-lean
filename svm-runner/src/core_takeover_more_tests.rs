//! More stories of takeovers (Op 15), beside those in `core_takeover_tests.rs`: pieces at one price, a gain that the
//! market can pay, an old price in another market of the taker, the smallest piece, two quantities, sixteen markets.
//! Every refusal has a call next to it that differs in one thing and works.
use super::*;
use crate::core_takeover_tests::many_markets;
use crate::new_market::Terms;
use crate::world::*;

/// "Everything that is needed".
const ALL: u64 = u64::MAX;

/// Refreshes both and sends the takeover alone.
fn take(w: &mut World, loser: &Owner, taker: &Owner, mkt: Address, asks: u64) -> Sent {
    w.refresh(loser.pfl);
    w.refresh(taker.pfl);
    w.send(w.takeover_ix(mkt, loser.pfl, taker, asks), &[&taker.kp])
}

/// The program refuses the takeover, after both were refreshed.
fn not_taken(w: &mut World, loser: &Owner, taker: &Owner, mkt: Address, asks: u64, why: &str) {
    w.refresh(loser.pfl);
    w.refresh(taker.pfl);
    let ix = w.takeover_ix(mkt, loser.pfl, taker, asks);
    w.refused(ix, &[&taker.kp], why);
}

/// The market's share of the value of `qty`.
fn market_fee(w: &World, mkt: Address, qty: u64) -> u64 {
    let value = qty as u128 * w.of_market(mkt, "markPrice") as u128 / U as u128;
    (value * w.terms().liq_fee_bps as u128 / 10_000) as u64
}

/// Ann is long 10 contracts against Bob with `money`, and Cat has $1000 and nothing else. Nobody has moved yet.
fn long_against_bob(terms: fn(&World) -> Terms, money: u64) -> (World, Address, Owner, Owner, Owner) {
    let mut w = World::new();
    let terms = terms(&w);
    let btc = w.market_with(&terms);
    let (ann, bob, cat) = (w.owner(money), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    (w, btc, ann, bob, cat)
}

/// A takeover in two pieces. Each moves contracts to the taker and the fee out of the loser's lock. The second asks for
/// everything and leaves a full lock. Together they cost no more than the market's share of what was taken.
#[test]
fn in_pieces() {
    let (mut w, btc, ann, _bob, cat) = long_against_bob(World::terms, 100 * U);
    not_taken(&mut w, &ann, &cat, btc, ALL, "a full lock");
    w.prices_without_keeper(&[(btc, 93 * U)]);
    w.refresh(ann.pfl);
    let first = w.takeover_ix(btc, ann.pfl, &cat, U);
    let (cu, bytes) = w.send(first, &[&cat.kp]).unwrap();
    println!("       [core] a takeover, one market: {cu} CU, {bytes} bytes");
    assert_eq!((w.contracts(&ann, btc), w.contracts(&cat, btc)), (9 * U, U));
    let fee1 = market_fee(&w, btc, U);
    assert_eq!((w.money(&ann), w.money(&cat)), (30 * U - fee1, 1_000 * U + fee1));
    assert!(w.of_position(&ann, btc, "lockedMm") < w.of_position(&ann, btc, "cachedMm"), "more is needed");

    take(&mut w, &ann, &cat, btc, ALL).unwrap();
    let left = w.contracts(&ann, btc);
    assert!(0 < left && left < 9 * U, "not everything was needed");
    assert_eq!(w.contracts(&cat, btc), 10 * U - left);
    assert_eq!(w.of_position(&ann, btc, "lockedMm"), w.of_position(&ann, btc, "cachedMm"));
    let fees = 30 * U - w.money(&ann);
    assert!(fee1 < fees && fees <= market_fee(&w, btc, 10 * U - left), "{fees}");
    assert_eq!(w.money(&cat), 1_000 * U + fees);
    not_taken(&mut w, &ann, &cat, btc, ALL, "the lock is full again");
    w.check();
}

/// With the smallest piece of $20 of value, less is refused unless it is all that is needed.
#[test]
fn a_too_small_piece() {
    fn terms(w: &World) -> Terms {
        Terms { min_mm: U, ..w.terms() }
    }
    let (mut w, btc, ann, _bob, cat) = long_against_bob(terms, 100 * U);
    w.prices_without_keeper(&[(btc, 93 * U)]);
    // $20 are 0.215 contracts here
    not_taken(&mut w, &ann, &cat, btc, U / 5, "smaller than the smallest piece");
    take(&mut w, &ann, &cat, btc, U / 4).unwrap();
    assert_eq!(w.contracts(&cat, btc), U / 4);
    w.check();
}

/// Once the loser of the winning market has paid, the gain can be paid, and the takeover wants the refresh first: in
/// one transaction with it.
#[test]
fn a_payable_gain_is_paid_first() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(120 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    let dan = w.owner(1_000 * U);
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &dan, &ann, U).unwrap();
    w.prices_without_keeper(&[(btc, 92 * U), (eth, 92 * U)]);
    w.refresh(ann.pfl);
    w.refresh(dan.pfl);
    assert_eq!(w.money(&ann), 40 * U);
    let alone = w.takeover_ix(btc, ann.pfl, &cat, ALL);
    w.refused(alone.clone(), &[&cat.kp], "a gain that the market can pay");
    let refresh = w.whole_portfolio_ix(vec![10], ann.pfl);
    w.send_all(&[refresh, alone], &[&cat.kp]).unwrap();
    assert!(w.contracts(&ann, btc) < 10 * U);
    assert!(w.money(&ann) > 47 * U, "the $8 of gain, less the fee");
    w.check();
}

/// The taker's own markets need young prices too.
#[test]
fn an_old_market_of_the_taker() {
    let (mut w, btc, ann, _bob, cat) = long_against_bob(World::terms, 100 * U);
    let sol = w.market();
    let dan = w.owner(1_000 * U);
    w.trade(sol, &cat, &dan, U).unwrap();
    w.prices_without_keeper(&[(btc, 93 * U)]);
    w.refresh(ann.pfl);
    w.refresh(cat.pfl);
    w.wait(MAX_STALENESS + 1);
    w.price(btc, 93 * U);
    not_taken(&mut w, &ann, &cat, btc, ALL, "the price of the taker's other market is old");
    w.price(sol, PRICE);
    take(&mut w, &ann, &cat, btc, ALL).unwrap();
    w.check();
}

/// Exactly one market is asked for.
#[test]
fn exactly_one_quantity() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, cat) = (w.owner(101 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(btc, &ann, &bob, 10 * U).unwrap();
    w.trade(eth, &ann, &bob, U / 10).unwrap();
    w.prices_without_keeper(&[(btc, 93 * U)]);
    w.refresh(ann.pfl);
    // both markets are passed, because Ann holds both: the second quantity starts at byte 9
    let right = w.takeover_ix(btc, ann.pfl, &cat, ALL);
    let mut two = right;
    two.data[9..17].copy_from_slice(&ALL.to_le_bytes());
    w.refused(two, &[&cat.kp], "two quantities");
    take(&mut w, &ann, &cat, btc, ALL).unwrap();
    assert_eq!(w.contracts(&ann, eth), U / 10);
    w.check();
}

/// With sixteen passed markets the taker holds eight others, so there is no place for this one. Fifteen work.
#[test]
fn sixteen_markets_are_too_many() {
    for (same, works) in [(1, true), (0, false)] {
        let mut w = World::new();
        let (mkt, ann, cat) = many_markets(&mut w, 8, same);
        w.refresh(ann.pfl);
        w.refresh(cat.pfl);
        // Cat does not hold `mkt` if nothing is the same
        assert_eq!(w.contracts(&cat, mkt) > 0, works);
        let ix = w.takeover_ix(mkt, ann.pfl, &cat, u64::MAX);
        let sent = w.send(ix, &[&cat.kp]);
        assert_eq!(sent.is_ok(), works, "{sent:?}");
    }
}
