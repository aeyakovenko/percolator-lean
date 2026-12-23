
/// scratch
#[test]
fn zz_two_winners_count_the_same_money() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, cat, bob) = (w.owner(36 * U), w.owner(41 * U), w.owner(1_000 * U));
    let (paying, late) = (w.owner(500 * U), w.owner(500 * U));
    for o in [&ann, &cat] { w.trade(OPEN, btc, o, &bob, U).unwrap(); }
    w.trade(OPEN, eth, &paying, &ann, U).unwrap();
    w.trade(OPEN, eth, &late, &ann, U).unwrap();
    w.trade(OPEN, eth, &late, &cat, 2 * U).unwrap();
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(bob.pfl, btc);
    w.refresh(paying.pfl, eth);
    for o in [&ann, &cat] {
        w.refresh(o.pfl, btc);
        w.refresh(o.pfl, eth);
        println!("SCR money {} pool {} owed {}", w.money(o), w.of_market(eth, "realizedPool"), w.of_market(eth, "totalPosPnl"));
        let r = w.trade(OPEN, btc, o, &bob, U);
        println!("SCR open {:?} need {} has {}", r, w.of_portfolio(o.pfl, "totalIm"), w.money(o));
        let r = w.trade(OPEN, btc, o, &bob, 1000);
        println!("SCR a little more {:?}", r);
    }
}
