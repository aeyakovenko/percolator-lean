//! New money of a cross-margin buffer: what it lends on, what leaves first, and what Op 8 refuses.
use super::*;
use crate::new_market::Terms;
use crate::world::*;

/// A market with a cross-margin buffer that a key may take from.
fn funded() -> (World, Address, Keypair, Address) {
    let mut w = World::new();
    let funder = Keypair::new();
    w.svm.airdrop(&funder.pubkey(), 1_000_000_000).unwrap();
    let terms = Terms { cross_margin_buffer_auth: funder.pubkey(), ..w.terms() };
    let mkt = w.market_with(&terms);
    let tok = create_tok_acc(&mut w.svm, &w.mint, &funder.pubkey(), 1_000 * U);
    (w, mkt, funder, tok)
}

#[test]
fn compute_units_of_a_price_and_a_deposit() {
    let (mut w, mkt, funder, tok) = funded();
    w.wait(1);
    let (price, _) = w.price_if(mkt, PRICE + PRICE / 1000).unwrap();
    let ix = w.pay_ix(DEPOSIT_CROSS_MARGIN_BUFFER, mkt, funder.pubkey(), tok, 10 * U);
    let (first, _) = w.send(ix.clone(), &[&funder]).unwrap();
    let (second, _) = w.send(ix, &[&funder]).unwrap();
    println!("CU: Op 4 {price}, Op 8 {first} then {second}");
}

/// A deposit of the last hour is not lent on: the winner waits. After the next hour, and a price, it is.
#[test]
fn a_deposit_is_lent_on_only_after_an_hour() {
    let mut w = World::new();
    let btc = w.market_with(&Terms { max_front_bps: 5_000, ..w.terms() });
    let (ann, bob) = (w.owner(200 * U), w.owner(200 * U));
    w.trade(btc, &ann, &bob, 4 * U).unwrap();
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, btc, 200 * U);
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl); // Ann has not paid: the market owes Bob $48
    let now = |w: &World| (w.of_market(btc, "crossMarginLent"), w.of_market(btc, "totalPosPnl"));
    assert_eq!(now(&w), (0, 48 * U));
    w.hours(1);
    w.prices_without_keeper(&[(btc, 88 * U + 1_000)]);
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl);
    assert_eq!(now(&w), (0, 48 * U), "in the next hour it is still new");
    w.hours(1);
    w.prices_without_keeper(&[(btc, 88 * U + 1_000)]);
    w.prices_without_keeper(&[(btc, 88 * U)]);
    w.refresh(bob.pfl);
    assert_eq!(now(&w), (48 * U, 0));
    w.check();
}

/// What is taken out of the buffer is the new money first: the old money stays old.
#[test]
fn a_withdrawal_takes_new_money_first() {
    let (mut w, mkt, funder, tok) = funded();
    let now = |w: &World| (w.of_market(mkt, "crossMarginBuffer"), w.of_market(mkt, "newMoney"));
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, mkt, 50 * U);
    w.hours(2);
    w.donate(DEPOSIT_CROSS_MARGIN_BUFFER, mkt, 30 * U);
    assert_eq!(now(&w), (80 * U, 30 * U));
    let take = |w: &World, amount| w.pay_ix(WITHDRAW_CROSS_MARGIN_BUFFER, mkt, funder.pubkey(), tok, amount);
    w.send(take(&w, 20 * U), &[&funder]).unwrap();
    assert_eq!(now(&w), (60 * U, 10 * U));
    w.send(take(&w, 15 * U), &[&funder]).unwrap();
    assert_eq!(now(&w), (45 * U, 0));
    w.check();
}

/// The buffer with what it has lent stays within one field. The record is written by hand: no run gets there.
#[test]
fn a_deposit_over_the_limit_is_refused() {
    let (mut w, mkt, funder, tok) = funded();
    let mut account = w.svm.get_account(&mkt).unwrap();
    account.data[384..392].copy_from_slice(&(u64::MAX - U).to_le_bytes());
    w.svm.set_account(mkt, account).unwrap();
    let pay = |w: &World, amount| w.pay_ix(DEPOSIT_CROSS_MARGIN_BUFFER, mkt, funder.pubkey(), tok, amount);
    w.refused(pay(&w, U + 1), &[&funder], "one unit over");
    w.send(pay(&w, U), &[&funder]).unwrap();
}
