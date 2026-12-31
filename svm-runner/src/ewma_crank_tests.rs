//! The EwmaOracle cranks `[1, kind]` for a Custom feed and a Pyth feed.
use super::*;
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

pub(crate) const EWO_SIZE: usize = 264;
const CUSTOM: u8 = 0;
const PYTH: u8 = 1;
const SWITCHBOARD: u8 = 3;

fn feed(price: u64, slot: u64) -> Vec<u8> {
    let mut d = vec![0u8; 32];
    d[0..4].copy_from_slice(b"FEED");
    d[8..16].copy_from_slice(&price.to_le_bytes());
    d[16..24].copy_from_slice(&1000u64.to_le_bytes());
    d[24..32].copy_from_slice(&slot.to_le_bytes());
    d
}

fn pyth(price: i64, published: i64, posted: u64) -> Vec<u8> {
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    d[40] = 1; // fully verified
    d[41..73].copy_from_slice(&[0x99; 32]);
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&published.to_le_bytes());
    d[125..133].copy_from_slice(&posted.to_le_bytes());
    d
}

/// The data of `InitEwmaOracle`. `numbers`: after-hours band, feed age, feed confidence, horizon, and how many slots
/// the price may drift without a usable quote. An id of zeros pins nothing.
pub(crate) fn init_data(feed: u8, numbers: [u64; 5], id: [u8; 32]) -> Vec<u8> {
    let mut data = vec![0, feed];
    data.extend(numbers.iter().flat_map(|n| n.to_le_bytes()));
    data.extend(id);
    data
}

/// Written directly: an account owned by the feed publisher's program, which only that program
/// can change on chain.
pub(crate) fn publish(w: &mut World, at: Address, owner: Address, price: u64) {
    let slot = w.svm.get_sysvar::<Clock>().slot;
    let data = feed(price, slot);
    w.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

#[test]
fn ewma_custom_and_pyth_cranks() {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let perc = w.core;

    let custom = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, custom, publisher, 100 * U);

    // one market and one oracle on it
    let set_up = |w: &mut World, kind: u8, live: Address, pin: Option<u8>, max_move_bps: u64|
        -> (Address, Address, Address, Sent) {
        let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let funding_cfg = pack_funding_cfg(100, 500, 80, 1800);
        let terms = Terms { trade_fee_bps: 10, max_move_bps, funding_cfg, ..w.terms() };
        let m = market_without_price(&mut w.svm, &w.payer, perc, w.dex, w.mint, pda, &terms);
        w.markets.push(m);
        let data = init_data(kind, [300, 60, 500, 72_000, 10_000], [pin.unwrap_or(0); 32]);
        let accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ];
        let sent = w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]);
        (cfg, m, pda, sent)
    };
    let oracle = |w: &mut World, kind: u8, live: Address, pin: Option<u8>| -> (Address, Address, Address) {
        let (cfg, m, pda, sent) = set_up(w, kind, live, pin, 80);
        sent.unwrap();
        (cfg, m, pda)
    };
    let crank = |cfg: Address, m: Address, live: Address, pda: Address, data: Vec<u8>| Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(m, false),
            AccountMeta::new_readonly(live, false),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
        ],
        data,
    };
    let refused = |w: &mut World, ix: Instruction, mkt: Address, why: &str| {
        let before = w.data(mkt);
        w.send(ix, &[]).expect_err(why);
        assert_eq!(w.data(mkt), before, "{why}: nothing changes");
    };

    let (_, m, _, sent) = set_up(&mut w, CUSTOM, custom, None, 81);
    sent.expect_err("a step above the funding cap of 80 bps");
    w.markets.retain(|k| *k != m);

    let (cfg, m, pda) = oracle(&mut w, CUSTOM, custom, None);

    // the first price, and an open position, so that the next steps are limited
    w.wait(1);
    publish(&mut w, custom, publisher, 100 * U);
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();

    // a usable quote: one step of at most mark * 80 / 10000
    w.wait(2);
    publish(&mut w, custom, publisher, 200 * U);
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 100_800_000, "two slots later: 80 bps");

    refused(&mut w, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "second crank in one slot");

    // one slot later the step is halved
    w.wait(1);
    publish(&mut w, custom, publisher, 200 * U);
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, SWITCHBOARD]), m, "the config says Custom");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, 4]), m, "there is no kind 4");
    refused(&mut w, crank(cfg, m, custom, pda, vec![2, CUSTOM]), m, "there is no op 2");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, 1]), m, "the config says Custom, not Pyth");
    refused(&mut w, crank(cfg, m, custom, pda, vec![1]), m, "no kind");
    let other = create_prog_acc(&mut w.svm, &publisher, 32);
    publish(&mut w, other, publisher, 200 * U);
    refused(&mut w, crank(cfg, m, other, pda, vec![1, CUSTOM]), m, "another feed account");
    w.send(crank(cfg, m, custom, pda, vec![1, CUSTOM]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 101_203_200, "one slot later: 40 bps");

    // a stale quote in an empty market
    w.wait(100);
    refused(&mut w, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "stale feed, empty market");

    // Pyth: the age is in seconds of unix time, and a pinned feed id must match
    let mut clock = w.svm.get_sysvar::<Clock>();
    clock.unix_timestamp = 1_760_000_000;
    w.svm.set_sysvar(&clock);
    let live = create_prog_acc(&mut w.svm, &publisher, 133);
    let post = |w: &mut World, price: i64, age: i64| {
        let now = w.svm.get_sysvar::<Clock>();
        let data = pyth(price, now.unix_timestamp - age, now.slot);
        w.svm.set_account(live, Account { lamports: 10_000_000, data, owner: publisher,
            executable: false, rent_epoch: 0 }).unwrap();
    };
    post(&mut w, 10_000_000_000, 0);
    let (cfg, m, pda) = oracle(&mut w, PYTH, live, Some(0x99));
    let (pinned, pm, ppda) = oracle(&mut w, PYTH, live, Some(0x11));
    w.wait(2);
    post(&mut w, 10_200_000_000, 61);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "61 seconds old, limit 60");
    post(&mut w, 10_200_000_000, -31);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "dated 31 seconds ahead");
    post(&mut w, 10_200_000_000, 1_760_000_001);
    refused(&mut w, crank(cfg, m, live, pda, vec![1, PYTH]), m, "a negative publish time");
    post(&mut w, 10_200_000_000, 60);
    refused(&mut w, crank(pinned, pm, live, ppda, vec![1, PYTH]), pm, "another feed id");
    w.send(crank(cfg, m, live, pda, vec![1, PYTH]), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 102 * U, "1e-8 scaled to 1e-6");
}

/// A market on a token under $0.01 (#497): the mark steps down to $0.01, and there only a good price of $0.01 or more
/// is taken. So the market goes old and can be wound down. A feed that comes back before that revives it.
#[test]
fn a_market_under_a_penny_can_be_wound_down() {
    const PENNY: u64 = 10_000;
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 32);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    // a premium that lasts 1000 slots, so that the drift check below has one left
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1000);
    let terms = Terms { trade_fee_bps: 20, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    publish(&mut w, live, publisher, 10_200);
    // band, feed age, feed confidence, horizon, slots of drift. The test feed's confidence is 0.1 cent.
    let data = init_data(CUSTOM, [300, 60, 10_000, 10_000, 10_000], [0; 32]);
    let accounts = vec![
        AccountMeta::new(cfg, true),
        AccountMeta::new_readonly(pda, false),
        AccountMeta::new_readonly(w.core, false),
        AccountMeta::new_readonly(m, false),
        AccountMeta::new_readonly(live, false),
    ];
    w.send(Instruction { program_id: ewo, accounts, data }, &[&kp]).unwrap();
    let crank = Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new(m, false),
            AccountMeta::new_readonly(live, false),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(w.core, false),
        ],
        data: vec![1, CUSTOM],
    };
    w.wait(1);
    w.send(crank.clone(), &[]).unwrap();
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();

    // the feed says half a cent: steps down to $0.01, no lower, and then no crank is taken
    let to_the_floor = |w: &mut World, price: u64| {
        for _ in 0..10 {
            w.wait(2);
            publish(w, live, publisher, price);
            w.send(crank.clone(), &[]).unwrap();
            if w.of_market(m, "markPrice") == PENNY {
                break;
            }
        }
        assert_eq!(w.of_market(m, "markPrice"), PENNY);
        w.wait(2);
        publish(w, live, publisher, price);
        let before = (w.data(m), w.data(cfg));
        w.send(crank.clone(), &[]).expect_err("a price under $0.01 at the floor");
        assert_eq!((w.data(m), w.data(cfg)), before, "a refused crank changes nothing");
    };
    to_the_floor(&mut w, PENNY / 2);
    w.send(w.market_ix(START_WIND_DOWN, m), &[]).expect_err("the price is not old yet");

    // the feed comes back before anybody winds the market down: it goes on
    w.wait(2);
    publish(&mut w, live, publisher, 12_000);
    w.send(crank.clone(), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 10_080, "80 bps up from $0.01");

    // and under again, with a last good price above $0.01 at first
    to_the_floor(&mut w, PENNY / 2);

    // the feed gets old and somebody pays 1% over the mark: the mark does not drift up from $0.01
    for _ in 0..4 {
        w.send(w.trade_ix(m, &ann, &bob, 10 * U, 10_100), &[&ann.kp, &bob.kp]).unwrap();
        w.wait(1);
    }
    w.wait(400);
    w.send(crank.clone(), &[]).expect_err("no drift from $0.01");

    // the feed goes on under $0.01 and somebody keeps cranking: the market goes old all the same
    for _ in 0..MAX_STALENESS / 10 {
        w.wait(10);
        publish(&mut w, live, publisher, PENNY / 2);
        w.send(crank.clone(), &[]).expect_err("a fresh price under $0.01 at the floor");
    }
    w.send(w.market_ix(START_WIND_DOWN, m), &[]).unwrap();
}
