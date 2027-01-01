//! A Chainlink price counts its age in seconds, from the report's own time, by Solana's clock. So after a halt of the
//! chain, where the clock has moved far and the slot hardly at all, an old report is old.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::unfunded_companion_tests::oracle_accounts;
use crate::world::*;

const STARTED: i64 = 1_760_000_000;
const MAX_AGE: i64 = 60;
const CHAINLINK: u8 = 2;

/// A Chainlink feed account with one report in its ring: 8 decimals, its round, slot and Unix time.
fn report(round: u32, slot: u64, time: i64) -> Vec<u8> {
    let mut d = vec![0u8; 248];
    d[0..8].copy_from_slice(&0x7549_8180_4245_B360u64.to_le_bytes()); // "Transmissions"
    d[8] = 2; // version
    d[138] = 8; // decimals
    d[143..147].copy_from_slice(&round.to_le_bytes());
    d[148..152].copy_from_slice(&1u32.to_le_bytes()); // length of the ring
    d[152..156].copy_from_slice(&1u32.to_le_bytes()); // cursor
    d[200..208].copy_from_slice(&slot.to_le_bytes());
    d[208..212].copy_from_slice(&u32::try_from(time).unwrap().to_le_bytes());
    d[216..232].copy_from_slice(&10_000_000_000i128.to_le_bytes()); // 100.00
    d
}

fn set_time(w: &mut World, time: i64) {
    let mut clock: Clock = w.svm.get_sysvar();
    clock.unix_timestamp = time;
    w.svm.set_sysvar(&clock);
}

/// A report of now, dated `ahead` seconds past Solana's clock.
fn post(w: &mut World, live: Address, owner: Address, round: u32, ahead: i64) {
    let now = w.svm.get_sysvar::<Clock>();
    let data = report(round, now.slot, now.unix_timestamp + ahead);
    w.svm.set_account(live, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

/// The chain stands still for an hour: one slot, and the clock an hour later.
fn halt(w: &mut World) {
    w.wait(1);
    let now = w.svm.get_sysvar::<Clock>().unix_timestamp;
    set_time(w, now + 3_600);
}

#[test]
fn the_adapter_counts_a_chainlink_age_in_seconds() {
    let mut w = World::new();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
    set_time(&mut w, STARTED);
    let adapter = Keypair::new();
    let accounts = oracle_accounts(&mut w, program, b"orac", adapter.pubkey());
    let (core, market, feed) = (accounts[2].pubkey, accounts[3].pubkey, accounts[4].pubkey);
    let authority = accounts[1].pubkey;
    let publisher = Address::new_unique();
    post(&mut w, feed, publisher, 1, 0);
    create_prog_acc_at(&mut w.svm, adapter.pubkey(), &program, 456);
    // [0, quote, feed type, quote feed type, age, confidence, feed, quote feed, average, deviation]
    let mut data = vec![0u8; 100];
    data[2] = CHAINLINK;
    data[4..12].copy_from_slice(&(MAX_AGE as u64).to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    w.send(Instruction { program_id: program, accounts, data }, &[&adapter]).unwrap();

    let record = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(adapter.pubkey(), false), AccountMeta::new_readonly(feed, false)],
        data: vec![2, CHAINLINK],
    };
    let crank = Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new_readonly(adapter.pubkey(), false),
            AccountMeta::new(market, false),
            AccountMeta::new_readonly(authority, false),
            AccountMeta::new_readonly(core, false),
        ],
        data: vec![1],
    };
    let both = |w: &mut World| w.send_all(&[record.clone(), crank.clone()], &[]);
    let refused = |w: &mut World, why: &str| {
        let last = w.of_market(market, "lastOracleSlot");
        let error = w.send_all(&[record.clone(), crank.clone()], &[]).expect_err(why);
        assert!(error.contains("Custom(300)"), "{why}: {error}");
        assert_eq!(w.of_market(market, "lastOracleSlot"), last, "{why}");
    };

    w.wait(1);
    both(&mut w).unwrap();
    assert_eq!(w.of_market(market, "markPrice"), 100 * U);

    halt(&mut w);
    refused(&mut w, "the report from before the halt");

    w.wait(1);
    post(&mut w, feed, publisher, 2, 0);
    both(&mut w).unwrap();
    assert_eq!(w.of_market(market, "lastOracleSlot"), get_slot(&w.svm));

    w.wait(1);
    post(&mut w, feed, publisher, 3, 31);
    refused(&mut w, "dated 31 seconds ahead");
    w.wait(1);
    post(&mut w, feed, publisher, 4, 30);
    both(&mut w).unwrap();
}

#[test]
fn the_ewma_oracle_counts_a_chainlink_age_in_seconds() {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    set_time(&mut w, STARTED);
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 248);
    post(&mut w, live, publisher, 1, 0);
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1800);
    let terms = Terms { trade_fee_bps: 10, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    // band, feed age, feed confidence, horizon, slots of drift
    let data = init_data(CHAINLINK, [300, MAX_AGE as u64, 500, 72_000, 10_000], [0; 32]);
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
        data: vec![1, CHAINLINK],
    };
    // the market has no position, so a stale price is no price
    let refused = |w: &mut World, why: &str| {
        let before = w.data(m);
        w.svm.expire_blockhash();
        w.send(crank.clone(), &[]).expect_err(why);
        assert_eq!(w.data(m), before, "{why}: nothing changes");
    };

    w.wait(1);
    w.send(crank.clone(), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 100 * U);

    halt(&mut w);
    refused(&mut w, "the report from before the halt");

    post(&mut w, live, publisher, 2, 31);
    refused(&mut w, "dated 31 seconds ahead");
    post(&mut w, live, publisher, 3, 30);
    w.svm.expire_blockhash();
    w.send(crank.clone(), &[]).unwrap();
    assert_eq!(w.of_market(m, "lastOracleSlot"), get_slot(&w.svm));
}
