//! The EwmaOracle cranks `[1, kind]` for a Custom feed, a Pyth feed and a settling oracle.
use super::*;

const EWO_SIZE: usize = 376;
const CUSTOM: u8 = 0;
const PYTH: u8 = 1;
const SWITCHBOARD: u8 = 3;
const SETTLING: u8 = 4;
const CFG_STATE: usize = 4;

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

/// Written directly: an account owned by the feed publisher's program, which only that program
/// can change on chain.
fn publish(e: &mut BoringEnv, at: Address, owner: Address, price: u64) {
    let slot = e.svm.get_sysvar::<Clock>().slot;
    let data = feed(price, slot);
    e.svm.set_account(at, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

#[test]
fn ewma_custom_and_settling_cranks() {
    let elf = |name: &str| std::fs::read(repo_root().join("build").join(name)).unwrap();
    let mut e = BoringEnv::new(&elf("percolator.so"));
    let ewo = Address::new_unique();
    e.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let publisher = Address::new_unique();
    let perc = e.prog_id;
    e.advance_slot(100);

    let custom = create_prog_acc(&mut e.svm, &publisher, 32);
    publish(&mut e, custom, publisher, 100 * POS_SCALE);

    let settle = create_prog_acc(&mut e.svm, &publisher, 32);
    publish(&mut e, settle, publisher, 100 * POS_SCALE);

    // one market and one oracle on it
    let oracle = |e: &mut BoringEnv, mode: u8, expiry: u64, kind: u8, live: Address, pin: Option<u8>|
        -> (Address, Address, Address) {
        let kp = create_prog_acc_kp(&mut e.svm, &ewo, EWO_SIZE);
        let cfg = kp.pubkey();
        let (pda, bump) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
        let m = create_prog_acc(&mut e.svm, &perc, MKT_SIZE);
        send_ok(&mut e.svm, ix_create_market_with_reward(
            perc, e.dex, m, e.mint, pda, e.payer.pubkey(),
            100 * POS_SCALE, 10, 100, pack_funding_cfg(100, 500, 50, 1800), 1000, 500, 50, 10, 80,
            10_000 * POS_SCALE, 1, e.admin.pubkey()), &e.payer, &[&e.payer]);
        let mut data = vec![0u8; 72];
        data[1] = bump;
        data[2] = mode;
        data[3] = kind;
        data[4] = CUSTOM;
        data[5..7].copy_from_slice(&300u16.to_le_bytes());
        for (at, v) in [(8, 60u64), (16, 500), (24, 72_000), (32, expiry),
                        (40, POS_SCALE), (48, 200 * POS_SCALE), (56, 60), (64, 500)] {
            data[at..at + 8].copy_from_slice(&v.to_le_bytes());
        }
        if let Some(id) = pin { data.extend_from_slice(&[id; 32]); }
        let mut accounts = vec![
            AccountMeta::new(cfg, true),
            AccountMeta::new_readonly(pda, false),
            AccountMeta::new_readonly(perc, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(live, false),
        ];
        if mode == 1 { accounts.push(AccountMeta::new_readonly(settle, false)); }
        send_ok(&mut e.svm, Instruction { program_id: ewo, accounts, data }, &e.payer, &[&e.payer, &kp]);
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
    let refused = |e: &mut BoringEnv, ix: Instruction, mkt: Address, why: &str| {
        let before = e.svm.get_account(&mkt).unwrap().data;
        e.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(&[ix], Some(&e.payer.pubkey()), &[&e.payer],
            e.svm.latest_blockhash());
        assert!(e.svm.send_transaction(tx).is_err(), "{why}");
        assert_eq!(e.svm.get_account(&mkt).unwrap().data, before, "{why}: nothing changes");
    };

    let (cfg, m, pda) = oracle(&mut e, 0, 0, CUSTOM, custom, None);

    // an open position, so that the step is limited
    e.markets.push(m);
    let long = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let short = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    e.trade_ext(m, &long, &short, 0, 10 * POS_SCALE, 100 * POS_SCALE);

    // a usable quote: one step of at most mark * 80 / 10000
    e.advance_slot(2);
    publish(&mut e, custom, publisher, 200 * POS_SCALE);
    send_ok(&mut e.svm, crank(cfg, m, custom, pda, vec![1, CUSTOM]), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m, MKT_MARK_PRICE), 100_800_000, "two slots later: 80 bps");

    refused(&mut e, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "second crank in one slot");

    // one slot later the step is halved
    e.advance_slot(1);
    publish(&mut e, custom, publisher, 200 * POS_SCALE);
    refused(&mut e, crank(cfg, m, custom, pda, vec![1, SWITCHBOARD]), m, "the config says Custom");
    refused(&mut e, crank(cfg, m, custom, pda, vec![1, SETTLING]), m, "the oracle is live");
    refused(&mut e, crank(cfg, m, custom, pda, vec![1, 1]), m, "the config says Custom, not Pyth");
    refused(&mut e, crank(cfg, m, custom, pda, vec![1]), m, "no kind");
    let other = create_prog_acc(&mut e.svm, &publisher, 32);
    publish(&mut e, other, publisher, 200 * POS_SCALE);
    refused(&mut e, crank(cfg, m, other, pda, vec![1, CUSTOM]), m, "another feed account");
    send_ok(&mut e.svm, crank(cfg, m, custom, pda, vec![1, CUSTOM]), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m, MKT_MARK_PRICE), 101_203_200, "one slot later: 40 bps");

    // a stale quote in an empty market
    e.advance_slot(100);
    refused(&mut e, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "stale feed, empty market");

    // settlement: TriggerSettle latches 102, the settling crank goes there and terminates
    let expiry = e.svm.get_sysvar::<Clock>().slot + 10;
    publish(&mut e, custom, publisher, 100 * POS_SCALE);
    let (cfg, m, pda) = oracle(&mut e, 1, expiry, CUSTOM, custom, None);
    let trigger = |data: Vec<u8>| Instruction {
        program_id: ewo,
        accounts: vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(m, false),
            AccountMeta::new_readonly(settle, false),
            AccountMeta::new_readonly(perc, false),
        ],
        data,
    };
    publish(&mut e, settle, publisher, 102 * POS_SCALE);
    refused(&mut e, trigger(vec![2, CUSTOM]), cfg, "before expiry");
    e.advance_slot(20);
    refused(&mut e, trigger(vec![2, CUSTOM]), cfg, "a quote from before expiry, within the age limit");
    publish(&mut e, settle, publisher, 201 * POS_SCALE);
    refused(&mut e, trigger(vec![2, CUSTOM]), cfg, "above the highest settle price");
    publish(&mut e, settle, publisher, 102 * POS_SCALE);
    refused(&mut e, trigger(vec![2, PYTH]), cfg, "the config says Custom");
    send_ok(&mut e.svm, trigger(vec![2, CUSTOM]), &e.payer, &[&e.payer]);
    assert_eq!(read_u8(&e.svm, &cfg, CFG_STATE), 1, "settling");
    refused(&mut e, crank(cfg, m, custom, pda, vec![1, CUSTOM]), m, "a settling oracle reads no feed");
    send_ok(&mut e.svm, crank(cfg, m, custom, pda, vec![1, SETTLING]), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m, MKT_MARK_PRICE), 102 * POS_SCALE, "empty market: straight there");
    assert_eq!(read_u8(&e.svm, &cfg, CFG_STATE), 2, "terminated");

    // Pyth: the age is in seconds of unix time, and a pinned feed id must match
    let mut clock = e.svm.get_sysvar::<Clock>();
    clock.unix_timestamp = 1_760_000_000;
    e.svm.set_sysvar(&clock);
    let live = create_prog_acc(&mut e.svm, &publisher, 133);
    let post = |e: &mut BoringEnv, price: i64, age: i64| {
        let now = e.svm.get_sysvar::<Clock>();
        let data = pyth(price, now.unix_timestamp - age, now.slot);
        e.svm.set_account(live, Account { lamports: 10_000_000, data, owner: publisher,
            executable: false, rent_epoch: 0 }).unwrap();
    };
    post(&mut e, 10_000_000_000, 0);
    let (cfg, m, pda) = oracle(&mut e, 0, 0, PYTH, live, None);
    let (pinned, pm, ppda) = oracle(&mut e, 0, 0, PYTH, live, Some(0x11));
    e.advance_slot(2);
    post(&mut e, 10_200_000_000, 61);
    refused(&mut e, crank(cfg, m, live, pda, vec![1, PYTH]), m, "61 seconds old, limit 60");
    post(&mut e, 10_200_000_000, -31);
    refused(&mut e, crank(cfg, m, live, pda, vec![1, PYTH]), m, "dated 31 seconds ahead");
    post(&mut e, 10_200_000_000, 1_760_000_001);
    refused(&mut e, crank(cfg, m, live, pda, vec![1, PYTH]), m, "a negative publish time");
    post(&mut e, 10_200_000_000, 60);
    refused(&mut e, crank(pinned, pm, live, ppda, vec![1, PYTH]), pm, "another feed id");
    send_ok(&mut e.svm, crank(cfg, m, live, pda, vec![1, PYTH]), &e.payer, &[&e.payer]);
    assert_eq!(read_u64(&e.svm, &m, MKT_MARK_PRICE), 102 * POS_SCALE, "1e-8 scaled to 1e-6");
}
