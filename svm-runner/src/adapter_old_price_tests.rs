//! The adapter sends a price only while its publication is young. A feed that stops is heard for at most its age
//! limit, however often its last price is sent again.
use super::*;
use crate::unfunded_companion_tests::oracle_accounts;
use crate::world::*;

const PUBLISHED: i64 = 1_760_000_000;
const MAX_AGE: i64 = 60;

#[test]
fn an_old_price_sent_again_and_again_stops_counting() {
    let mut w = World::new();
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
    let adapter = Keypair::new();
    let accounts = oracle_accounts(&mut w, program, b"orac", adapter.pubkey());
    let (core, market, feed) = (accounts[2].pubkey, accounts[3].pubkey, accounts[4].pubkey);
    let authority = accounts[1].pubkey;
    create_prog_acc_at(&mut w.svm, adapter.pubkey(), &program, 456);
    // a smoothed adapter: [0, quote, feed type, quote feed type, age, confidence, feed, quote feed, average, deviation]
    let mut data = vec![0u8; 100];
    data[2] = 1; // Pyth
    data[4..12].copy_from_slice(&(MAX_AGE as u64).to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    data[20..52].copy_from_slice(&[0x28; 32]);
    data[84..92].copy_from_slice(&5_000u64.to_le_bytes());
    data[92..100].copy_from_slice(&100u64.to_le_bytes());
    w.send(Instruction { program_id: program, accounts, data }, &[&adapter]).unwrap();

    let record = Instruction {
        program_id: program,
        accounts: vec![AccountMeta::new(adapter.pubkey(), false), AccountMeta::new_readonly(feed, false)],
        data: vec![2, 1],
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
    let again = |w: &mut World, age: i64| {
        w.wait(10);
        let mut clock: Clock = w.svm.get_sysvar();
        clock.unix_timestamp = PUBLISHED + age;
        w.svm.set_sysvar(&clock);
        w.svm.expire_blockhash();
        w.send_all(&[record.clone(), crank.clone()], &[])
    };
    for age in [0, 30, MAX_AGE] {
        again(&mut w, age).unwrap();
        assert_eq!(w.of_market(market, "markPrice"), 100 * U);
        assert_eq!(w.of_market(market, "lastOracleSlot"), get_slot(&w.svm));
    }
    let last = w.of_market(market, "lastOracleSlot");
    for age in [MAX_AGE + 1, 2 * MAX_AGE, 100_000] {
        let error = again(&mut w, age).expect_err("an old price");
        assert!(error.contains("Custom(300)"), "{age}: {error}");
        assert_eq!(w.of_market(market, "lastOracleSlot"), last);
    }
}
