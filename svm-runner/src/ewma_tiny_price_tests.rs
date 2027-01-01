//! A good feed under $0.01 counts as $0.01, however small its price is. A price above what a market can hold does not.
use super::*;
use crate::ewma_crank_tests::{init_data, EWO_SIZE};
use crate::new_market::{market_without_price, Terms};
use crate::world::*;

const PYTH: u8 = 1;
const PENNY: u64 = 10_000;

/// A fully verified Pyth price with 8 decimals, with this confidence, of now.
fn post(w: &mut World, live: Address, owner: Address, price: i64, conf: u64) {
    let now = w.svm.get_sysvar::<Clock>();
    let mut d = vec![0u8; 133];
    d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    d[40] = 1;
    d[41..73].copy_from_slice(&[0x99; 32]);
    d[73..81].copy_from_slice(&price.to_le_bytes());
    d[81..89].copy_from_slice(&conf.to_le_bytes());
    d[89..93].copy_from_slice(&(-8i32).to_le_bytes());
    d[93..101].copy_from_slice(&now.unix_timestamp.to_le_bytes());
    d[125..133].copy_from_slice(&now.slot.to_le_bytes());
    w.svm.set_account(live, Account { lamports: 10_000_000, data: d, owner, executable: false, rent_epoch: 0 }).unwrap();
}

#[test]
fn a_crash_below_a_millionth_counts_as_a_penny_and_a_price_too_big_does_not() {
    let mut w = World::new();
    let ewo = Address::new_unique();
    w.svm.add_program(ewo, &elf("ewma_oracle.so")).unwrap();
    let mut clock: Clock = w.svm.get_sysvar();
    clock.unix_timestamp = 1_760_000_000;
    w.svm.set_sysvar(&clock);
    let publisher = Address::new_unique();
    let live = create_prog_acc(&mut w.svm, &publisher, 133);
    post(&mut w, live, publisher, 1_200_000, 0); // $0.012
    let kp = create_prog_acc_kp(&mut w.svm, &ewo, EWO_SIZE);
    let cfg = kp.pubkey();
    let (pda, _) = Address::find_program_address(&[b"ewma", cfg.as_ref()], &ewo);
    let funding_cfg = pack_funding_cfg(100, 500, 80, 1000);
    let terms = Terms { trade_fee_bps: 20, max_move_bps: 80, funding_cfg, ..w.terms() };
    let m = market_without_price(&mut w.svm, &w.payer, w.core, w.dex, w.mint, pda, &terms);
    w.markets.push(m);
    let data = init_data(PYTH, [300, 60, 500, 10_000, 10_000], [0x99; 32]);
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
        data: vec![1, PYTH],
    };
    w.wait(1);
    w.send(crank.clone(), &[]).unwrap();
    assert_eq!(w.of_market(m, "markPrice"), 12_000);
    let (ann, bob) = (w.owner(5_000 * U), w.owner(5_000 * U));
    w.trade(m, &ann, &bob, 10 * U).unwrap();

    // too big for a market, whether it can be scaled or not: refused, and nothing changes
    for price in [200_000_000_000_000, i64::MAX] {
        w.wait(2);
        post(&mut w, live, publisher, price, 0);
        let before = (w.data(m), w.data(cfg));
        w.send(crank.clone(), &[]).expect_err("a price above MAX_PRICE");
        assert_eq!((w.data(m), w.data(cfg)), before, "{price}");
    }

    // $0.0000005, give or take $0.00000001 (after rounding up, far more than the oracle's maxConf of 5%): steps down
    // to $0.01
    for _ in 0..40 {
        w.wait(2);
        post(&mut w, live, publisher, 50, 1);
        w.send(crank.clone(), &[]).unwrap();
        if w.of_market(m, "markPrice") == PENNY {
            break;
        }
    }
    assert_eq!(w.of_market(m, "markPrice"), PENNY);
    // and there no crank is taken, so the market goes old
    w.wait(2);
    post(&mut w, live, publisher, 50, 1);
    let before = (w.data(m), w.data(cfg));
    w.send(crank.clone(), &[]).expect_err("a price under $0.01 at the floor");
    assert_eq!((w.data(m), w.data(cfg)), before);
}
