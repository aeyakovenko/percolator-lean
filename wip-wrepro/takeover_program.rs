// cp to svm-runner/tests/ ; TAKEOVER_SO is the certified program
use {
    litesvm::LiteSVM, solana_account::Account, solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction}, solana_keypair::Keypair,
    solana_message::Message, solana_signer::Signer, solana_transaction::Transaction,
};
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn put_word(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
const SLOT: u64 = 459_648_000;
const OLD: u64 = SLOT - 2000;
const MARK: u64 = 2_000_000;
const UNITS: u64 = 5_000_000;
const BIG: u64 = 1_000_000_000;
const MM: u64 = UNITS * MARK / 1_000_000 * 500 / 10_000;
const IM: u64 = 2 * MM;

#[derive(Clone)]
struct Mkt { last: u64, status: u8, owed: u64, cash: u64 }
#[derive(Clone)]
struct Pos { m: usize, lock: u64, gain: u64, entry: u64 }
#[derive(Clone)]
struct Case {
    markets: Vec<Mkt>,
    loser: Vec<Pos>,
    taker: Vec<Pos>,
    loser_capital: u64,
    taker_capital: u64,
    /// (market, contracts asked)
    asks: Vec<(usize, u64)>,
    drop_market: Option<usize>,
    same_portfolio: bool,
    extra_data: usize,
}

fn pos(m: usize) -> Pos { Pos { m, lock: MM, gain: 0, entry: 5000 } }

/// The loser is long in `k` markets with no free money; the lock of market 0 is half full. The taker is long in the
/// other markets and holds nothing in market 0.
fn base(k: usize) -> Case {
    let mut loser: Vec<Pos> = (0..k).map(pos).collect();
    loser[0].lock = MM / 2;
    Case { markets: vec![Mkt { last: SLOT, status: 0, owed: 500_000_000, cash: 500_000_000 }; k], loser,
        taker: (1..k).map(pos).collect(), loser_capital: 0, taker_capital: BIG, asks: vec![(0, u64::MAX)],
        drop_market: None, same_portfolio: false, extra_data: 0 }
}

struct Done { full: bool, qty: u64, cu: u64, fee: u64 }

fn run(c: &Case) -> Result<Done, String> {
    let elf = std::fs::read(std::env::var("TAKEOVER_SO").unwrap()).unwrap();
    let mut svm = LiteSVM::new();
    let program = Address::new_from_array([7; 32]);
    svm.add_program(program, &elf).unwrap();
    let (payer, taker_owner, loser_owner) = (Keypair::new(), Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let put = |svm: &mut LiteSVM, key: Address, data: Vec<u8>| {
        svm.set_account(key, Account { lamports: 100_000_000, data, owner: program, executable: false,
            rent_epoch: 0 }).unwrap();
    };
    let (dex_key, t_key, l_key) = (Address::new_from_array([1; 32]), Address::new_from_array([2; 32]),
        Address::new_from_array([3; 32]));
    let markets: Vec<Address> = (0..c.markets.len()).map(|i| Address::new_from_array([100 + i as u8; 32])).collect();
    let mut dex = vec![0u8; 80];
    dex[0..4].copy_from_slice(b"PDEX");
    put(&mut svm, dex_key, dex);
    for (i, key) in markets.iter().enumerate() {
        let x = &c.markets[i];
        let mut m = vec![0u8; 424];
        m[0..4].copy_from_slice(b"MKTP");
        m[4] = x.status;
        put_word(&mut m, 8, 1 + i as u64);
        m[16..48].copy_from_slice(dex_key.as_ref());
        for (at, v) in [(208, 1000), (216, 500), (224, 50), (232, 10), (240, 100), (248, 10_000_000_000u64),
            (256, 100), (264, 1000), (280, MARK), (288, x.last), (296, 0), (304, 5000), (312, 7000), (320, BIG),
            (328, BIG), (336, BIG), (344, BIG), (352, 2), (360, x.cash), (368, 100_000_000), (376, x.owed)] {
            put_word(&mut m, at, v)
        }
        put(&mut svm, *key, m);
    }
    for (key, owner, held, capital) in [(t_key, &taker_owner, &c.taker, c.taker_capital),
        (l_key, &loser_owner, &c.loser, c.loser_capital)] {
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(b"PFLO");
        p[8..40].copy_from_slice(dex_key.as_ref());
        p[40..72].copy_from_slice(owner.pubkey().as_ref());
        put_word(&mut p, 104, capital);
        put_word(&mut p, 112, held.iter().map(|x| x.lock).sum());
        put_word(&mut p, 120, held.len() as u64 * MM);
        put_word(&mut p, 128, held.len() as u64 * IM);
        for (j, x) in held.iter().enumerate() {
            let r = 136 + j * 96;
            p[r] = 1;
            p[r + 1] = 1;
            put_word(&mut p, r + 8, 1 + x.m as u64);
            p[r + 16..r + 48].copy_from_slice(markets[x.m].as_ref());
            for (at, v) in [(48, UNITS), (56, x.entry), (64, x.gain), (72, MM), (80, IM), (88, x.lock)] {
                put_word(&mut p, r + at, v)
            }
        }
        put(&mut svm, key, p);
    }
    let loser_key = if c.same_portfolio { t_key } else { l_key };
    let mut metas = vec![AccountMeta::new_readonly(dex_key, false), AccountMeta::new(loser_key, false),
        AccountMeta::new(t_key, false), AccountMeta::new_readonly(taker_owner.pubkey(), true)];
    let mut data = vec![15u8];
    for (i, key) in markets.iter().enumerate() {
        if c.drop_market == Some(i) { continue }
        metas.push(AccountMeta::new(*key, false));
        let asked = c.asks.iter().find(|a| a.0 == i).map_or(0, |a| a.1);
        data.extend(asked.to_le_bytes());
    }
    data.extend(vec![0u8; c.extra_data]);
    let ix = Instruction { program_id: program, accounts: metas, data };
    let message = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer, &taker_owner], message, svm.latest_blockhash());
    let meta = svm.send_transaction(tx).map_err(|e| format!("{:?}", e.err))?;
    let l = svm.get_account(&l_key).unwrap().data;
    let t = svm.get_account(&t_key).unwrap().data;
    let m = svm.get_account(&markets[0]).unwrap().data;
    let slot = 136 + c.taker.len() * 96;
    let qty = word(&t, slot + 48);
    assert_eq!((t[slot], t[slot + 1]), (1, 1));
    assert_eq!(word(&l, 136 + 48) + qty, UNITS, "the contracts went from the loser to the taker");
    assert_eq!(word(&m, 320), BIG, "a takeover does not change the open interest");
    let money = |p: &[u8]| word(p, 104) + word(p, 112);
    let before = |held: &[Pos], capital: u64| capital + held.iter().map(|x| x.lock).sum::<u64>();
    assert_eq!(money(&t) + money(&l), before(&c.taker, c.taker_capital) + before(&c.loser, c.loser_capital));
    let full = word(&l, 136 + 88) >= word(&l, 136 + 72);
    Ok(Done { full, qty, cu: meta.compute_units_consumed, fee: money(&t) - before(&c.taker, c.taker_capital) })
}

fn refused(c: &Case, with: &str) {
    match run(c) {
        Ok(d) => panic!("accepted, taken {}; expected {with}", d.qty),
        Err(e) => assert!(e.contains(with), "{e}, expected {with}"),
    }
}

#[test]
fn taken_is_the_smaller_of_asked_and_needed() {
    let needed = run(&base(1)).unwrap();
    assert!(needed.qty < UNITS && needed.fee > 0 && needed.full);
    let mut c = base(1);
    c.asks = vec![(0, needed.qty + 1000)];
    assert_eq!(run(&c).unwrap().qty, needed.qty);
    c.asks = vec![(0, needed.qty / 2)];
    let half = run(&c).unwrap();
    assert!(half.qty == needed.qty / 2 && !half.full);
}

#[test]
fn refusals_of_the_accounts_and_data() {
    let mut c = base(2);
    c.same_portfolio = true;
    refused(&c, "InvalidArgument");
    let mut c = base(3);
    c.drop_market = Some(2);
    refused(&c, "InvalidArgument");
    let mut c = base(2);
    c.asks = vec![];
    refused(&c, "InvalidArgument");
    // two positions that both could be taken: still one at a time
    c.loser[1].lock = MM / 2;
    c.taker = vec![];
    c.asks = vec![(0, u64::MAX), (1, u64::MAX)];
    refused(&c, "InvalidArgument");
    let mut c = base(2);
    c.extra_data = 8;
    refused(&c, "InvalidInstructionData");
}

#[test]
fn prices_and_status() {
    let mut c = base(1);
    c.markets[0].last = OLD;
    refused(&c, "Custom(106)");
    // a market where the taker has a position needs a young price too
    let mut c = base(2);
    c.markets[1].last = OLD;
    refused(&c, "Custom(106)");
    let mut c = base(1);
    c.markets[0].status = 1;
    refused(&c, "InvalidAccountData");
}

#[test]
fn both_portfolios_up_to_date() {
    let mut c = base(2);
    c.loser[1].entry = 4999;
    refused(&c, "InvalidAccountData");
    let mut c = base(2);
    c.taker[0].entry = 4999;
    refused(&c, "InvalidAccountData");
    let mut c = base(1);
    c.loser_capital = 1;
    refused(&c, "InvalidAccountData");
}

#[test]
fn healthy_and_poor() {
    let mut c = base(1);
    c.loser[0].lock = MM;
    refused(&c, "Custom(116)");
    let mut c = base(2);
    c.taker_capital = 0;
    refused(&c, "Custom(107)");
}

/// The lock of market 0 is 7/10 full, so only the sum of the margins can make it takeable.
fn held_by_a_gain() -> Case {
    let mut c = base(2);
    c.loser[0].lock = MM * 7 / 10;
    c.loser[1].gain = MM;
    c.taker = vec![];
    // the losers of market 1 have not paid yet
    c.markets[1].owed = 600_000_000;
    c
}

#[test]
fn an_unpaid_gain_holds_only_with_a_young_price() {
    let c = held_by_a_gain();
    refused(&c, "Custom(116)");
    let mut c = held_by_a_gain();
    c.markets[1].last = OLD;
    run(&c).unwrap();
    let mut c = held_by_a_gain();
    c.loser[1].gain = 0;
    run(&c).unwrap();
}

#[test]
fn a_gain_that_the_market_can_pay_is_refreshed_first() {
    let mut c = held_by_a_gain();
    c.markets[1].owed = 500_000_000;
    refused(&c, "InvalidAccountData");
    // what the refresh does: the gain becomes money, which fills the lock first
    c.loser_capital = MM - (MM * 3 / 10);
    c.loser[0].lock = MM;
    c.loser[1].gain = 0;
    refused(&c, "Custom(116)");
}

#[test]
fn the_taker_counts_unpaid_gains_as_margin() {
    let mut c = base(2);
    c.taker_capital = IM;
    c.markets[1].owed = 600_000_000;
    refused(&c, "Custom(107)");
    c.taker[0].gain = MM / 2;
    run(&c).unwrap();
}

#[test]
fn cu() {
    for k in [1usize, 2, 8] {
        let d = run(&base(k)).unwrap_or_else(|e| panic!("k={k}: {e}"));
        println!("k={k}: taken {}, fee {}, {} CU", d.qty, d.fee, d.cu);
    }
    // 8 positions of the loser and 7 other ones of the taker
    let mut c = base(8);
    c.markets = vec![c.markets[0].clone(); 15];
    c.taker = (8..15).map(pos).collect();
    let d = run(&c).unwrap_or_else(|e| panic!("15 markets: {e}"));
    println!("15 markets: {} CU", d.cu);
}
