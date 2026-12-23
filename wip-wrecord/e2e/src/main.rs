use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const MARK: u64 = 2_000_000;
const QTY: u64 = 3_000_000;
const SYSVAR: &str = "Sysvar1nstructions1111111111111111111111111";

fn put(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
fn get(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn key(n: u8) -> Address { Address::new_from_array([n; 32]) }

#[derive(Clone, Copy)]
enum Matcher { PropAmm { spread: u64, max: u64 }, Limit { price: u64, remaining: u64 }, Stub { price: u64, size: u64, bump: u64 } }

/// Sets the clock to `$SLOT` if it is given, and returns the slot.
fn clock(svm: &mut LiteSVM) -> u64 {
    let mut c = svm.get_sysvar::<solana_clock::Clock>();
    if let Ok(s) = std::env::var("SLOT") {
        c.slot = s.parse().unwrap();
        svm.set_sysvar(&c);
    }
    c.slot
}

fn run(dir: &str, name: &str, m: Matcher, buys: bool, limit: u64, want: Option<u64>) -> bool {
    run_aged(dir, name, m, buys, limit, want, 0, buys as u8)
}

/// `age`: how many slots ago the market got its price. `side`: the taker's side byte in the instruction.
#[allow(clippy::too_many_arguments)]
fn run_aged(dir: &str, name: &str, m: Matcher, buys: bool, limit: u64, want: Option<u64>, age: u64, side: u8) -> bool {
    let core = key(7);
    let quoter = key(8);
    let mut svm = LiteSVM::new();
    let file = match m { Matcher::PropAmm { .. } => "propamm.so", Matcher::Limit { .. } => "limit.so", _ => "stub.so" };
    svm.add_program(core, &std::fs::read(format!("{dir}/core.so")).unwrap()).unwrap();
    svm.add_program(quoter, &std::fs::read(format!("{dir}/{file}")).unwrap()).unwrap();
    let slot = clock(&mut svm);
    let payer = Keypair::new();
    let user = Keypair::new();
    let maker_owner = key(9);
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let (dex, taker, maker, ctx, market) = (key(1), key(2), key(3), key(4), key(5));
    let mut d = vec![0u8; 80];
    d[0..4].copy_from_slice(&0x58454450u32.to_le_bytes());
    let pfl = |owner: &Address, matcher_ctx: Option<&Address>| {
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(&0x4F4C4650u32.to_le_bytes());
        p[8..40].copy_from_slice(dex.as_ref());
        p[40..72].copy_from_slice(owner.as_ref());
        if let Some(k) = matcher_ctx { p[72..104].copy_from_slice(k.as_ref()) }
        put(&mut p, 104, 1_000_000_000);
        p
    };
    let mut mk = vec![0u8; 424];
    put(&mut mk, 0, 0x50544B4D);
    put(&mut mk, 8, 100);
    mk[16..48].copy_from_slice(dex.as_ref());
    // margins 10% and 5%, mark, staleness, most contracts, most move
    for (at, v) in [(208, 1000), (216, 500), (280, MARK), (264, 1000), (288, slot.wrapping_sub(age)), (248, 10_000_000_000), (240, 1000)] {
        put(&mut mk, at, v)
    }
    let mut c = vec![0u8; if let Matcher::Limit { .. } = m { 896 } else { 272 }];
    c[0..4].copy_from_slice(b"MRET");
    match m {
        Matcher::PropAmm { spread, max } => {
            put(&mut c, 176, spread);
            put(&mut c, 192, max);
            c[201] = 1;
            put(&mut c, 208, 100);
        }
        Matcher::Limit { price, remaining } => {
            c[144..176].copy_from_slice(maker_owner.as_ref());
            c[176..208].copy_from_slice(core.as_ref());
            c[208..240].copy_from_slice(dex.as_ref());
            // one resting order of the other side
            c[256..261].copy_from_slice(&[1, 0, !buys as u8, 0, 0xFF]);
            put(&mut c, 264, 100);
            put(&mut c, 272, price);
            put(&mut c, 288, remaining);
        }
        Matcher::Stub { price, size, bump } => {
            put(&mut c, 200, price);
            put(&mut c, 208, size);
            put(&mut c, 216, bump);
        }
    }
    let sysvar: Address = SYSVAR.parse().unwrap();
    let accounts = [(dex, core, d), (taker, core, pfl(&user.pubkey(), None)), (maker, core, pfl(&maker_owner, Some(&ctx))),
        (ctx, quoter, c), (market, core, mk)];
    for (k, owner, data) in &accounts {
        svm.set_account(*k, Account { lamports: 100_000_000, data: data.clone(), owner: *owner, executable: false,
            rent_epoch: 0 }).unwrap();
    }
    let metas = vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(taker, false),
        AccountMeta::new_readonly(user.pubkey(), true), AccountMeta::new(maker, false),
        AccountMeta::new_readonly(quoter, false), AccountMeta::new(ctx, false),
        AccountMeta::new_readonly(sysvar, false), AccountMeta::new(market, false)];
    // TradeWithMatcher, one market: only-reduce, buys, quantity, limit
    let mut data = vec![23u8, 1, 0, side];
    data.extend_from_slice(&QTY.to_le_bytes());
    data.extend_from_slice(&limit.to_le_bytes());
    let ix = Instruction { program_id: core, accounts: metas, data };
    let tx = Transaction::new(&[&payer, &user], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
    let now = |svm: &LiteSVM, k: &Address| svm.get_account(k).unwrap().data;
    let (ok, note) = match svm.send_transaction(tx) {
        Ok(r) => {
            let (t, mkr, mkt, q) = (now(&svm, &taker), now(&svm, &maker), now(&svm, &market), now(&svm, &ctx));
            // record 0 of each portfolio: side byte and units; market: long and short units
            let (tu, mu, ts, ms) = (get(&t, 184), get(&mkr, 184), t[137], mkr[137]);
            let want_sides = if buys { (1, 2) } else { (2, 1) };
            let note = format!("{} CU, quote {} x {}, units {tu}/{mu}, sides {ts}/{ms}, market {}/{}, capital {}/{}",
                r.compute_units_consumed, get(&q, 16), get(&q, 24), get(&mkt, 336), get(&mkt, 344), get(&t, 104),
                get(&mkr, 104));
            (want == Some(tu) && mu == tu && (ts, ms) == want_sides && get(&mkt, 336) == tu && get(&mkt, 344) == tu, note)
        }
        Err(e) => {
            let same = accounts.iter().all(|(k, _, d)| &now(&svm, k) == d);
            (want.is_none() && same, format!("refused: {:?}; accounts unchanged: {same}\n{}", e.err,
                e.meta.logs.iter().rev().take(3).cloned().collect::<Vec<_>>().join("\n")))
        }
    };
    println!("{} {name}: {note}", if ok { "PASS" } else { "FAIL" });
    ok
}

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let dir = dir.as_str();
    use Matcher::*;
    let mut all = true;
    let big = 1_000_000_000;
    // PropAmm: a spread of 10 basis points, so it asks 2_002_000 and bids 1_998_000
    all &= run(dir, "propamm fill", PropAmm { spread: 10, max: big }, true, 2_010_000, Some(QTY));
    all &= run(dir, "propamm fill, sale", PropAmm { spread: 10, max: big }, false, 1_990_000, Some(QTY));
    all &= run(dir, "propamm worse than the limit", PropAmm { spread: 10, max: big }, true, 2_001_999, None);
    all &= run(dir, "propamm worse than the limit, sale", PropAmm { spread: 10, max: big }, false, 1_998_001, None);
    all &= run(dir, "propamm partial", PropAmm { spread: 10, max: 1_000_000 }, true, 2_010_000, Some(1_000_000));
    all &= run(dir, "limit fill", Limit { price: 2_001_000, remaining: big }, true, 2_010_000, Some(QTY));
    all &= run(dir, "limit fill, sale", Limit { price: 1_999_000, remaining: big }, false, 1_990_000, Some(QTY));
    all &= run(dir, "limit worse than the limit", Limit { price: 2_001_000, remaining: big }, true, 2_000_999, None);
    all &= run(dir, "limit worse than the limit, sale", Limit { price: 1_999_000, remaining: big }, false, 1_999_001, None);
    all &= run(dir, "limit partial", Limit { price: 2_001_000, remaining: 1_000_000 }, true, 2_010_000, Some(1_000_000));
    // the stub answers what it likes
    all &= run(dir, "stub honest (control)", Stub { price: 2_001_000, size: QTY, bump: 1 }, true, 2_001_000, Some(QTY));
    all &= run(dir, "stub price over the limit", Stub { price: 2_001_001, size: QTY, bump: 1 }, true, 2_001_000, None);
    all &= run(dir, "stub price under the limit, sale", Stub { price: 1_998_999, size: QTY, bump: 1 }, false, 1_999_000, None);
    all &= run(dir, "stub more than asked", Stub { price: 2_001_000, size: QTY + 1, bump: 1 }, true, 2_010_000, None);
    all &= run(dir, "stub size 0", Stub { price: 2_001_000, size: 0, bump: 1 }, true, 2_010_000, None);
    all &= run(dir, "stub price 0", Stub { price: 0, size: QTY, bump: 1 }, true, 2_010_000, None);
    all &= run(dir, "stub old number", Stub { price: 2_001_000, size: QTY, bump: 0 }, true, 2_010_000, None);
    all &= run(dir, "stub price outside the band", Stub { price: 2_100_002, size: QTY, bump: 1 }, true, 3_000_000, None);
    let honest = Stub { price: 2_001_000, size: QTY, bump: 1 };
    // a wrong side byte in the instruction
    all &= run_aged(dir, "side byte 2 refused", honest, true, 2_001_000, None, 0, 2);
    all &= run_aged(dir, "side byte 255 refused", honest, true, 2_001_000, None, 0, 255);
    // the age of the price, also across the 32 bit boundary (with SLOT above 2^32); staleness is 1000
    let now = clock(&mut LiteSVM::new());
    all &= run_aged(dir, "price of age 1000 is young", honest, true, 2_001_000, Some(QTY), now.min(1000), 1);
    if now > 1000 {
        all &= run_aged(dir, "price of age 1001 is old: refused", honest, true, 2_001_000, None, 1001, 1);
    }
    if now > 1 << 32 {
        all &= run_aged(dir, "price 2^32 slots old: refused", honest, true, 2_001_000, None, 1 << 32, 1);
    }
    if !all { std::process::exit(1) }
}
