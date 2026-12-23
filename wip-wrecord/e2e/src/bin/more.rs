use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const MARK: u64 = 2_000_000;
const K: u64 = 1 << 40;
const SYSVAR: &str = "Sysvar1nstructions1111111111111111111111111";

fn put(d: &mut [u8], at: usize, v: u64) { d[at..at + 8].copy_from_slice(&v.to_le_bytes()) }
fn get(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }
fn key(n: u8) -> Address { Address::new_from_array([n; 32]) }

/// A position that is already there, in market `m`: units, side (1 long, 2 short), its counter and unpaid gain.
#[derive(Clone, Copy)]
struct Pos { units: u64, side: u8, k: u64, unpaid: u64 }
const NONE: Pos = Pos { units: 0, side: 0, k: 0, unpaid: 0 };

struct World {
    markets: usize,
    taker_cash: u64,
    /// per market: taker's and maker's position
    pos: Vec<(Pos, Pos)>,
    /// cash and owed of each market
    pool: (u64, u64),
}

struct Out { ok: bool, note: String, taker: Vec<u8>, maker: Vec<u8>, markets: Vec<Vec<u8>> }

/// One Op 23 call through PropAmm. `legs`: per market (only reduce, buys, quantity).
fn run(dir: &str, w: &World, legs: &[(u8, u8, u64)]) -> Out {
    let (core, quoter) = (key(7), key(8));
    let mut svm = LiteSVM::new();
    svm.add_program(core, &std::fs::read(format!("{dir}/core.so")).unwrap()).unwrap();
    svm.add_program(quoter, &std::fs::read(format!("{dir}/propamm.so")).unwrap()).unwrap();
    let mut clock = svm.get_sysvar::<solana_clock::Clock>();
    if let Ok(s) = std::env::var("SLOT") {
        clock.slot = s.parse().unwrap();
        svm.set_sysvar(&clock);
    }
    let slot = clock.slot;
    let (payer, user) = (Keypair::new(), Keypair::new());
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let (dex, taker, maker, ctx) = (key(1), key(2), key(3), key(4));
    let keys: Vec<Address> = (0..w.markets).map(|i| key(100 + i as u8)).collect();
    let mut d = vec![0u8; 80];
    d[0..4].copy_from_slice(&0x58454450u32.to_le_bytes());
    let pfl = |owner: &Address, mctx: Option<&Address>, cash: u64, side: usize| {
        let mut p = vec![0u8; 904];
        p[0..4].copy_from_slice(&0x4F4C4650u32.to_le_bytes());
        p[8..40].copy_from_slice(dex.as_ref());
        p[40..72].copy_from_slice(owner.as_ref());
        if let Some(k) = mctx { p[72..104].copy_from_slice(k.as_ref()) }
        put(&mut p, 104, cash);
        let (mut used, mut lock, mut mm, mut im) = (0, 0, 0, 0);
        for i in 0..w.markets {
            let x = if side == 0 { w.pos[i].0 } else { w.pos[i].1 };
            if x.units == 0 { continue }
            let r = 136 + 96 * used;
            let value = x.units * MARK / 1_000_000;
            p[r] = 1;
            p[r + 1] = x.side;
            put(&mut p, r + 8, 100 + i as u64);
            p[r + 16..r + 48].copy_from_slice(keys[i].as_ref());
            for (at, v) in [(48, x.units), (56, x.k), (64, x.unpaid), (72, value / 20), (80, value / 10), (88, value / 20)] {
                put(&mut p, r + at, v)
            }
            used += 1;
            lock += value / 20;
            mm += value / 20;
            im += value / 10;
        }
        put(&mut p, 112, lock);
        put(&mut p, 120, mm);
        put(&mut p, 128, im);
        p
    };
    let mut accounts = vec![(dex, core, d), (taker, core, pfl(&user.pubkey(), None, w.taker_cash, 0)),
        (maker, core, pfl(&key(9), Some(&ctx), 1_000_000_000, 1))];
    let mut c = vec![0u8; 272];
    c[0..4].copy_from_slice(b"MRET");
    put(&mut c, 176, 0); // no spread: the matcher asks the mark
    put(&mut c, 192, 1_000_000_000);
    // the context lists the traded markets; it has room for 8
    let traded: Vec<usize> = (0..legs.len()).filter(|i| legs[*i].2 != 0).collect();
    c[201] = traded.len().min(8) as u8;
    for (n, i) in traded.iter().take(8).enumerate() { put(&mut c, 208 + 8 * n, 100 + *i as u64) }
    accounts.push((ctx, quoter, c));
    for i in 0..w.markets {
        let (a, b) = w.pos[i];
        let mut m = vec![0u8; 424];
        put(&mut m, 0, 0x50544B4D);
        put(&mut m, 8, 100 + i as u64);
        m[16..48].copy_from_slice(dex.as_ref());
        let long = [a, b].iter().filter(|x| x.side == 1).map(|x| x.units).sum::<u64>();
        let short = [a, b].iter().filter(|x| x.side == 2).map(|x| x.units).sum::<u64>();
        for (at, v) in [(208, 1000), (216, 500), (280, MARK), (264, 1000), (288, slot), (248, 10_000_000_000),
            (240, 1000), (304, K), (312, K), (320, long), (336, long), (328, short), (344, short), (360, w.pool.0),
            (376, w.pool.1), (352, [a, b].iter().filter(|x| x.units != 0).count() as u64)] {
            put(&mut m, at, v)
        }
        accounts.push((keys[i], core, m));
    }
    for (k, owner, data) in &accounts {
        svm.set_account(*k, Account { lamports: 100_000_000, data: data.clone(), owner: *owner, executable: false,
            rent_epoch: 0 }).unwrap();
    }
    let sysvar: Address = SYSVAR.parse().unwrap();
    let mut metas = vec![AccountMeta::new_readonly(dex, false), AccountMeta::new(taker, false),
        AccountMeta::new_readonly(user.pubkey(), true), AccountMeta::new(maker, false),
        AccountMeta::new_readonly(quoter, false), AccountMeta::new(ctx, false),
        AccountMeta::new_readonly(sysvar, false)];
    for k in &keys { metas.push(AccountMeta::new(*k, false)) }
    let mut data = vec![23u8, legs.len() as u8];
    for (reduce, buys, qty) in legs {
        data.extend_from_slice(&[*reduce, *buys]);
        data.extend_from_slice(&qty.to_le_bytes());
        data.extend_from_slice(&(if *buys == 1 { MARK * 2 } else { 1 }).to_le_bytes());
    }
    let ix = Instruction { program_id: core, accounts: metas, data };
    let tx = Transaction::new(&[&payer, &user], Message::new(&[ix], Some(&payer.pubkey())), svm.latest_blockhash());
    let res = svm.send_transaction(tx);
    let now = |k: &Address| svm.get_account(k).unwrap().data;
    let (ok, note) = match res {
        Ok(r) => (true, format!("{} CU", r.compute_units_consumed)),
        Err(e) => (false, format!("{:?}; unchanged: {}", e.err, accounts.iter().all(|(k, _, d)| &now(k) == d))),
    };
    Out { ok, note, taker: now(&taker), maker: now(&maker), markets: keys.iter().map(|k| now(k)).collect() }
}

fn show(name: &str, pass: bool, o: &Out) -> bool {
    println!("{} {name}: {}", if pass { "PASS" } else { "FAIL" }, o.note);
    println!("     taker cash {} locks {} mm {} im {}; record units {} k {} unpaid {} lock {}; maker cash {}; market cash {} owed {}",
        get(&o.taker, 104), get(&o.taker, 112), get(&o.taker, 120), get(&o.taker, 128), get(&o.taker, 184),
        get(&o.taker, 192) as i128 - K as i128, get(&o.taker, 200), get(&o.taker, 224), get(&o.maker, 104),
        get(&o.markets[0], 360), get(&o.markets[0], 376));
    pass
}

fn main() {
    let dir = std::env::args().nth(1).unwrap();
    let dir = dir.as_str();
    let mut all = true;
    let long = |units, k, unpaid| Pos { units, side: 1, k, unpaid };
    let short = |units, k, unpaid| Pos { units, side: 2, k, unpaid };
    let big = 1_000_000_000;
    let one = |cash, a, b, pool| World { markets: 1, taker_cash: cash, pos: vec![(a, b)], pool };

    // funding due: the long's counter is 5000 * K_SCALE above the market's, so 1_000_000 units owe 5000
    let w = one(big, long(1_000_000, K + 50_000_000, 0), short(1_000_000, K, 0), (10_000_000, 0));
    let o = run(dir, &w, &[(0, 1, 1_000_000)]);
    let pass = o.ok && get(&o.taker, 184) == 2_000_000 && get(&o.taker, 192) == K
        && get(&o.taker, 104) + get(&o.taker, 112) == big + 100_000 - 5000 && get(&o.markets[0], 360) == 10_005_000;
    all &= show("funding due, taker pays", pass, &o);
    // the other way: 5000 earned, paid at once from the market's cash
    let w = one(big, long(1_000_000, K - 50_000_000, 0), short(1_000_000, K, 0), (10_000_000, 0));
    let o = run(dir, &w, &[(0, 1, 1_000_000)]);
    let pass = o.ok && get(&o.taker, 192) == K && get(&o.taker, 104) + get(&o.taker, 112) + get(&o.taker, 200) == big + 100_000 + 5000;
    all &= show("funding due, taker is paid", pass, &o);
    // funding due on the maker's side: Core wants the maker up to date
    let w = one(big, long(1_000_000, K, 0), short(1_000_000, K - 50_000_000, 0), (10_000_000, 0));
    let o = run(dir, &w, &[(0, 1, 1_000_000)]);
    all &= show("funding due on the maker: refused", !o.ok, &o);

    // unpaid gains needed as margin: 4_000_000 units need 800_000 initial; cash and locks give 420_000, the market
    // owes 1_000_000 and can pay half
    let w = one(320_000, long(1_000_000, K, 1_000_000), short(1_000_000, K, 0), (500_000, 1_000_000));
    let o = run(dir, &w, &[(0, 1, 3_000_000)]);
    let pass = o.ok && get(&o.taker, 184) == 4_000_000 && get(&o.taker, 200) == 1_000_000
        && get(&o.taker, 104) + get(&o.taker, 112) < get(&o.taker, 128);
    all &= show("unpaid gain counts as margin", pass, &o);
    // the same when the market can pay nothing: refused
    let w = one(320_000, long(1_000_000, K, 1_000_000), short(1_000_000, K, 0), (0, 1_000_000));
    let o = run(dir, &w, &[(0, 1, 3_000_000)]);
    all &= show("unpaid gain that cannot be paid: refused", !o.ok, &o);

    // close: both records are cleared
    let w = one(big, long(1_000_000, K, 0), short(1_000_000, K, 0), (0, 0));
    let o = run(dir, &w, &[(1, 0, 1_000_000)]);
    let pass = o.ok && o.taker[136..232].iter().all(|b| *b == 0) && o.maker[136..232].iter().all(|b| *b == 0)
        && get(&o.taker, 104) == big + 100_000 && get(&o.taker, 112) == 0 && get(&o.markets[0], 336) == 0
        && get(&o.markets[0], 344) == 0 && get(&o.markets[0], 352) == 0;
    all &= show("close clears both records", pass, &o);

    // a stored side byte that is neither 1 nor 2, and no state the program ever makes: the call must not succeed
    for bad in [0u8, 3, 255] {
        let taker = Pos { units: 1_000_000, side: bad, k: K, unpaid: 0 };
        for buys in [0u8, 1] {
            let w = one(big, taker, short(1_000_000, K, 0), (0, 0));
            let o = run(dir, &w, &[(0, buys, 1_000_000)]);
            all &= show(&format!("stored side {bad}, buys {buys}"), !o.ok, &o);
        }
    }

    // compute units with 1 and 8 markets, opening and closing
    for n in [1usize, 2, 8] {
        let w = World { markets: n, taker_cash: big, pos: vec![(NONE, NONE); n], pool: (0, 0) };
        let o = run(dir, &w, &vec![(0, 1, 1_000_000); n]);
        all &= show(&format!("open in {n} markets"), o.ok && get(&o.taker, 112) == 100_000 * n as u64, &o);
        let w = World { markets: n, taker_cash: big, pos: vec![(long(1_000_000, K, 0), short(1_000_000, K, 0)); n],
            pool: (0, 0) };
        let o = run(dir, &w, &vec![(1, 0, 1_000_000); n]);
        all &= show(&format!("close {n} markets"), o.ok && o.taker[136..904].iter().all(|b| *b == 0), &o);
    }
    // 15 passed markets: each holds 8 positions, one market is shared and only that one is traded
    let pos: Vec<(Pos, Pos)> = (0..15).map(|i| {
        (if i <= 7 { long(1_000_000, K, 0) } else { NONE }, if i >= 7 { short(1_000_000, K, 0) } else { NONE })
    }).collect();
    // the other side of the positions that only one of the two holds is in third portfolios, which are not passed
    let w = World { markets: 15, taker_cash: big, pos, pool: (0, 0) };
    for (name, reduce, buys, after) in [("add", 0u8, 1u8, 2_000_000u64), ("close", 1, 0, 0)] {
        let legs: Vec<(u8, u8, u64)> =
            (0..15).map(|i| if i == 7 { (reduce, buys, 1_000_000) } else { (0, 0, 0) }).collect();
        let o = run(dir, &w, &legs);
        let units = get(&o.markets[7], 336);
        all &= show(&format!("15 passed markets, 1 traded, {name}"), o.ok && units == after, &o);
    }
    if !all { std::process::exit(1) }
}
