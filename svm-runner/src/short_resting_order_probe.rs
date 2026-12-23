//! A resting order that the price has passed, filled against an owner who has since become short elsewhere.
use super::*;

const U: u64 = 1_000_000;
const SYSVAR_IX: Address = Address::from_str_const("Sysvar1nstructions1111111111111111111111111");

struct Who {
    kp: Keypair,
    pfl: Address,
}

struct Outcome {
    result: String,
    /// Lena's money (free and locked) before and after the fill.
    lena: (u64, u64),
    lena_need: u64,
}

/// `b_falls`: market B drops after the order was placed. `sam_short`: the stranger already is short in A, so the
/// fill closes units on both sides; otherwise Lena's long is handed over to Sam. `refresh_b`: Lena's B position
/// is refreshed in the same transaction.
fn fill(b_falls: bool, sam_short: bool, refresh_b: bool) -> Outcome {
    fill_order(b_falls, sam_short, refresh_b, (0, 2 * U, 100 * U))
}

/// `order`: the market (0 = A, 1 = B), size and limit of Lena's resting sell order.
fn fill_order(b_falls: bool, sam_short: bool, refresh_b: bool, order: (usize, u64, u64)) -> Outcome {
    let mut svm = mainnet_svm();
    let (prog, book_prog) = (Address::new_unique(), Address::new_unique());
    let load = |n: &str| std::fs::read(repo_root().join("build").join(n)).unwrap();
    svm.add_program(prog, &load("percolator.so")).unwrap();
    svm.add_program(book_prog, &load("limit_matcher.so")).unwrap();
    set_slot(&mut svm, 100);
    let (payer, admin) = (Keypair::new(), Keypair::new());
    for kp in [&payer, &admin] {
        svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
    }
    let mint = Address::new_unique();
    svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let dex = create_prog_acc(&mut svm, &prog, DEX_SIZE);
    let (vault, bump) = derive_dex_vault(&prog, &dex);
    send_ok(&mut svm, ix_init_dex(prog, dex, admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
        bump, 6, 0, SPL_TOKEN_RENT_MIN), &payer, &[&payer, &admin]);
    let mkts: Vec<Address> = (0..2).map(|_| {
        let mkt = create_prog_acc(&mut svm, &prog, MKT_SIZE);
        send_ok(&mut svm, ix_create_market_full_buf(prog, dex, mkt, mint, admin.pubkey(), admin.pubkey(), 100 * U,
            1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0, None, None, None), &payer, &[&payer, &admin]);
        mkt
    }).collect();
    let (a, b) = (mkts[0], mkts[1]);
    let mut who = |svm: &mut LiteSVM, dep: u64| {
        let kp = Keypair::new();
        svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(svm, &mint, &kp.pubkey(), dep);
        let pfl = create_prog_acc(svm, &prog, PFL_SIZE);
        send_ok(svm, ix_init_portfolio(prog, dex, pfl, kp.pubkey()), &payer, &[&payer, &kp]);
        send_ok(svm, ix_deposit_collateral(prog, dex, pfl, kp.pubkey(), tok, mint, vault, TOKEN_PROGRAM_ID, dep),
            &payer, &[&payer, &kp]);
        Who { kp, pfl }
    };
    let lena = who(&mut svm, 100 * U);
    let carol = who(&mut svm, 1_000 * U);
    let sam = who(&mut svm, 1_000 * U);
    let dora = who(&mut svm, 1_000 * U);
    for (mkt, qty) in [(a, 2 * U), (b, 6 * U)] {
        let ix = ix_trade(prog, dex, mkt, lena.pfl, lena.kp.pubkey(), carol.pfl, carol.kp.pubkey(), 0, qty);
        send_ok(&mut svm, with_trailing_markets(ix, &[a, b]), &payer, &[&payer, &lena.kp, &carol.kp]);
    }
    if sam_short {
        let ix = ix_trade(prog, dex, a, dora.pfl, dora.kp.pubkey(), sam.pfl, sam.kp.pubkey(), 0, 2 * U);
        send_ok(&mut svm, ix, &payer, &[&payer, &dora.kp, &sam.kp]);
    }
    // Lena's book: sell 2 of A at 100, no expiry.
    let book = create_prog_acc_kp(&mut svm, &book_prog, 896);
    let init = Instruction { program_id: book_prog, accounts: vec![AccountMeta::new(book.pubkey(), true),
        AccountMeta::new_readonly(lena.kp.pubkey(), true), AccountMeta::new_readonly(prog, false),
        AccountMeta::new_readonly(dex, false)], data: vec![0] };
    send_ok(&mut svm, init, &payer, &[&payer, &book, &lena.kp]);
    send_ok(&mut svm, ix_set_portfolio_matcher(prog, lena.pfl, lena.kp.pubkey(), Some(book.pubkey())), &payer,
        &[&payer, &lena.kp]);
    let (sold, other) = (mkts[order.0], mkts[1 - order.0]);
    let mid = read_u64(&svm, &sold, 8);
    // [1, slot, limit order, maker sells, no flags, no linked order, market, limit, trigger, size, expiry, param]
    let mut data = vec![1u8, 0, 0, 0, 0, 0xFF];
    for v in [mid, order.2, 0, order.1, 0, 0] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    let place = Instruction { program_id: book_prog, accounts: vec![AccountMeta::new(book.pubkey(), false),
        AccountMeta::new_readonly(lena.kp.pubkey(), true)], data };
    send_ok(&mut svm, place, &payer, &[&payer, &lena.kp]);
    // Later A rises to 104, so the order now sells 4 below the mark; B falls to 90.
    let now = get_slot(&svm);
    set_slot(&mut svm, now + 10);
    step_oracle(&mut svm, prog, a, &admin, 104 * U, &payer);
    if b_falls {
        step_oracle(&mut svm, prog, b, &admin, 90 * U, &payer);
    }
    let money = |svm: &LiteSVM| read_u64(svm, &lena.pfl, 88) + read_u64(svm, &lena.pfl, 16);
    let refreshes = |with_b: bool| {
        let mut ixs = vec![ix_refresh_leg(prog, dex, a, lena.pfl, false)];
        if with_b {
            ixs.push(ix_refresh_leg(prog, dex, b, lena.pfl, false));
        }
        ixs
    };
    // Read Lena's money and margin after a full refresh, on the same state the fill will see.
    send_ixs_ok(&mut svm, &refreshes(true), &payer, &[&payer]);
    let (before, need) = (money(&svm), read_u64(&svm, &lena.pfl, 104));
    let now = get_slot(&svm);
    set_slot(&mut svm, now + 1);
    let mut ixs = refreshes(refresh_b);
    let ix = ix_trade_with_matcher(prog, dex, sold, sam.pfl, sam.kp.pubkey(), lena.pfl, book_prog, book.pubkey(),
        Some(SYSVAR_IX), 4, true, order.1, order.2);
    ixs.push(with_trailing_markets(ix, &[other]));
    svm.expire_blockhash();
    let result = send_ixs_try(&mut svm, &ixs, &payer, &[&payer, &sam.kp]).map(|_| "ok".to_string())
        .unwrap_or_else(|e| e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next())
            .unwrap_or("?").to_string());
    Outcome { result, lena: (before, money(&svm)), lena_need: need }
}

#[test]
fn short_resting_order_must_be_refused() {
    for sam_short in [false, true] {
        let healthy = fill(false, sam_short, true);
        let short = fill(true, sam_short, true);
        let hidden = fill(true, sam_short, false);
        for (name, o) in [("healthy", &healthy), ("short", &short), ("short, B not refreshed", &hidden)] {
            println!("RESULT q [sam already short {sam_short}] {name}: {}, Lena {} -> {}, initial margin {}",
                o.result, o.lena.0, o.lena.1, o.lena_need);
        }
        // The control: a healthy owner's order fills, and the owner gives up 4 on 2 units.
        assert_eq!((healthy.result.as_str(), healthy.lena.0 - healthy.lena.1), ("ok", 8 * U));
        assert!(short.lena.0 < short.lena_need);
        for o in [&short, &hidden] {
            assert_ne!(o.result, "ok");
            assert_eq!(o.lena.0, o.lena.1);
        }
    }
}

/// A short owner's money can still leave through their own order, if the fill closes enough that what remains is
/// fully margined again. Selling all 6 of B at 88 while the mark is 90 costs 12.
#[test]
fn short_resting_order_that_closes_enough_fills() {
    let o = fill_order(true, false, true, (1, 6 * U, 88 * U));
    println!("RESULT q2 {}: Lena {} -> {}, initial margin before {}", o.result, o.lena.0, o.lena.1, o.lena_need);
    assert!(o.lena.0 < o.lena_need);
    assert_eq!((o.result.as_str(), o.lena.0 - o.lena.1), ("ok", 12 * U));
}

/// The same order one step dearer for Lena: selling all 6 B at 86 costs 24, leaving 16 of cash, under the 20.8 of
/// initial margin on A. Refused today: the payer check counts cash only.
#[test]
fn short_resting_order_that_leaves_too_little_cash() {
    let o = fill_order(true, false, true, (1, 6 * U, 86 * U));
    println!("RESULT q3 {}: Lena {} -> {}", o.result, o.lena.0, o.lena.1);
    assert!(o.result != "ok" && o.lena.0 == o.lena.1);
}
