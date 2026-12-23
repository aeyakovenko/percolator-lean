//! Does an unpaid gain in a market that somebody made for themself hold off a takeover elsewhere?
use super::*;

const U: u64 = 1_000_000;

struct Who {
    kp: Keypair,
    pfl: Address,
}

struct Out {
    result: String,
    /// The owner's free money, and the locks and unpaid gains of the positions in the honest market and in X.
    free: u64,
    locks: (u64, u64),
    gains: (u64, u64),
}

/// `x_position`: the owner also holds a long in market X, which a second key of theirs made and prices, against a
/// third portfolio of theirs that nobody refreshes. X rises to `x_price`. The honest market B then falls to `b_price`,
/// and a stranger tries to take the owner's B position.
fn run(x_position: bool, x_price: u64, b_price: u64) -> Out {
    let shield = x_position;
    let mut svm = mainnet_svm();
    let prog = Address::new_unique();
    svm.add_program(prog, &std::fs::read(repo_root().join("build/percolator.so")).unwrap()).unwrap();
    set_slot(&mut svm, 100);
    let (payer, admin, mallory) = (Keypair::new(), Keypair::new(), Keypair::new());
    for kp in [&payer, &admin, &mallory] {
        svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
    }
    let mint = Address::new_unique();
    svm.set_account(mint, Account { lamports: 10_000_000, data: make_spl_mint(6, 100_000_000_000_000, &admin.pubkey()),
        owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 }).unwrap();
    let dex = create_prog_acc(&mut svm, &prog, DEX_SIZE);
    let (vault, bump) = derive_dex_vault(&prog, &dex);
    send_ok(&mut svm, ix_init_dex(prog, dex, admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
        bump, 6, 0, SPL_TOKEN_RENT_MIN), &payer, &[&payer, &admin]);
    // B is made by the DEX admin, X by Mallory, who is nobody to this DEX.
    let mut market = |svm: &mut LiteSVM, maker: &Keypair| {
        let mkt = create_prog_acc(svm, &prog, MKT_SIZE);
        send_ok(svm, ix_create_market_full_buf(prog, dex, mkt, mint, maker.pubkey(), maker.pubkey(), 100 * U,
            1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0, None, None, None), &payer, &[&payer, maker]);
        mkt
    };
    let b = market(&mut svm, &admin);
    let x = market(&mut svm, &mallory);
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
    let p = who(&mut svm, 200 * U);
    let q = who(&mut svm, 100 * U);
    let carol = who(&mut svm, 1_000 * U);
    let taker = who(&mut svm, 1_000 * U);
    let fee_tok = create_tok_acc(&mut svm, &mint, &taker.kp.pubkey(), 0);
    let mut open = |svm: &mut LiteSVM, mkt: Address, other: &Who| {
        let ix = ix_trade(prog, dex, mkt, p.pfl, p.kp.pubkey(), other.pfl, other.kp.pubkey(), 0, 10 * U);
        let ix = if mkt == x { with_trailing_markets(ix, &[b]) } else { ix };
        send_ok(svm, ix, &payer, &[&payer, &p.kp, &other.kp]);
    };
    open(&mut svm, b, &carol);
    if shield {
        open(&mut svm, x, &q);
        if x_price > 100 * U {
            step_oracle(&mut svm, prog, x, &mallory, x_price, &payer);
        }
    }
    step_oracle(&mut svm, prog, b, &admin, b_price, &payer);
    // The stranger refreshes the owner, but of course not Mallory's losing portfolio.
    if shield {
        send_ok(&mut svm, ix_refresh_leg(prog, dex, x, p.pfl, false), &payer, &[&payer]);
    }
    send_ok(&mut svm, ix_refresh_leg(prog, dex, b, p.pfl, false), &payer, &[&payer]);
    let ix = ix_liquidate_ext(prog, dex, b, p.pfl, fee_tok, mint, vault, TOKEN_PROGRAM_ID, 1, 0,
        Some((taker.pfl, taker.kp.pubkey())));
    let ix = if shield { with_trailing_markets(ix, &[x]) } else { ix };
    let free = read_u64(&svm, &p.pfl, 88);
    let leg = |svm: &LiteSVM, mkt: &Address| {
        (0..8).map(|i| 144 + 104 * i)
            .find(|o| svm.get_account(&p.pfl).unwrap().data[*o] != 0
                && svm.get_account(&p.pfl).unwrap().data[*o + 16..*o + 48] == mkt.to_bytes())
            .map(|o| (read_u64(svm, &p.pfl, o + 96), read_u64(svm, &p.pfl, o + 64)))
            .unwrap_or((0, 0))
    };
    let (lb, gb) = leg(&svm, &b);
    let (lx, gx) = leg(&svm, &x);
    let tx = Transaction::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &[&payer, &taker.kp], svm.latest_blockhash());
    let result = match svm.send_transaction(tx) {
        Ok(_) => "taken".to_string(),
        Err(e) => format!("{:?}", e.err),
    };
    Out { result, free, locks: (lb, lx), gains: (gb, gx) }
}

#[test]
fn a_gain_nobody_has_paid_holds_off_a_takeover() {
    for (x_position, x_price, b_price) in [(true, 100, 88), (true, 110, 88), (true, 110, 86)] {
        let o = run(x_position, x_price * U, b_price * U);
        println!("RESULT X at {x_price}, B at {b_price}: {} free {} lock B {} lock X {} unpaid B {} X {}",
            o.result, o.free, o.locks.0, o.locks.1, o.gains.0, o.gains.1);
        // Same locks in the first two rows: only the unpaid gain in X differs.
        // Refused only while the gain covers the short lock and the position is not yet deep: PositionHealthy.
        let expected = if x_price == 110 && b_price == 88 { "InstructionError(0, Custom(116))" } else { "taken" };
        assert_eq!(o.result, expected);
        assert_eq!(o.gains.1, if x_price == 110 { 100 * U } else { 0 });
    }
}
