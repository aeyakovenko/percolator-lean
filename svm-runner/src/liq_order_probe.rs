//! Which position may be taken over is decided by the free capital, and anyone can add to it.
use super::*;

const U: u64 = 1_000_000;

struct L {
    svm: LiteSVM,
    prog: Address,
    dex: Address,
    mint: Address,
    vault: Address,
    mkt: [Address; 3],
    admin: Keypair,
    payer: Keypair,
}

struct Who { kp: Keypair, tok: Address, pfl: Address }

impl L {
    fn new() -> L {
        let mut svm = mainnet_svm();
        let prog = Address::new_unique();
        svm.add_program(prog, &std::fs::read(repo_root().join("build/percolator.so")).unwrap()).unwrap();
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
        let mkt = [(); 3].map(|_| {
            let m = create_prog_acc(&mut svm, &prog, MKT_SIZE);
            // IM 10%, MM 5%, liquidation fee 1%, no trade fee, 0.75% per price step
            send_ok(&mut svm, ix_create_market_full(prog, dex, m, mint, admin.pubkey(), admin.pubkey(), 100 * U,
                1000, 500, 100, 0, 75, 1_000_000 * U, 10, 500, 1, None, 0), &payer, &[&payer, &admin]);
            m
        });
        L { svm, prog, dex, mint, vault, mkt, admin, payer }
    }
    fn portfolio(&mut self, dep: u64) -> Who {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), dep + 1000 * U);
        let pfl = create_prog_acc(&mut self.svm, &self.prog, PFL_SIZE);
        send_ok(&mut self.svm, ix_init_portfolio(self.prog, self.dex, pfl, kp.pubkey()), &self.payer,
            &[&self.payer, &kp]);
        let w = Who { kp, tok, pfl };
        self.deposit(&w, &w.pfl.clone(), dep);
        w
    }
    /// Core DepositCollateral: `from` pays into `pfl`.
    fn deposit(&mut self, from: &Who, pfl: &Address, amount: u64) {
        let ix = ix_deposit_collateral(self.prog, self.dex, *pfl, from.kp.pubkey(), from.tok, self.mint, self.vault,
            TOKEN_PROGRAM_ID, amount);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &from.kp]);
    }
    fn refresh(&mut self, i: usize, pfl: Address) {
        self.svm.expire_blockhash();
        let ix = ix_refresh_leg(self.prog, self.dex, self.mkt[i], pfl, false);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer]);
    }
    fn others(&self, i: usize) -> Vec<Address> {
        (0..3).filter(|j| *j != i).map(|j| self.mkt[j]).collect()
    }
    /// Op 12 takeover of `q` (0 = all) of the position in market `i`.
    fn take(&mut self, i: usize, victim: &Who, liq: &Who, q: u64) -> String {
        self.svm.expire_blockhash();
        let ix = ix_liquidate_ext(self.prog, self.dex, self.mkt[i], victim.pfl, liq.tok, self.mint, self.vault,
            TOKEN_PROGRAM_ID, 1, q, Some((liq.pfl, liq.kp.pubkey())));
        let ix = with_trailing_markets(ix, &self.others(i));
        send_ixs_try(&mut self.svm, &[ix], &self.payer, &[&self.payer, &liq.kp]).map(|_| "ok".to_string())
            .unwrap_or_else(|e| e.split("InstructionError(").nth(1).and_then(|r| r.split("),").next())
                .unwrap().to_string())
    }
}

/// Position A (1000 units) exactly at maintenance, B and C (10 units each) a little short, no free capital.
fn setup() -> (L, Who, Who) {
    let mut l = L::new();
    let victim = l.portfolio(10_200 * U);
    let maker = l.portfolio(100_000 * U);
    for (i, units) in [(0usize, 1000u64), (1, 10), (2, 10)] {
        let ix = ix_trade(l.prog, l.dex, l.mkt[i], victim.pfl, victim.kp.pubkey(), maker.pfl, maker.kp.pubkey(), 0,
            units * U);
        let ix = with_trailing_markets(ix, &l.others(i));
        send_ok(&mut l.svm, ix, &l.payer, &[&l.payer, &victim.kp, &maker.kp]);
    }
    let liq = l.portfolio(20_000 * U);
    // A falls far enough to use up the free capital, B and C by about 1%.
    for (i, price) in [(0usize, 94_635_000u64), (1, 98_950_000), (2, 98_950_000)] {
        let (prog, m) = (l.prog, l.mkt[i]);
        step_oracle(&mut l.svm, prog, m, &l.admin, price, &l.payer);
    }
    for i in 0..3 {
        l.refresh(i, victim.pfl);
    }
    (l, victim, liq)
}

fn show(l: &L, v: &Who, name: &str) {
    println!("RESULT q1 {name}: free {} locked {}", pfl_free_capital(&l.svm, &v.pfl), pfl_locked_mm(&l.svm, &v.pfl));
    let legs: Vec<u64> = l.mkt.iter().map(|m| leg_locked_mm_for_mkt(&l.svm, &v.pfl, read_u64(&l.svm, m, MKT_MARKET_ID))).collect();
    println!("RESULT q1 {name}: margin locked per position (A, B, C) {legs:?}");
}

#[test]
fn liq_order_q1_a_small_deposit_makes_the_large_position_takeable() {
    for (q_units, expect_fee) in [(0u64, 946_350_000u64), (160, 151_416_000)] {
        for gift in [0u64, 11] {
            let (mut l, victim, liq) = setup();
            show(&l, &victim, "after the price moves");
            if gift > 0 {
                l.deposit(&liq, &victim.pfl, gift * U);
                show(&l, &victim, "after the deposit");
            }
            let t0 = token_amount(&l.svm, &liq.tok);
            let r = l.take(0, &victim, &liq, q_units * U);
            let fee = token_amount(&l.svm, &liq.tok) - t0;
            println!("RESULT q1 take A (units {q_units}, 0 = all) after a gift of {gift}: {r}; liquidator received {fee}");
            if gift == 0 {
                assert_eq!((r.as_str(), fee), ("0, Custom(116)", 0));
            } else {
                assert_eq!((r.as_str(), fee), ("ok", expect_fee));
            }
        }
    }
    let (mut l, victim, liq) = setup();
    let t0 = token_amount(&l.svm, &liq.tok);
    let r = l.take(1, &victim, &liq, 0);
    println!("RESULT q1 control, take B (all) with no gift: {r}; liquidator received {}",
        token_amount(&l.svm, &liq.tok) - t0);
    assert_eq!((r.as_str(), token_amount(&l.svm, &liq.tok) - t0), ("ok", 9_895_000));

    // The deposit and the takeover in one transaction.
    let (mut l, victim, liq) = setup();
    let t0 = token_amount(&l.svm, &liq.tok);
    let dep = ix_deposit_collateral(l.prog, l.dex, victim.pfl, liq.kp.pubkey(), liq.tok, l.mint, l.vault,
        TOKEN_PROGRAM_ID, 11 * U);
    let take = with_trailing_markets(ix_liquidate_ext(l.prog, l.dex, l.mkt[0], victim.pfl, liq.tok, l.mint, l.vault,
        TOKEN_PROGRAM_ID, 1, 160 * U, Some((liq.pfl, liq.kp.pubkey()))), &l.others(0));
    send_ixs_try(&mut l.svm, &[dep, take], &l.payer, &[&l.payer, &liq.kp]).unwrap();
    let net = token_amount(&l.svm, &liq.tok) as i64 - t0 as i64;
    println!("RESULT q1 one transaction [deposit 11, take 160 units of A]: ok; liquidator's wallet {net}");
    assert_eq!(net, 140_416_000);
}

/// The owner of the short portfolio is also the liquidator, with a second portfolio under the same key.
#[test]
fn liq_order_q2_the_owner_takes_over_from_themself() {
    let (mut l, victim, _) = setup();
    let second = create_prog_acc(&mut l.svm, &l.prog, PFL_SIZE);
    send_ok(&mut l.svm, ix_init_portfolio(l.prog, l.dex, second, victim.kp.pubkey()), &l.payer,
        &[&l.payer, &victim.kp]);
    // the owner's wallet before putting anything into the second portfolio
    let me = Who { kp: victim.kp.insecure_clone(), tok: create_tok_acc(&mut l.svm, &l.mint, &victim.kp.pubkey(), 20_000 * U),
        pfl: second };
    let wallet0 = token_amount(&l.svm, &me.tok);
    let before = pfl_total_capital(&l.svm, &victim.pfl);
    let withdraw = |l: &mut L, pfl: Address, amount: u64| {
        l.svm.expire_blockhash();
        let ix = ix_withdraw_collateral(l.prog, l.dex, pfl, me.kp.pubkey(), me.tok, l.mint, l.vault, TOKEN_PROGRAM_ID,
            amount);
        let ix = with_trailing_markets(ix, &l.mkt);
        send_ixs_try(&mut l.svm, &[ix], &l.payer, &[&l.payer, &me.kp]).is_ok()
    };
    let accepted = withdraw(&mut l, victim.pfl, U);
    println!("RESULT q2 withdraw 1 USDC while short: accepted {accepted}");
    assert!(!accepted);
    l.deposit(&me, &second, 9_500 * U);
    l.deposit(&me, &victim.pfl, 11 * U);
    let t = token_amount(&l.svm, &me.tok);
    let r = l.take(0, &victim, &me, 0);
    let fee = token_amount(&l.svm, &me.tok) - t;
    println!("RESULT q2 take A from themself: {r}; fee to the owner's wallet {fee}");
    println!("RESULT q2 first portfolio afterwards: free {} locked {}", pfl_free_capital(&l.svm, &victim.pfl),
        pfl_locked_mm(&l.svm, &victim.pfl));
    println!("RESULT q2 second portfolio afterwards: free {} locked {}", pfl_free_capital(&l.svm, &second),
        pfl_locked_mm(&l.svm, &second));
    let total = |l: &L| pfl_total_capital(&l.svm, &victim.pfl) + pfl_total_capital(&l.svm, &second)
        + token_amount(&l.svm, &me.tok);
    println!("RESULT q2 wallet plus both portfolios minus the wallet at the start: {}; capital before: {before}",
        total(&l) as i64 - wallet0 as i64);
    assert_eq!((r.as_str(), fee, total(&l) - wallet0), ("ok", 946_350_000, before));
}

/// Whoever refreshes first decides which position keeps the free capital, and so which one is short.
#[test]
fn liq_order_q3_the_first_refresh_picks_the_short_position() {
    for (order, short) in [([0usize, 1], 1usize), ([1, 0], 0)] {
        for target in [0usize, 1] {
            let mut l = L::new();
            let victim = l.portfolio(2_000 * U);
            let maker = l.portfolio(100_000 * U);
            for i in [0usize, 1] {
                let ix = ix_trade(l.prog, l.dex, l.mkt[i], victim.pfl, victim.kp.pubkey(), maker.pfl,
                    maker.kp.pubkey(), 0, 100 * U);
                let ix = with_trailing_markets(ix, &l.others(i));
                send_ok(&mut l.svm, ix, &l.payer, &[&l.payer, &victim.kp, &maker.kp]);
            }
            let liq = l.portfolio(20_000 * U);
            // Both fall by 6%: together they lose more than the free capital (1000) covers.
            for i in [0usize, 1] {
                let (prog, m) = (l.prog, l.mkt[i]);
                step_oracle(&mut l.svm, prog, m, &l.admin, 94 * U, &l.payer);
            }
            for i in order {
                l.refresh(i, victim.pfl);
            }
            let legs: Vec<u64> = (0..2)
                .map(|i| leg_locked_mm_for_mkt(&l.svm, &victim.pfl, read_u64(&l.svm, &l.mkt[i], MKT_MARKET_ID)))
                .collect();
            let t0 = token_amount(&l.svm, &liq.tok);
            let r = l.take(target, &victim, &liq, 0);
            println!("RESULT q3 refresh order {order:?}: margin locked (A, B) {legs:?}; take all of position {target}: \
                {r}, fee {}", token_amount(&l.svm, &liq.tok) - t0);
            assert_eq!(r == "ok", target == short);
        }
    }
}
