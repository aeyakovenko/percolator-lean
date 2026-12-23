//! The rule of `unfunded_record_tests` for Core, the vault, the matchers, the oracle programs and rewards.
use super::*;

const AMOUNT: u64 = 5 * POS_SCALE;

fn load_elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

/// System `Allocate` and `Assign`: a blank account of `program` at `key`, without lamports.
fn blank_unfunded(key: Address, program: Address, size: usize) -> [Instruction; 2] {
    let mut allocate = 8u32.to_le_bytes().to_vec();
    allocate.extend_from_slice(&(size as u64).to_le_bytes());
    let mut assign = 1u32.to_le_bytes().to_vec();
    assign.extend_from_slice(program.as_ref());
    [allocate, assign].map(|data| {
        Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &data, vec![AccountMeta::new(key, true)])
    })
}

/// Allocate `key` for `program` without lamports and send `ix` in the same transaction: refused, no change.
/// Then the same instruction on a funded blank account succeeds.
fn needs_lamports(
    e: &mut BoringEnv, key: &Keypair, program: Address, size: usize, ix: Instruction, signers: &[&Keypair],
) {
    let [allocate, assign] = blank_unfunded(key.pubkey(), program, size);
    let keys: Vec<Address> = ix.accounts.iter().map(|a| a.pubkey).filter(|k| *k != e.payer.pubkey()).collect();
    let before: Vec<_> = keys.iter().map(|k| e.svm.get_account(k)).collect();
    let mut with_key = vec![&e.payer, key];
    with_key.extend_from_slice(signers);
    let err = send_all(&mut e.svm, &[allocate, assign, ix.clone()], &e.payer, &with_key)
        .expect_err("an account without lamports was accepted");
    assert_eq!(err, "InstructionError(2, AccountNotRentExempt)");
    let after: Vec<_> = keys.iter().map(|k| e.svm.get_account(k)).collect();
    assert_eq!(after, before, "a refused transaction changed an account");

    create_prog_acc_at(&mut e.svm, key.pubkey(), &program, size);
    let mut all = vec![&e.payer];
    if ix.accounts.iter().any(|a| a.pubkey == key.pubkey() && a.is_signer) {
        all.push(key);
    }
    all.extend_from_slice(signers);
    send_all(&mut e.svm, &[ix], &e.payer, &all).unwrap();
}

fn send_all(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<(), String> {
    svm.expire_blockhash();
    let tx = Transaction::new(signers, Message::new(ixs, Some(&payer.pubkey())), svm.latest_blockhash());
    svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

fn env() -> BoringEnv {
    BoringEnv::new(&load_elf("percolator.so"))
}

fn add(e: &mut BoringEnv, elf: &str) -> Address {
    let program = Keypair::new().pubkey();
    e.svm.add_program(program, &load_elf(elf)).unwrap();
    program
}

#[test]
fn core_records_need_lamports() {
    let mut e = env();
    let (core, mint, dex) = (e.prog_id, e.mint, e.dex);
    let (admin, oracle) = (e.admin.insecure_clone(), e.oracle.pubkey());

    let new_dex = Keypair::new();
    let (vault, bump) = derive_dex_vault(&core, &new_dex.pubkey());
    let init = ix_init_dex(core, new_dex.pubkey(), admin.pubkey(), mint, vault, TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID,
        bump, 6, 0, SPL_TOKEN_RENT_MIN);
    needs_lamports(&mut e, &new_dex, core, DEX_SIZE, init, &[&admin]);

    let market = Keypair::new();
    let create = ix_create_market(core, dex, market.pubkey(), mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 50, 1_000, 500, 100, 0, 50, 1_000 * POS_SCALE);
    needs_lamports(&mut e, &market, core, MKT_SIZE, create, &[&admin]);

    let portfolio = Keypair::new();
    let init = ix_init_portfolio(core, dex, portfolio.pubkey(), admin.pubkey());
    needs_lamports(&mut e, &portfolio, core, PFL_SIZE, init, &[&admin]);
}

#[test]
fn vault_records_need_lamports() {
    let mut e = env();
    let vault_program = add(&mut e, "percolator_vault.so");
    let amm = add(&mut e, "oracle_amm_matcher.so");
    let (core, dex, mint, dex_vault, payer) = (e.prog_id, e.dex, e.mint, e.dex_vault, e.payer.pubkey());
    let market = e.create_market(100 * POS_SCALE, 10, 1_000, 500, 100, 0, 400);
    let market_id = read_u64(&e.svm, &market, MKT_MARKET_ID);
    let init = |e: &mut BoringEnv, vault: Address, portfolio: Address| {
        let (authority, bump) = Address::find_program_address(&[b"pvlt", vault.as_ref()], &vault_program);
        let fee = create_tok_acc(&mut e.svm, &mint, &authority, 0);
        ix_init_pv_vault(vault_program, vault, payer, dex, portfolio, authority, fee, core, amm, bump, 0, 0,
            POS_SCALE, &[market_id])
    };

    // The vault's own record
    let vault = Keypair::new();
    let portfolio = create_prog_acc(&mut e.svm, &core, PFL_SIZE);
    let ix = init(&mut e, vault.pubkey(), portfolio);
    needs_lamports(&mut e, &vault, vault_program, PV_SIZE, ix, &[]);

    // The vault's portfolio, refused by Core's InitPortfolio inside InitVault
    let second = create_prog_acc_kp(&mut e.svm, &vault_program, PV_SIZE);
    let second_portfolio = Keypair::new();
    let ix = init(&mut e, second.pubkey(), second_portfolio.pubkey());
    needs_lamports(&mut e, &second_portfolio, core, PFL_SIZE, ix, &[&second]);

    // The depositor's receipt
    let depositor = e.create_trader(20 * POS_SCALE, 0);
    let receipt = Keypair::new();
    let deposit = with_fresh_pv_receipt(ix_deposit_pv(vault_program, vault.pubkey(), receipt.pubkey(),
        depositor.kp.pubkey(), depositor.tok, dex, portfolio, mint, dex_vault, TOKEN_PROGRAM_ID, core, AMOUNT));
    needs_lamports(&mut e, &receipt, vault_program, PV_REC_SIZE, deposit, &[&depositor.kp]);
    assert_eq!(token_amount(&e.svm, &depositor.tok), 20 * POS_SCALE - AMOUNT);
}

#[test]
fn matcher_records_need_lamports() {
    let mut e = env();
    let (core, dex, admin) = (e.prog_id, e.dex, e.admin.insecure_clone());

    let prop_amm = add(&mut e, "matcher.so");
    let ctx = Keypair::new();
    let init = ix_init_prop_amm(prop_amm, ctx.pubkey(), admin.pubkey(), 0, 10, 5, POS_SCALE, &[1]);
    needs_lamports(&mut e, &ctx, prop_amm, PROP_AMM_SIZE, init, &[&admin]);

    let limit = add(&mut e, "limit_matcher.so");
    let book = Keypair::new();
    let init = Instruction::new_with_bytes(limit, &[0], vec![
        AccountMeta::new(book.pubkey(), true),
        AccountMeta::new_readonly(admin.pubkey(), true),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(dex, false),
    ]);
    needs_lamports(&mut e, &book, limit, 896, init, &[&admin]);
}

#[test]
fn reward_records_need_lamports() {
    let mut e = env();
    let reward = add(&mut e, "reward_module.so");
    let (core, dex, mint, dex_vault) = (e.prog_id, e.dex, e.mint, e.dex_vault);
    let (admin, oracle) = (e.admin.insecure_clone(), e.oracle.pubkey());
    let cfg = Keypair::new();
    let (authority, bump) = Address::find_program_address(&[b"rewm", cfg.pubkey().as_ref()], &reward);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market_with_reward(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 100, 0, 1000, 500, 50, 20, 80, 10_000 * POS_SCALE, 1, authority);
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    e.markets.push(market);
    let quote = create_tok_acc(&mut e.svm, &mint, &authority, 0);
    let target = Keypair::new().pubkey();
    let mut data = make_spl_mint(6, 100 * POS_SCALE, &admin.pubkey());
    data[0..36].fill(0);
    e.svm.set_account(target, Account {
        lamports: SPL_TOKEN_RENT_MIN, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
    }).unwrap();
    let escrow = create_tok_acc(&mut e.svm, &target, &authority, 0);
    let init = ix_init_reward(reward, cfg.pubkey(), admin.pubkey(), core, dex, market, authority, mint, quote,
        TOKEN_PROGRAM_ID, target, escrow, TOKEN_PROGRAM_ID, None, bump, 0, 32, 1_000, POS_SCALE);
    needs_lamports(&mut e, &cfg, reward, REW_SIZE, init, &[]);

    // One trade pays a fee, so an epoch can start.
    let long = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    let short = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    e.trade_ext(market, &long, &short, 0, POS_SCALE, 100 * POS_SCALE);
    let epoch = Keypair::new();
    let start = ix_start_epoch(reward, cfg.pubkey(), epoch.pubkey(), dex, market, authority, mint, dex_vault, quote,
        TOKEN_PROGRAM_ID, core);
    needs_lamports(&mut e, &epoch, reward, EPOCH_SIZE, start, &[]);

    let bidder = Keypair::new();
    let token = create_tok_acc(&mut e.svm, &target, &bidder.pubkey(), 10 * POS_SCALE);
    let receipt = Keypair::new();
    let bid = ix_submit_bid_fresh(reward, cfg.pubkey(), epoch.pubkey(), receipt.pubkey(), bidder.pubkey(), token,
        escrow, target, TOKEN_PROGRAM_ID, POS_SCALE);
    needs_lamports(&mut e, &receipt, reward, BID_SIZE, bid, &[&bidder]);
}

const FEED_ID: [u8; 32] = [0x28; 32];

/// A Pyth price of 100 at the current slot.
fn pyth_feed(e: &mut BoringEnv) -> Address {
    let feed = Keypair::new().pubkey();
    let mut clock: Clock = e.svm.get_sysvar();
    clock.unix_timestamp = 1_760_000_000;
    e.svm.set_sysvar(&clock);
    let mut data = vec![0u8; 133];
    data[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    data[40] = 1;
    data[41..73].copy_from_slice(&FEED_ID);
    data[73..81].copy_from_slice(&(100 * POS_SCALE as i64).to_le_bytes());
    data[81..89].copy_from_slice(&50_000u64.to_le_bytes());
    data[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    data[93..101].copy_from_slice(&clock.unix_timestamp.to_le_bytes());
    data[125..133].copy_from_slice(&e.slot.to_le_bytes());
    e.svm.set_account(feed, Account {
        lamports: 10_000_000, data, owner: Address::from_str_const("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ"),
        executable: false, rent_epoch: 0,
    }).unwrap();
    feed
}

/// Adapter and `OracleAmmMatcher` context. The vault then accepts the funded context.
#[test]
fn oracle_adapter_and_amm_context_need_lamports() {
    let mut e = env();
    let adapter_program = add(&mut e, "oracle_adapter.so");
    let vault_program = add(&mut e, "percolator_vault.so");
    let amm = add(&mut e, "oracle_amm_matcher.so");
    let (core, dex, mint, payer) = (e.prog_id, e.dex, e.mint, e.payer.pubkey());
    let admin = e.admin.insecure_clone();
    let feed = pyth_feed(&mut e);

    let adapter = Keypair::new();
    let (oracle, bump) = Address::find_program_address(&[b"orac", adapter.pubkey().as_ref()], &adapter_program);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 500, 1000, 600, 50, 0, 100, 1_000_000 * POS_SCALE);
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    let market_id = read_u64(&e.svm, &market, MKT_MARKET_ID);
    let mut data = vec![0u8; 60];
    data[1] = bump;
    data[5..7].copy_from_slice(&300u16.to_le_bytes()); // after-hours band
    data[2] = 1;
    data[4..12].copy_from_slice(&60u64.to_le_bytes());
    data[12..20].copy_from_slice(&100u64.to_le_bytes());
    data[28..60].copy_from_slice(&FEED_ID);
    let init = Instruction::new_with_bytes(adapter_program, &data, vec![
        AccountMeta::new(adapter.pubkey(), true),
        AccountMeta::new_readonly(admin.pubkey(), false),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(market, false),
        AccountMeta::new_readonly(feed, false),
    ]);
    needs_lamports(&mut e, &adapter, adapter_program, ADP_SIZE, init, &[]);

    let vault = create_prog_acc_kp(&mut e.svm, &vault_program, PV_SIZE);
    let (authority, bump) = Address::find_program_address(&[b"pvlt", vault.pubkey().as_ref()], &vault_program);
    let portfolio = create_prog_acc(&mut e.svm, &core, PFL_SIZE);
    let fee = create_tok_acc(&mut e.svm, &mint, &authority, 0);
    let init = ix_init_pv_vault(vault_program, vault.pubkey(), payer, dex, portfolio, authority, fee, core, amm, bump,
        0, 0, POS_SCALE, &[market_id]);
    send_ok(&mut e.svm, init, &e.payer, &[&e.payer, &vault]);

    let ctx = Keypair::new();
    let init = ix_init_oracle_amm(amm, ctx.pubkey(), portfolio, core, feed, market, adapter.pubkey(), 0, 1, market_id,
        10, 5, 15, 5, 10_000, 20 * POS_SCALE, 20 * POS_SCALE, 20_000, 60, 100, Some(FEED_ID));
    needs_lamports(&mut e, &ctx, amm, ORACLE_AMM_SIZE, init, &[]);

    let bind = ix_set_pv_matcher(vault_program, vault.pubkey(), payer, portfolio, authority, core,
        Some(ctx.pubkey()), None);
    send_all(&mut e.svm, &[bind], &e.payer, &[&e.payer, &vault]).unwrap();
}

#[test]
fn ewma_config_needs_lamports() {
    let mut e = env();
    let ewma = add(&mut e, "ewma_oracle.so");
    let (core, dex, mint) = (e.prog_id, e.dex, e.mint);
    let admin = e.admin.insecure_clone();
    let feed = pyth_feed(&mut e);
    let cfg = Keypair::new();
    let (oracle, bump) = Address::find_program_address(&[b"ewma", cfg.pubkey().as_ref()], &ewma);
    let market = create_prog_acc(&mut e.svm, &core, MKT_SIZE);
    let create = ix_create_market_with_reward(core, dex, market, mint, oracle, admin.pubkey(),
        100 * POS_SCALE, 10, 50, pack_funding_cfg(0, 500, 50, 1000), 5000, 4500, 50, 25, 500,
        10_000 * POS_SCALE, 1, admin.pubkey());
    send_ok(&mut e.svm, create, &e.payer, &[&e.payer, &admin]);
    let mut data = vec![0u8; 104];
    data[1] = bump;
    data[5..7].copy_from_slice(&300u16.to_le_bytes()); // after-hours band
    data[3] = 1;
    data[4] = 1;
    for (off, value) in [
        (8, 60u64), (16, 500), (24, 500_000), (40, 50 * POS_SCALE), (48, 200 * POS_SCALE), (56, 60), (64, 500),
    ] {
        data[off..off + 8].copy_from_slice(&value.to_le_bytes());
    }
    data[72..104].copy_from_slice(&FEED_ID);
    let init = Instruction::new_with_bytes(ewma, &data, vec![
        AccountMeta::new(cfg.pubkey(), true),
        AccountMeta::new_readonly(oracle, false),
        AccountMeta::new_readonly(core, false),
        AccountMeta::new_readonly(market, false),
        AccountMeta::new_readonly(feed, false),
    ]);
    needs_lamports(&mut e, &cfg, ewma, 376, init, &[]);
}
