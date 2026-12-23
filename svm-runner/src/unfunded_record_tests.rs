//! A record must hold lamports when a program first writes it.
//!
//! The runtime removes an account without lamports when the transaction ends, and what it records goes with
//! it. Every instruction that writes a new record, or remembers the address of another account, checks this.
//! Each test sends allocation and first use as one transaction and compares it with a funded record.
use super::*;

/// Send `ixs` as one transaction.
fn send(w: &mut World, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
    w.svm.expire_blockhash();
    let mut all: Vec<&Keypair> = vec![&w.payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new(&all, Message::new(ixs, Some(&w.payer.pubkey())), w.svm.latest_blockhash());
    w.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

/// The transaction fails with `Err.accountNotRentExempt` in instruction `index`, and no account in `keys` changes.
fn refused(w: &mut World, ixs: &[Instruction], signers: &[&Keypair], index: usize, keys: &[Address]) {
    let before: Vec<_> = keys.iter().map(|k| w.svm.get_account(k)).collect();
    let err = send(w, ixs, signers).expect_err("a record without lamports was accepted");
    assert_eq!(err, format!("InstructionError({index}, AccountNotRentExempt)"));
    let after: Vec<_> = keys.iter().map(|k| w.svm.get_account(k)).collect();
    assert_eq!(after, before, "a refused transaction changed an account");
}

/// The program's own allocation instruction with `lamports = 0`.
fn alloc_unfunded(w: &World, program: Address, head: &[u8], k1: Address, k2: Address, rec: Address) -> Instruction {
    let mut ix = w.alloc_ix(program, head, k1, k2, rec);
    ix.data[head.len()..head.len() + 8].fill(0);
    ix
}

/// System `Allocate` and `Assign`: a blank record of `program` at a fresh key, without lamports.
fn blank_unfunded(key: Address, program: Address, size: usize) -> [Instruction; 2] {
    let mut allocate = 8u32.to_le_bytes().to_vec();
    allocate.extend_from_slice(&(size as u64).to_le_bytes());
    let mut assign = 1u32.to_le_bytes().to_vec();
    assign.extend_from_slice(program.as_ref());
    [allocate, assign].map(|data| {
        Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &data, vec![AccountMeta::new(key, true)])
    })
}

/// Votes: AllocVoteRecord, then CastVote.
#[test]
fn vote_with_an_unfunded_record_is_refused() {
    let mut w = World::new();
    let (voter, funder) = (w.voter.insecure_clone(), w.funder.insecure_clone());
    let prop = w.create_proposal();
    let (rec, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
    let vote = w.cast_vote_ix(prop, rec);
    let escrow = w.escrow;

    let unfunded = alloc_unfunded(&w, w.gov, &[6], prop, voter.pubkey(), rec);
    for _ in 0..2 {
        refused(&mut w, &[unfunded.clone(), vote.clone()], &[&funder, &voter], 1, &[prop, escrow, rec]);
    }
    assert_eq!(read_u64(&w.svm, &prop, PROP_YES_VOTES), 0);

    let funded = w.alloc_ix(w.gov, &[6], prop, voter.pubkey(), rec);
    send(&mut w, &[funded, vote.clone()], &[&funder, &voter]).unwrap();
    assert_eq!(read_u64(&w.svm, &prop, PROP_YES_VOTES), VOTES);
    w.rejects(vote, &voter, ALREADY_VOTED, "second vote");
}

/// The creating ops choose the rent themselves. An address that someone funded with one lamport beforehand neither
/// blocks the creation nor leaves the record below rent.
#[test]
fn prefunded_record_address_still_gets_rent() {
    let mut w = World::new();
    let (inc, cfg, target) = (w.inc, w.cfg, w.target);
    let pool = crate::incentives_kit::pool_of(inc, target, 0);
    w.svm.set_account(pool, Account {
        lamports: 1, data: vec![], owner: Address::new_from_array([0; 32]), executable: false, rent_epoch: 0,
    }).unwrap();
    let open = crate::incentives_kit::ix_open_pool(inc, cfg, target, w.payer.pubkey(), 0);
    send_ok(&mut w.svm, open, &w.payer, &[&w.payer]);
    let made = w.svm.get_account(&pool).unwrap();
    assert_eq!(made.owner, inc);
    assert_eq!(made.lamports, w.svm.minimum_balance_for_rent_exemption(made.data.len()));
}

/// Realms and incentive configs: neither can be created for one transaction and created again later.
#[test]
fn unfunded_realm_or_config_is_refused() {
    let mut w = World::new();
    let realm = Keypair::new();
    let (auth, _) = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &w.gov);
    let vault = create_tok_acc(&mut w.svm, &w.mint, &auth, 0);
    let mut data = vec![0u8];
    data.extend_from_slice(&100u64.to_le_bytes());
    let init = Instruction::new_with_bytes(w.gov, &data, vec![
        AccountMeta::new(realm.pubkey(), true),
        AccountMeta::new_readonly(w.mint, false),
        AccountMeta::new_readonly(vault, false),
        AccountMeta::new_readonly(auth, false),
    ]);
    let [allocate, assign] = blank_unfunded(realm.pubkey(), w.gov, REALM_SIZE);
    refused(&mut w, &[allocate, assign, init.clone()], &[&realm], 2, &[realm.pubkey()]);
    create_prog_acc_at(&mut w.svm, realm.pubkey(), &w.gov, REALM_SIZE);
    send(&mut w, &[init], &[&realm]).unwrap();

    let cfg = Keypair::new();
    let auth = mint_auth(w.inc, cfg.pubkey());
    let mint = Keypair::new().pubkey();
    w.svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(0, 0, &auth), owner: TOKEN_PROGRAM_ID,
        executable: false, rent_epoch: 0,
    }).unwrap();
    let schedule = Schedule {
        init_mint: 1_000_000, ramp: 0, terminal: 1_000_000, epoch_len: EPOCH_LEN, delay: 2, max_targets: 4,
    };
    let init = ix_init(w.inc, cfg.pubkey(), mint, &schedule, w.gov, realm.pubkey());
    let [allocate, assign] = blank_unfunded(cfg.pubkey(), w.inc, CFG_SIZE);
    refused(&mut w, &[allocate, assign, init.clone()], &[&cfg], 2, &[cfg.pubkey()]);
    create_prog_acc_at(&mut w.svm, cfg.pubkey(), &w.inc, CFG_SIZE);
    send(&mut w, &[init], &[&cfg]).unwrap();
}
