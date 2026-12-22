//! A record without lamports is deleted when its transaction ends, and what it records is forgotten.
//!
//! `AllocVoteRecord` and `AllocRecord` accept `lamports = 0`, so one transaction can allocate such a record and
//! use it. Every instruction that relies on a record outliving the transaction must refuse it
//! (`requireOutlivesTx`). Each test sends the attack as one real transaction and compares it with the same
//! transaction for a funded record.
use super::*;

/// `GErr.wouldVanish`. Incentives uses the same helper.
const WOULD_VANISH: u32 = 715;

/// Send `ixs` as one transaction.
fn send(w: &mut World, ixs: &[Instruction], signers: &[&Keypair]) -> Result<(), String> {
    w.svm.expire_blockhash();
    let mut all: Vec<&Keypair> = vec![&w.payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new(&all, Message::new(ixs, Some(&w.payer.pubkey())), w.svm.latest_blockhash());
    w.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

/// The transaction fails with `WOULD_VANISH` in instruction `index`, and no account in `keys` changes.
fn refused(w: &mut World, ixs: &[Instruction], signers: &[&Keypair], index: usize, keys: &[Address]) {
    let before: Vec<_> = keys.iter().map(|k| w.svm.get_account(k)).collect();
    let err = send(w, ixs, signers).expect_err("a record without lamports was accepted");
    assert_eq!(err, format!("InstructionError({index}, Custom({WOULD_VANISH}))"));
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

/// Votes: AllocVoteRecord with 0 lamports, then CastVote. Repeated, this counted the same coins again each time.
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

/// Receipts and pools: a score counts in a pool only if both the checkpoint and the pool stay.
#[test]
fn score_with_an_unfunded_checkpoint_or_pool_is_refused() {
    let mut w = World::new();
    let (owner, funder) = (Keypair::new(), w.funder.insecure_clone());
    let genesis = read_u64(&w.svm, &w.cfg, CFG_GENESIS_SLOT);
    let (inc, cfg, target) = (w.inc, w.cfg, w.target);

    let epoch0 = Address::new_from_array([0; 32]);
    let (pool, _) = Address::find_program_address(&[b"incp", target.as_ref(), &0u64.to_le_bytes()], &inc);
    let init_pool = Instruction::new_with_bytes(inc, &[1, 0, 0, 0, 0, 0, 0, 0, 0], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(target, false),
        AccountMeta::new(pool, false),
    ]);
    let unfunded = alloc_unfunded(&w, inc, &[5, 0], target, epoch0, pool);
    refused(&mut w, &[unfunded, init_pool.clone()], &[&funder], 1, &[pool]);
    let funded = w.alloc_ix(inc, &[5, 0], target, epoch0, pool);
    send(&mut w, &[funded, init_pool], &[&funder]).unwrap();

    // A vault receipt of 1,000 shares that has existed since genesis
    let receipt = Keypair::new().pubkey();
    let mut data = vec![0u8; 152];
    data[0..4].copy_from_slice(&0x524C5650u32.to_le_bytes());
    data[8..40].copy_from_slice(w.target_key.as_ref());
    data[40..72].copy_from_slice(owner.pubkey().as_ref());
    data[72..80].copy_from_slice(&1_000u64.to_le_bytes());
    data[104..112].copy_from_slice(&genesis.to_le_bytes());
    w.svm.set_account(receipt, Account {
        lamports: 10_000_000, data, owner: w.receipt_program, executable: false, rent_epoch: 0,
    }).unwrap();
    let (chk, _) = Address::find_program_address(&[b"incc", cfg.as_ref(), receipt.as_ref()], &inc);
    let submit = Instruction::new_with_bytes(inc, &[2, 0], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(target, false),
        AccountMeta::new(pool, false),
        AccountMeta::new(chk, false),
        AccountMeta::new_readonly(receipt, false),
        AccountMeta::new_readonly(owner.pubkey(), true),
    ]);
    set_slot(&mut w.svm, genesis + EPOCH_LEN / 2);

    let unfunded = alloc_unfunded(&w, inc, &[5, 1], cfg, receipt, chk);
    refused(&mut w, &[unfunded, submit.clone()], &[&funder, &owner], 1, &[pool, chk]);
    let funded = w.alloc_ix(inc, &[5, 1], cfg, receipt, chk);
    send(&mut w, &[funded, submit], &[&funder, &owner]).unwrap();
    assert_eq!(read_u64(&w.svm, &pool, POOL_TOTAL_SCORE), 500);
    assert_eq!(read_u64(&w.svm, &chk, CHK_SCORE), 500);
}

/// Proposals: the applied marker, and a target added by a proposal.
#[test]
fn apply_with_an_unfunded_marker_or_target_is_refused() {
    for add_target in [false, true] {
        let mut w = World::new();
        let (voter, funder) = (w.voter.insecure_clone(), w.funder.insecure_clone());
        let new_key = Keypair::new().pubkey();
        let prop = if add_target { create_add_target(&mut w, new_key) } else { w.create_proposal() };
        let (rec, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
        let alloc = w.alloc_ix(w.gov, &[6], prop, voter.pubkey(), rec);
        let vote = w.cast_vote_ix(prop, rec);
        let finalize = Instruction::new_with_bytes(w.gov, &[5], vec![
            AccountMeta::new(prop, false),
            AccountMeta::new_readonly(w.realm, false),
            AccountMeta::new_readonly(w.mint, false),
        ]);
        send(&mut w, &[alloc, vote, finalize], &[&funder, &voter]).unwrap();

        let (inc, cfg) = (w.inc, w.cfg);
        let (applied, _) = Address::find_program_address(&[b"inca", cfg.as_ref(), prop.as_ref()], &inc);
        let (new_target, _) = Address::find_program_address(&[b"inct", cfg.as_ref(), new_key.as_ref()], &inc);
        let target = if add_target { new_target } else { w.target };
        let apply = Instruction::new_with_bytes(inc, &[4], vec![
            AccountMeta::new(cfg, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(applied, false),
            AccountMeta::new(target, false),
        ]);
        let marker = w.alloc_ix(inc, &[5, 2], cfg, prop, applied);
        let keys = [cfg, applied, target];
        if add_target {
            let unfunded = alloc_unfunded(&w, inc, &[5, 3], cfg, new_key, target);
            refused(&mut w, &[marker.clone(), unfunded, apply.clone()], &[&funder], 2, &keys);
            let funded = w.alloc_ix(inc, &[5, 3], cfg, new_key, target);
            send(&mut w, &[marker, funded, apply], &[&funder]).unwrap();
        } else {
            let unfunded = alloc_unfunded(&w, inc, &[5, 2], cfg, prop, applied);
            refused(&mut w, &[unfunded, apply.clone()], &[&funder], 1, &keys);
            send(&mut w, &[marker, apply], &[&funder]).unwrap();
            assert_eq!(read_u64(&w.svm, &cfg, CFG_PENDING_MINT_BPS), 200);
        }
    }
}

/// CreateProposal that adds the target `key` (`actionKind = 0`, vault receipts).
fn create_add_target(w: &mut World, key: Address) -> Address {
    let prop = create_prog_acc_kp(&mut w.svm, &w.gov, PROPOSAL_SIZE);
    let mut data = vec![0u8; 75];
    data[0] = 3;
    data[3..11].copy_from_slice(&100u64.to_le_bytes());
    data[11..43].copy_from_slice(key.as_ref());
    data[43..75].copy_from_slice(w.receipt_program.as_ref());
    let ix = Instruction::new_with_bytes(w.gov, &data, vec![
        AccountMeta::new(w.realm, false),
        AccountMeta::new(prop.pubkey(), true),
        AccountMeta::new_readonly(w.mint, false),
    ]);
    send(w, &[ix], &[&prop]).unwrap();
    prop.pubkey()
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
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ]);
    let [allocate, assign] = blank_unfunded(realm.pubkey(), w.gov, REALM_SIZE);
    refused(&mut w, &[allocate, assign, init.clone()], &[&realm], 2, &[realm.pubkey()]);
    create_prog_acc_at(&mut w.svm, realm.pubkey(), &w.gov, REALM_SIZE);
    send(&mut w, &[init], &[&realm]).unwrap();

    let cfg = Keypair::new();
    let (auth, _) = Address::find_program_address(&[b"incm", cfg.pubkey().as_ref()], &w.inc);
    let mint = Keypair::new().pubkey();
    w.svm.set_account(mint, Account {
        lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(0, 0, &auth), owner: TOKEN_PROGRAM_ID,
        executable: false, rent_epoch: 0,
    }).unwrap();
    let mut data = vec![0u8; 113];
    for (off, value) in [(1, 1_000_000u64), (17, 1_000_000), (25, EPOCH_LEN), (33, 2), (41, 4)] {
        data[off..off + 8].copy_from_slice(&value.to_le_bytes());
    }
    data[49..81].copy_from_slice(w.gov.as_ref());
    data[81..113].copy_from_slice(realm.pubkey().as_ref());
    let init = Instruction::new_with_bytes(w.inc, &data, vec![
        AccountMeta::new(cfg.pubkey(), true),
        AccountMeta::new_readonly(mint, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ]);
    let [allocate, assign] = blank_unfunded(cfg.pubkey(), w.inc, CFG_SIZE);
    refused(&mut w, &[allocate, assign, init.clone()], &[&cfg], 2, &[cfg.pubkey()]);
    create_prog_acc_at(&mut w.svm, cfg.pubkey(), &w.inc, CFG_SIZE);
    send(&mut w, &[init], &[&cfg]).unwrap();
}
