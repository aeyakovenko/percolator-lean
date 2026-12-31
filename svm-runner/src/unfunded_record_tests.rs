//! A record must hold lamports when a program first writes it.
//!
//! The runtime removes an account without lamports when the transaction ends, and what it records goes with
//! it. Every instruction that writes a new record, or remembers the address of another account, checks this.
//! Each test sends allocation and first use as one transaction and compares it with a funded record.
use super::*;

/// `GErr.badParams`, and the last slot of a vote in a proposal.
const BAD_PARAMS: u32 = 709;
const PROP_VOTING_END: usize = 120;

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

/// The voter pays what is missing for the rent of the vote record, also when somebody sent lamports there before. The
/// record is closed after the vote and its rent goes back to the voter.
#[test]
fn a_vote_makes_its_record_and_the_voter_pays() {
    for sent_before in [0, 890_880, 10_000_000] {
        let mut w = World::new();
        let voter = w.voter.insecure_clone();
        let prop = w.create_proposal();
        let (rec, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
        if sent_before > 0 {
            w.svm.airdrop(&rec, sent_before).unwrap();
        }
        let vote = w.cast_vote_ix(prop, rec);
        let rent = w.svm.minimum_balance_for_rent_exemption(VOTE_RECORD_SIZE);
        let price = rent.saturating_sub(sent_before);
        let lamports = |w: &World, k: &Address| w.svm.get_account(k).map_or(0, |a| a.lamports);
        let before = lamports(&w, &voter.pubkey());

        send(&mut w, &[vote], &[&voter]).unwrap();
        assert_eq!(read_u64(&w.svm, &prop, PROP_YES_VOTES), VOTES);
        assert_eq!(lamports(&w, &voter.pubkey()), before - price);
        let record = w.svm.get_account(&rec).unwrap();
        assert_eq!((record.owner, record.data.len()), (w.gov, VOTE_RECORD_SIZE));
        assert_eq!(record.lamports, sent_before + price);

        let close = Instruction::new_with_bytes(w.gov, &[7], vec![
            AccountMeta::new(rec, false),
            AccountMeta::new_readonly(prop, false),
            AccountMeta::new(voter.pubkey(), true),
        ]);
        w.rejects(close.clone(), &voter, BAD_PARAMS, "close while one can still vote");
        let end = read_u64(&w.svm, &prop, PROP_VOTING_END);
        set_slot(&mut w.svm, end);
        w.accepts(close, &voter);
        assert_eq!(lamports(&w, &rec), 0);
        assert_eq!(lamports(&w, &voter.pubkey()), before + sent_before);
    }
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
    // A change must wait two voting periods of 100 slots: one slot less is refused.
    let edge = Schedule { epoch_len: 200, delay: 1, ..schedule };
    let short = Schedule { epoch_len: 199, ..edge };
    let refused_init = ix_init(w.inc, cfg.pubkey(), mint, &short, w.gov, realm.pubkey());
    let err = send(&mut w, &[refused_init], &[&cfg]).expect_err("a delay under two voting periods");
    assert_eq!(err, "InstructionError(0, InvalidArgument)");
    let at_the_edge = ix_init(w.inc, cfg.pubkey(), mint, &edge, w.gov, realm.pubkey());
    send(&mut w, &[at_the_edge], &[&cfg]).unwrap();
}
