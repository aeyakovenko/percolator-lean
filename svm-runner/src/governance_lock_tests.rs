//! The life of a stake in the deployed Governance program: lock, vote, wait, unlock.
use super::*;

const REALM_VAULT: usize = 56;
const PROP_VOTING_END: usize = 120;
const ESCROW_AMOUNT: usize = 72;
const TOKEN_AMOUNT: usize = 64;

const PDA_MISMATCH: u32 = 708;
const BAD_PARAMS: u32 = 709;
const VAULT_MISMATCH: u32 = 710;
const NOT_OWNER: u32 = 711;
const REALM_MISMATCH: u32 = 702;
const STILL_LOCKED: u32 = 712;
const INSUFFICIENT: u32 = 713;

/// UnlockVoteCoins of `amount`, signed by `owner`, paid to `coins`.
fn unlock_ix(w: &World, owner: Address, coins: Address, vault: Address, amount: u64) -> Instruction {
    let (authority, _) = Address::find_program_address(&[b"govv", w.realm.as_ref()], &w.gov);
    let mut data = vec![2u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction::new_with_bytes(w.gov, &data, vec![
        AccountMeta::new_readonly(w.realm, false),
        AccountMeta::new(w.escrow, false),
        AccountMeta::new_readonly(owner, true),
        AccountMeta::new(coins, false),
        AccountMeta::new_readonly(w.mint, false),
        AccountMeta::new(vault, false),
        AccountMeta::new_readonly(authority, false),
        AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
    ])
}

/// A stake that voted stays for one voting period from its vote, also after the voting has ended. Then its owner
/// alone takes it out, in parts if they want.
#[test]
fn voted_stake_is_locked_for_a_voting_period() {
    let mut w = World::new();
    let voter = w.voter.insecure_clone();
    let vault = Address::new_from_array(
        w.svm.get_account(&w.realm).unwrap().data[REALM_VAULT..REALM_VAULT + 32].try_into().unwrap());
    let coins = create_tok_acc(&mut w.svm, &w.mint, &voter.pubkey(), 0);
    assert_eq!(read_u64(&w.svm, &vault, TOKEN_AMOUNT), VOTES);
    assert_eq!(read_u64(&w.svm, &w.escrow, ESCROW_AMOUNT), VOTES);
    assert_eq!(read_u64(&w.svm, &w.escrow, ESCROW_UNLOCK_SLOT), 0);

    let prop = w.create_proposal();
    let (record, _) = Address::find_program_address(&[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
    let voting_end = read_u64(&w.svm, &prop, PROP_VOTING_END);
    set_slot(&mut w.svm, voting_end - 1);
    // The lock is read from the proposal's realm: another realm of the same program is refused.
    let mut other = w.cast_vote_ix(prop, record);
    other.accounts[5].pubkey = crate::incentives_kit::set_realm(&mut w.svm, w.gov, 1);
    w.rejects(other, &voter, REALM_MISMATCH, "a vote with another realm");
    w.accepts(w.cast_vote_ix(prop, record), &voter);
    // The realm's voting period is 100 slots.
    let end = voting_end - 1 + 100;
    assert_eq!(read_u64(&w.svm, &w.escrow, ESCROW_UNLOCK_SLOT), end);

    w.rejects(unlock_ix(&w, voter.pubkey(), coins, vault, VOTES), &voter, STILL_LOCKED, "unlock right after the vote");
    set_slot(&mut w.svm, end - 1);
    w.rejects(unlock_ix(&w, voter.pubkey(), coins, vault, VOTES), &voter, STILL_LOCKED, "unlock one slot too early");

    set_slot(&mut w.svm, end);
    let stranger = Keypair::new();
    w.rejects(unlock_ix(&w, stranger.pubkey(), coins, vault, VOTES), &stranger, NOT_OWNER, "unlock by a stranger");
    w.rejects(unlock_ix(&w, voter.pubkey(), coins, vault, 0), &voter, BAD_PARAMS, "unlock of nothing");
    w.rejects(unlock_ix(&w, voter.pubkey(), coins, vault, VOTES + 1), &voter, INSUFFICIENT, "more than the stake");

    let close = |owner: Address| Instruction::new_with_bytes(w.gov, &[6], vec![
        AccountMeta::new(w.escrow, false),
        AccountMeta::new(owner, true),
    ]);
    let (close_by_voter, close_by_stranger) = (close(voter.pubkey()), close(stranger.pubkey()));
    w.accepts(unlock_ix(&w, voter.pubkey(), coins, vault, 40), &voter);
    w.rejects(close_by_voter.clone(), &voter, INSUFFICIENT, "close with coins in it");
    assert_eq!(read_u64(&w.svm, &w.escrow, ESCROW_AMOUNT), VOTES - 40);
    w.accepts(unlock_ix(&w, voter.pubkey(), coins, vault, VOTES - 40), &voter);
    assert_eq!(read_u64(&w.svm, &w.escrow, ESCROW_AMOUNT), 0);
    assert_eq!(read_u64(&w.svm, &vault, TOKEN_AMOUNT), 0);
    assert_eq!(read_u64(&w.svm, &coins, TOKEN_AMOUNT), VOTES);

    // Then the owner closes the empty escrow and gets its rent.
    w.rejects(close_by_stranger, &stranger, NOT_OWNER, "close by a stranger");
    let lamports = |w: &World, k: &Address| w.svm.get_account(k).map_or(0, |a| a.lamports);
    let (rent, before) = (lamports(&w, &w.escrow), lamports(&w, &voter.pubkey()));
    w.accepts(close_by_voter, &voter);
    assert_eq!(lamports(&w, &w.escrow), 0);
    assert_eq!(lamports(&w, &voter.pubkey()), before + rent);
}

/// Governance opens proposals of the kinds 0 to 3 only: nothing could ever apply another one.
#[test]
fn a_proposal_of_an_unknown_kind_is_refused() {
    let mut w = World::new();
    let payer = w.payer.insecure_clone();
    for kind in [4u8, 5, 255] {
        let prop = create_prog_acc_kp(&mut w.svm, &w.gov, PROPOSAL_SIZE);
        let ix = w.proposal_ix(prop.pubkey(), kind);
        send_err_custom(&mut w.svm, ix, &payer, &[&payer, &prop], BAD_PARAMS, "unknown kind");
    }
    for kind in 0u8..=3 {
        let prop = create_prog_acc_kp(&mut w.svm, &w.gov, PROPOSAL_SIZE);
        let ix = w.proposal_ix(prop.pubkey(), kind);
        send_ok(&mut w.svm, ix, &payer, &[&payer, &prop]);
    }
}

/// A realm takes only a vault whose coins this program alone can move, and exactly the four accounts it names.
#[test]
fn a_realm_takes_only_a_vault_of_its_own() {
    let mut w = World::new();
    let realm = create_prog_acc_kp(&mut w.svm, &w.gov, REALM_SIZE);
    let (authority, _) = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &w.gov);
    let (other_authority, _) = Address::find_program_address(&[b"govv", w.realm.as_ref()], &w.gov);
    let vault = create_tok_acc(&mut w.svm, &w.mint, &authority, 7);
    let (gov, mint) = (w.gov, w.mint);
    let init = |vault: Address, authority: Address, period: u64| {
        let mut data = vec![0u8];
        data.extend_from_slice(&period.to_le_bytes());
        Instruction::new_with_bytes(gov, &data, vec![
            AccountMeta::new(realm.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new_readonly(authority, false),
        ])
    };

    // One field of the vault is wrong at a time: a delegate, wrapped SOL, a close authority.
    for (offset, label) in [(72, "delegate"), (109, "wrapped SOL"), (129, "close authority")] {
        let bad = create_tok_acc(&mut w.svm, &mint, &authority, 0);
        let mut account = w.svm.get_account(&bad).unwrap();
        account.data[offset] = 1;
        w.svm.set_account(bad, account).unwrap();
        w.rejects(init(bad, authority, 100), &realm, VAULT_MISMATCH, label);
    }
    let foreign = create_tok_acc(&mut w.svm, &mint, &Keypair::new().pubkey(), 0);
    w.rejects(init(foreign, authority, 100), &realm, VAULT_MISMATCH, "vault of somebody else");
    let of_other = create_tok_acc(&mut w.svm, &mint, &other_authority, 0);
    w.rejects(init(of_other, other_authority, 100), &realm, PDA_MISMATCH, "vault authority of another realm");
    w.rejects(init(vault, authority, 0), &realm, BAD_PARAMS, "no voting period");

    let mut five = init(vault, authority, 100);
    five.accounts.push(AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false));
    let payer = w.payer.insecure_clone();
    let error = send_ixs_try(&mut w.svm, &[five], &payer, &[&payer, &realm]).expect_err("five accounts");
    assert!(error.contains("InvalidArgument"), "five accounts: {error}");

    // Coins that are already in the vault do no harm.
    w.accepts(init(vault, authority, 100), &realm);
    assert_eq!(w.svm.get_account(&realm.pubkey()).unwrap().data[REALM_VAULT..REALM_VAULT + 32], vault.to_bytes());
}
