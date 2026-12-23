//! A record that marks something as used must exist at one address only.
//!
//! The same seeds usually have a valid program address for about half of all bumps. If a program accepted a
//! caller-chosen bump, a second empty record would let the same coins vote again, the same receipt score again,
//! or the same proposal apply again. Governance and Incentives therefore search for the canonical address
//! (`derivePda` / `checkPdaKey`). Each test builds a real second address (the next valid bump below the
//! canonical one) and checks that it is refused at allocation and, with a program-owned record placed there
//! directly, at the point of use. The control is the same instruction with only the address changed to the
//! canonical one, which succeeds.
use super::*;

/// `GErr.pdaMismatch`, returned only by the canonical address check. Incentives uses the same helpers.
const PDA_MISMATCH: u32 = 708;
const ALREADY_VOTED: u32 = 714;
const ALREADY_APPLIED: u32 = 814;

const REALM_SIZE: usize = 88;
const ESCROW_SIZE: usize = 88;
const PROPOSAL_SIZE: usize = 144;
const VOTE_RECORD_SIZE: usize = 80;
const CFG_SIZE: usize = 208;
const TARGET_SIZE: usize = 144;
const POOL_SIZE: usize = 104;
const CHECKPOINT_SIZE: usize = 160;
const APPLIED_SIZE: usize = 80;

const PROP_YES_VOTES: usize = 136;
const ESCROW_UNLOCK_SLOT: usize = 80;
const CFG_GENESIS_SLOT: usize = 136;
const CFG_PENDING_MINT_BPS: usize = 168;
const POOL_TOTAL_SCORE: usize = 56;
const CHK_SCORE: usize = 152;

const EPOCH_LEN: u64 = 1_000;
const VOTES: u64 = 100;
const RECORD_RENT: u64 = 10_000_000;

fn load_elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

/// The canonical address of `seeds` and the next valid address below it, both owned by `program`.
fn canonical_and_second(seeds: &[&[u8]], program: &Address) -> (Address, Address) {
    let (canonical, bump) = Address::find_program_address(seeds, program);
    let at = |bump: u8| {
        let bump = [bump];
        let mut with_bump = seeds.to_vec();
        with_bump.push(&bump);
        Address::create_program_address(&with_bump, program).ok()
    };
    assert_eq!(at(bump), Some(canonical));
    let second = (0..bump).rev().find_map(at).expect("a second valid bump exists");
    assert_ne!(second, canonical);
    (canonical, second)
}

/// One realm, one voter holding the whole supply, and one incentives config bound to that realm.
struct World {
    svm: LiteSVM,
    payer: Keypair,
    /// Funds record allocations. Separate from the fee payer, so a rejection must leave it unchanged.
    funder: Keypair,
    gov: Address,
    inc: Address,
    mint: Address,
    realm: Address,
    voter: Keypair,
    escrow: Address,
    cfg: Address,
    target: Address,
    target_key: Address,
    receipt_program: Address,
}

impl World {
    fn new() -> Self {
        let mut svm = mainnet_svm();
        let payer = Keypair::new();
        let funder = Keypair::new();
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&funder.pubkey(), 100_000_000_000).unwrap();
        let gov = Keypair::new().pubkey();
        let inc = Keypair::new().pubkey();
        svm.add_program(gov, &load_elf("governance_module.so")).unwrap();
        svm.add_program(inc, &load_elf("incentives_module.so")).unwrap();
        set_slot(&mut svm, 1_000);

        let cfg = create_prog_acc_kp(&mut svm, &inc, CFG_SIZE);
        let (mint_auth, _) = Address::find_program_address(&[b"incm", cfg.pubkey().as_ref()], &inc);
        let mint = Keypair::new().pubkey();
        svm.set_account(mint, Account {
            lamports: SPL_TOKEN_RENT_MIN,
            data: make_spl_mint(0, VOTES, &mint_auth),
            owner: TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        }).unwrap();

        // InitGovRealm
        let realm = create_prog_acc_kp(&mut svm, &gov, REALM_SIZE);
        let (escrow_auth, _) = Address::find_program_address(&[b"govv", realm.pubkey().as_ref()], &gov);
        let vault = create_tok_acc(&mut svm, &mint, &escrow_auth, 0);
        let mut data = vec![0u8];
        data.extend_from_slice(&100u64.to_le_bytes());
        send_ok(&mut svm, Instruction::new_with_bytes(gov, &data, vec![
            AccountMeta::new(realm.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ]), &payer, &[&payer, &realm]);

        // LockVoteCoins
        let voter = Keypair::new();
        let voter_tok = create_tok_acc(&mut svm, &mint, &voter.pubkey(), VOTES);
        let escrow = create_prog_acc_kp(&mut svm, &gov, ESCROW_SIZE);
        let mut data = vec![1u8];
        data.extend_from_slice(&VOTES.to_le_bytes());
        send_ok(&mut svm, Instruction::new_with_bytes(gov, &data, vec![
            AccountMeta::new_readonly(realm.pubkey(), false),
            AccountMeta::new(escrow.pubkey(), true),
            AccountMeta::new_readonly(voter.pubkey(), true),
            AccountMeta::new(voter_tok, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(vault, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ]), &payer, &[&payer, &voter, &escrow]);

        // InitIncentives with one genesis target
        let target_key = Keypair::new().pubkey();
        let receipt_program = Keypair::new().pubkey();
        let (target, _) = Address::find_program_address(
            &[b"inct", cfg.pubkey().as_ref(), target_key.as_ref()], &inc);
        create_prog_acc_at(&mut svm, target, &inc, TARGET_SIZE);
        let mut data = vec![0u8; 187];
        for (off, value) in [(1, 1_000_000u64), (17, 1_000_000), (25, EPOCH_LEN), (33, 2), (41, 4)] {
            data[off..off + 8].copy_from_slice(&value.to_le_bytes());
        }
        data[49..81].copy_from_slice(gov.as_ref());
        data[81..113].copy_from_slice(realm.pubkey().as_ref());
        data[113] = 1;
        data[115..147].copy_from_slice(target_key.as_ref());
        data[147..179].copy_from_slice(receipt_program.as_ref());
        data[179..187].copy_from_slice(&5_000u64.to_le_bytes());
        send_ok(&mut svm, Instruction::new_with_bytes(inc, &data, vec![
            AccountMeta::new(cfg.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new(target, false),
        ]), &payer, &[&payer, &cfg]);

        World {
            svm, payer, funder, gov, inc, mint, realm: realm.pubkey(), voter, escrow: escrow.pubkey(),
            cfg: cfg.pubkey(), target, target_key, receipt_program,
        }
    }

    /// CreateProposal of any kind in the unused account `prop`, with the value 200 for `cfg`.
    pub(super) fn proposal_ix(&self, prop: Address, kind: u8) -> Instruction {
        let mut data = vec![0u8; 75];
        data[0] = 3;
        data[1] = kind;
        data[3..11].copy_from_slice(&200u64.to_le_bytes());
        data[11..43].copy_from_slice(self.cfg.as_ref());
        Instruction::new_with_bytes(self.gov, &data, vec![
            AccountMeta::new(self.realm, false),
            AccountMeta::new(prop, true),
            AccountMeta::new_readonly(self.mint, false),
        ])
    }

    /// CreateProposal for a new emission rate (`actionKind = 2`).
    fn create_proposal(&mut self) -> Address {
        let prop = create_prog_acc_kp(&mut self.svm, &self.gov, PROPOSAL_SIZE);
        let ix = self.proposal_ix(prop.pubkey(), 2);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &prop]);
        prop.pubkey()
    }

    fn cast_vote_ix(&self, prop: Address, record: Address) -> Instruction {
        Instruction::new_with_bytes(self.gov, &[4], vec![
            AccountMeta::new(prop, false),
            AccountMeta::new(self.escrow, false),
            AccountMeta::new(record, false),
            AccountMeta::new_readonly(self.voter.pubkey(), true),
        ])
    }

    /// `head` is `[6]` for a vote record and `[5, kind]` for an incentives record.
    fn alloc_ix(&self, program: Address, head: &[u8], k1: Address, k2: Address, record: Address) -> Instruction {
        let mut data = head.to_vec();
        data.extend_from_slice(&RECORD_RENT.to_le_bytes());
        data.extend_from_slice(k1.as_ref());
        data.extend_from_slice(k2.as_ref());
        Instruction::new_with_bytes(program, &data, vec![
            AccountMeta::new(self.funder.pubkey(), true),
            AccountMeta::new(record, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ])
    }

    /// `ix` fails with exactly `code` in this program, and none of its accounts changes.
    fn rejects(&mut self, ix: Instruction, signer: &Keypair, code: u32, label: &str) {
        let keys: Vec<Address> = ix.accounts.iter().map(|m| m.pubkey).collect();
        let snapshot = |svm: &LiteSVM| keys.iter().map(|k| svm.get_account(k)).collect::<Vec<_>>();
        let before = snapshot(&self.svm);
        send_err_custom(&mut self.svm, ix, &self.payer, &[&self.payer, signer], code, label);
        assert_eq!(snapshot(&self.svm), before, "{label}: a rejected instruction changed an account");
    }

    fn accepts(&mut self, ix: Instruction, signer: &Keypair) {
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, signer]);
    }

    /// Allocation is refused at `second` and works at `canonical`. Then place at `second` an exact copy of the
    /// fresh canonical record, so that afterwards the two differ in nothing but their address.
    fn alloc_then_copy(&mut self, program: Address, head: &[u8], k1: Address, k2: Address,
        canonical: Address, second: Address, size: usize) {
        let funder = self.funder.insecure_clone();
        assert!(self.svm.get_account(&second).is_none());
        let ix = self.alloc_ix(program, head, k1, k2, second);
        self.rejects(ix, &funder, PDA_MISMATCH, "allocation at the second address");
        let ix = self.alloc_ix(program, head, k1, k2, canonical);
        self.accepts(ix, &funder);
        let fresh = self.svm.get_account(&canonical).unwrap();
        assert_eq!((fresh.owner, &fresh.data), (program, &vec![0u8; size]));
        // Refused because of its address, not because the canonical record already exists.
        let ix = self.alloc_ix(program, head, k1, k2, second);
        self.rejects(ix, &funder, PDA_MISMATCH, "allocation at the second address, canonical record present");
        self.svm.set_account(second, fresh).unwrap();
    }
}

/// `(proposal, voter)` has one vote record: AllocVoteRecord (op 6) and CastVote (op 4).
#[test]
fn second_vote_record_address_is_rejected() {
    let mut w = World::new();
    let voter = w.voter.insecure_clone();
    let prop = w.create_proposal();
    let (canonical, second) = canonical_and_second(
        &[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
    w.alloc_then_copy(w.gov, &[6], prop, voter.pubkey(), canonical, second, VOTE_RECORD_SIZE);

    w.rejects(w.cast_vote_ix(prop, second), &voter, PDA_MISMATCH, "first vote through the second address");
    w.accepts(w.cast_vote_ix(prop, canonical), &voter);
    assert_eq!(read_u64(&w.svm, &prop, PROP_YES_VOTES), VOTES);
    assert!(read_u64(&w.svm, &w.escrow, ESCROW_UNLOCK_SLOT) > 0);

    // The attack: the canonical record is used up, and an empty one waits at the second address.
    w.rejects(w.cast_vote_ix(prop, second), &voter, PDA_MISMATCH, "double vote through the second address");
    w.rejects(w.cast_vote_ix(prop, canonical), &voter, ALREADY_VOTED, "double vote through the canonical record");
    assert_eq!(read_u64(&w.svm, &prop, PROP_YES_VOTES), VOTES);
}

/// `(cfg, receipt)` has one checkpoint: AllocRecord kind 1 (op 5) and SubmitReceipt (op 2).
#[test]
fn second_receipt_checkpoint_address_is_rejected() {
    const SHARES: u64 = 1_000;
    let mut w = World::new();
    let owner = Keypair::new();
    let genesis = read_u64(&w.svm, &w.cfg, CFG_GENESIS_SLOT);

    // InitEpochPool for epoch 0
    let (pool, _) = Address::find_program_address(&[b"incp", w.target.as_ref(), &0u64.to_le_bytes()], &w.inc);
    create_prog_acc_at(&mut w.svm, pool, &w.inc, POOL_SIZE);
    send_ok(&mut w.svm, Instruction::new_with_bytes(w.inc, &[1, 0, 0, 0, 0, 0, 0, 0, 0], vec![
        AccountMeta::new_readonly(w.cfg, false),
        AccountMeta::new_readonly(w.target, false),
        AccountMeta::new(pool, false),
    ]), &w.payer, &[&w.payer]);

    // A vault receipt that has existed since genesis
    let receipt = Keypair::new().pubkey();
    let mut data = vec![0u8; 152];
    data[0..4].copy_from_slice(&0x524C5650u32.to_le_bytes());
    data[8..40].copy_from_slice(w.target_key.as_ref());
    data[40..72].copy_from_slice(owner.pubkey().as_ref());
    data[72..80].copy_from_slice(&SHARES.to_le_bytes());
    data[104..112].copy_from_slice(&genesis.to_le_bytes());
    w.svm.set_account(receipt, Account {
        lamports: 10_000_000, data, owner: w.receipt_program, executable: false, rent_epoch: 0,
    }).unwrap();

    let (canonical, second) = canonical_and_second(&[b"incc", w.cfg.as_ref(), receipt.as_ref()], &w.inc);
    w.alloc_then_copy(w.inc, &[5, 1], w.cfg, receipt, canonical, second, CHECKPOINT_SIZE);

    let (inc, cfg, target) = (w.inc, w.cfg, w.target);
    let submit = |chk: Address| Instruction::new_with_bytes(inc, &[2, 0], vec![
        AccountMeta::new_readonly(cfg, false),
        AccountMeta::new_readonly(target, false),
        AccountMeta::new(pool, false),
        AccountMeta::new(chk, false),
        AccountMeta::new_readonly(receipt, false),
        AccountMeta::new_readonly(owner.pubkey(), true),
    ]);
    set_slot(&mut w.svm, genesis + EPOCH_LEN / 2);
    w.rejects(submit(second), &owner, PDA_MISMATCH, "first submission through the second address");
    w.accepts(submit(canonical), &owner);
    assert_eq!(read_u64(&w.svm, &canonical, CHK_SCORE), SHARES / 2);
    assert_eq!(read_u64(&w.svm, &pool, POOL_TOTAL_SCORE), SHARES / 2);

    // The attack: count the same slots of the same receipt again in an empty checkpoint.
    w.rejects(submit(second), &owner, PDA_MISMATCH, "double score through the second address");
    // A repeated submission is allowed, and the canonical checkpoint remembers that these slots are counted.
    w.accepts(submit(canonical), &owner);
    assert_eq!(read_u64(&w.svm, &canonical, CHK_SCORE), SHARES / 2);
    assert_eq!(read_u64(&w.svm, &pool, POOL_TOTAL_SCORE), SHARES / 2);
}

/// `(cfg, proposal)` has one applied marker: AllocRecord kind 2 (op 5) and ApplyGovProposal (op 4).
#[test]
fn second_applied_proposal_address_is_rejected() {
    let mut w = World::new();
    let voter = w.voter.insecure_clone();
    let payer = w.payer.insecure_clone();
    let prop = w.create_proposal();
    let (record, _) = Address::find_program_address(
        &[b"govr", prop.as_ref(), voter.pubkey().as_ref()], &w.gov);
    create_prog_acc_at(&mut w.svm, record, &w.gov, VOTE_RECORD_SIZE);
    w.accepts(w.cast_vote_ix(prop, record), &voter);
    send_ok(&mut w.svm, Instruction::new_with_bytes(w.gov, &[5], vec![
        AccountMeta::new(prop, false),
        AccountMeta::new_readonly(w.realm, false),
        AccountMeta::new_readonly(w.mint, false),
    ]), &payer, &[&payer]);

    let (canonical, second) = canonical_and_second(&[b"inca", w.cfg.as_ref(), prop.as_ref()], &w.inc);
    w.alloc_then_copy(w.inc, &[5, 2], w.cfg, prop, canonical, second, APPLIED_SIZE);

    let (inc, cfg, target) = (w.inc, w.cfg, w.target);
    let apply = |applied: Address| Instruction::new_with_bytes(inc, &[4], vec![
        AccountMeta::new(cfg, false),
        AccountMeta::new_readonly(prop, false),
        AccountMeta::new(applied, false),
        AccountMeta::new(target, false),
    ]);
    w.rejects(apply(second), &payer, PDA_MISMATCH, "first application through the second address");
    assert_eq!(read_u64(&w.svm, &cfg, CFG_PENDING_MINT_BPS), 0);
    w.accepts(apply(canonical), &payer);
    assert_eq!(read_u64(&w.svm, &cfg, CFG_PENDING_MINT_BPS), 200);

    // The attack: the marker is set, and an empty one waits at the second address.
    w.rejects(apply(second), &payer, PDA_MISMATCH, "second application through the second address");
    w.rejects(apply(canonical), &payer, ALREADY_APPLIED, "second application through the canonical marker");
}

#[path = "unfunded_record_tests.rs"]
mod unfunded_record_tests;

#[path = "governance_lock_tests.rs"]
mod governance_lock_tests;
