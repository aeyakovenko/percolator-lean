//! Incentives Op 6 (`CloseReceiptCheckpoint`) on the certified ELF.
//!
//! Only the receipt owner can close a checkpoint, only once claims are open for its last epoch, and an unclaimed
//! score is lost only with the explicit forfeit byte. The checkpoint's whole balance goes to the owner. The
//! checkpoint is made by the real instructions: InitIncentives, InitEpochPool, SubmitReceipt and ClaimEpoch.
use super::*;

const BAD_PARAMS: u32 = 800;
const CLAIM_NOT_OPEN: u32 = 809;
const NOTHING_TO_CLAIM: u32 = 810;
const NOT_OWNER: u32 = 816;

const CFG_GENESIS_SLOT: usize = 136;
const CHK_SCORE: usize = 152;
const EPOCH_LEN: u64 = 100;
/// Claims for epoch 0 open half an epoch after it ends.
const CLAIM_OPEN: u64 = EPOCH_LEN + EPOCH_LEN / 2;

struct World {
    svm: LiteSVM,
    payer: Keypair,
    owner: Keypair,
    inc: Address,
    cfg: Address,
    mint: Address,
    mint_auth: Address,
    pool: Address,
    chk: Address,
    genesis: u64,
}

impl World {
    /// `owner` holds the only receipt of epoch 0 and has a checkpoint with an unclaimed score.
    fn new() -> Self {
        let mut svm = mainnet_svm();
        let (payer, owner) = (Keypair::new(), Keypair::new());
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
        let inc = Keypair::new().pubkey();
        let elf = std::fs::read(repo_root().join("build/incentives_module.so"))
            .unwrap_or_else(|e| panic!("build/incentives_module.so missing ({e}), run ./scripts/build-and-test.sh first"));
        svm.add_program(inc, &elf).unwrap();
        set_slot(&mut svm, 100);

        // InitIncentives with one genesis target
        let cfg = create_prog_acc_kp(&mut svm, &inc, 208);
        let (mint_auth, _) = Address::find_program_address(&[b"incm", cfg.pubkey().as_ref()], &inc);
        let mint = Keypair::new().pubkey();
        svm.set_account(mint, Account {
            lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &mint_auth),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
        }).unwrap();
        let (target_key, receipt_program) = (Keypair::new().pubkey(), Keypair::new().pubkey());
        let (target, _) = Address::find_program_address(
            &[b"inct", cfg.pubkey().as_ref(), target_key.as_ref()], &inc);
        create_prog_acc_at(&mut svm, target, &inc, 144);
        let mut data = vec![0u8; 187];
        for (off, value) in [(1, 1_000u64), (17, 1_000), (25, EPOCH_LEN), (33, 2), (41, 1)] {
            data[off..off + 8].copy_from_slice(&value.to_le_bytes());
        }
        data[113] = 1;
        data[115..147].copy_from_slice(target_key.as_ref());
        data[147..179].copy_from_slice(receipt_program.as_ref());
        data[179..187].copy_from_slice(&10_000u64.to_le_bytes());
        send_ok(&mut svm, Instruction::new_with_bytes(inc, &data, vec![
            AccountMeta::new(cfg.pubkey(), true),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
            AccountMeta::new(target, false),
        ]), &payer, &[&payer, &cfg]);
        let cfg = cfg.pubkey();
        let genesis = read_u64(&svm, &cfg, CFG_GENESIS_SLOT);

        // InitEpochPool for epoch 0
        let (pool, _) = Address::find_program_address(&[b"incp", target.as_ref(), &0u64.to_le_bytes()], &inc);
        create_prog_acc_at(&mut svm, pool, &inc, 104);
        send_ok(&mut svm, Instruction::new_with_bytes(inc, &[1, 0, 0, 0, 0, 0, 0, 0, 0], vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new_readonly(target, false),
            AccountMeta::new(pool, false),
        ]), &payer, &[&payer]);

        // SubmitReceipt at the end of the epoch
        let receipt = Keypair::new().pubkey();
        let mut data = vec![0u8; 152];
        data[0..4].copy_from_slice(&0x524C5650u32.to_le_bytes());
        data[8..40].copy_from_slice(target_key.as_ref());
        data[40..72].copy_from_slice(owner.pubkey().as_ref());
        data[72..80].copy_from_slice(&1u64.to_le_bytes());
        data[104..112].copy_from_slice(&genesis.to_le_bytes());
        svm.set_account(receipt, Account {
            lamports: 10_000_000, data, owner: receipt_program, executable: false, rent_epoch: 0,
        }).unwrap();
        let (chk, _) = Address::find_program_address(&[b"incc", cfg.as_ref(), receipt.as_ref()], &inc);
        create_prog_acc_at(&mut svm, chk, &inc, 160);
        set_slot(&mut svm, genesis + EPOCH_LEN);
        send_ok(&mut svm, Instruction::new_with_bytes(inc, &[2, 0], vec![
            AccountMeta::new_readonly(cfg, false),
            AccountMeta::new_readonly(target, false),
            AccountMeta::new(pool, false),
            AccountMeta::new(chk, false),
            AccountMeta::new_readonly(receipt, false),
            AccountMeta::new_readonly(owner.pubkey(), true),
        ]), &payer, &[&payer, &owner]);
        assert_eq!(read_u64(&svm, &chk, CHK_SCORE), 1);

        World { svm, payer, owner, inc, cfg, mint, mint_auth, pool, chk, genesis }
    }

    fn claim(&mut self) {
        let dest = create_tok_acc(&mut self.svm, &self.mint, &self.owner.pubkey(), 0);
        send_ok(&mut self.svm, Instruction::new_with_bytes(self.inc, &[3], vec![
            AccountMeta::new_readonly(self.cfg, false),
            AccountMeta::new(self.pool, false),
            AccountMeta::new(self.chk, false),
            AccountMeta::new_readonly(self.owner.pubkey(), true),
            AccountMeta::new(self.mint, false),
            AccountMeta::new(dest, false),
            AccountMeta::new_readonly(self.mint_auth, false),
            AccountMeta::new_readonly(TOKEN_PROGRAM_ID, false),
        ]), &self.payer, &[&self.payer, &self.owner]);
        assert_eq!(token_amount(&self.svm, &dest), 1_000);
    }

    fn close_ix(&self, owner: Address, signed: bool, data: &[u8]) -> Instruction {
        Instruction::new_with_bytes(self.inc, data, vec![
            AccountMeta::new_readonly(self.cfg, false),
            AccountMeta::new(self.chk, false),
            AccountMeta::new(owner, signed),
        ])
    }

    /// The transaction fails with `error`, and neither the checkpoint nor the owner changes.
    fn rejects(&mut self, ixs: &[Instruction], signers: &[&Keypair], error: &str, label: &str) {
        let keys = [self.cfg, self.chk, self.owner.pubkey()];
        let before = keys.map(|k| self.svm.get_account(&k));
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let err = send_ixs_try(&mut self.svm, ixs, &self.payer, &all)
            .expect_err(&format!("{label}: must be rejected"));
        assert!(err.contains(error), "{label}: expected {error}, got {err}");
        assert_eq!(keys.map(|k| self.svm.get_account(&k)), before, "{label}: an account changed");
    }

    /// The close succeeds, the checkpoint is gone, and the owner has gained exactly its balance.
    fn closes(&mut self, data: &[u8], label: &str) {
        let balance = |svm: &LiteSVM, key: &Address| svm.get_account(key).map_or(0, |a| a.lamports);
        let (rent, before) = (balance(&self.svm, &self.chk), balance(&self.svm, &self.owner.pubkey()));
        assert!(rent > 0);
        let cfg = self.svm.get_account(&self.cfg);
        let ix = self.close_ix(self.owner.pubkey(), true, data);
        let cu = send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &self.owner]);
        println!("CloseReceiptCheckpoint ({label}): {cu} CU");
        assert_eq!(balance(&self.svm, &self.chk), 0);
        assert_eq!(balance(&self.svm, &self.owner.pubkey()), before + rent);
        assert_eq!(self.svm.get_account(&self.cfg), cfg);
    }
}

fn custom(ix: usize, code: u32) -> String {
    format!("InstructionError({ix}, Custom({code}))")
}

#[test]
fn claimed_checkpoint_closes_to_its_owner() {
    let mut w = World::new();
    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN);
    w.claim();
    w.closes(&[6, 0], "claimed");
}

#[test]
fn unclaimed_score_needs_the_forfeit_byte() {
    let mut w = World::new();
    let owner = w.owner.insecure_clone();
    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN);
    for forfeit in [0, 2, 255] {
        let ix = w.close_ix(owner.pubkey(), true, &[6, forfeit]);
        w.rejects(&[ix], &[&owner], &custom(0, NOTHING_TO_CLAIM), "unclaimed without forfeit");
    }
    let ix = w.close_ix(owner.pubkey(), true, &[6]);
    w.rejects(&[ix], &[&owner], "InstructionError(0, InvalidInstructionData)", "forfeit byte missing");
    w.closes(&[6, 1], "forfeit");
}

#[test]
fn only_the_owner_closes_and_only_after_claims_open() {
    let mut w = World::new();
    let owner = w.owner.insecure_clone();
    let thief = Keypair::new();

    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN - 1);
    let ix = w.close_ix(owner.pubkey(), true, &[6, 1]);
    w.rejects(&[ix], &[&owner], &custom(0, CLAIM_NOT_OPEN), "one slot too early");

    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN);
    let ix = w.close_ix(thief.pubkey(), true, &[6, 1]);
    w.rejects(&[ix], &[&thief], &custom(0, NOT_OWNER), "wrong owner");
    let ix = w.close_ix(owner.pubkey(), false, &[6, 1]);
    w.rejects(&[ix], &[], "InstructionError(0, MissingRequiredSignature)", "unsigned owner");
    let ix = w.close_ix(w.chk, false, &[6, 1]);
    w.rejects(&[ix], &[], &custom(0, BAD_PARAMS), "checkpoint as its own owner");
    w.closes(&[6, 1], "first allowed slot");
}

/// The attack: refill the closed checkpoint before the transaction ends, so that it is not removed, and use it again.
/// The refilled address belongs to the System program, so the module refuses it.
#[test]
fn refilled_checkpoint_stays_closed() {
    let mut w = World::new();
    let owner = w.owner.insecure_clone();
    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN);
    let close = w.close_ix(owner.pubkey(), true, &[6, 1]);
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&10_000_000u64.to_le_bytes());
    let refill = Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &data, vec![
        AccountMeta::new(owner.pubkey(), true),
        AccountMeta::new(w.chk, false),
    ]);
    w.rejects(&[close.clone(), refill, close], &[&owner], "InstructionError(2, IllegalOwner)",
        "close, refill, close again");
}
