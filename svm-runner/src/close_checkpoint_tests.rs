//! Incentives Op 6 (`CloseReceiptCheckpoint`) on the compiled program.
//!
//! Only the receipt owner can close a checkpoint, only once claims are open for its last epoch, and an unclaimed
//! score is lost only with the explicit forfeit byte. The checkpoint's whole balance goes to the owner. The
//! checkpoint is made by the real instructions: ops 0, 5, 1, 13, 2 and 3.
use super::*;
use crate::incentives_kit::*;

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

        // Ops 0 and 5: a config with one target
        let cfg_kp = create_prog_acc_kp(&mut svm, &inc, CFG_SIZE);
        let cfg = cfg_kp.pubkey();
        let mint_auth = mint_auth(inc, cfg);
        let mint = Keypair::new().pubkey();
        svm.set_account(mint, Account {
            lamports: SPL_TOKEN_RENT_MIN, data: make_spl_mint(6, 0, &mint_auth),
            owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0,
        }).unwrap();
        let first = First {
            key: Keypair::new().pubkey(), kind: 0, program: Keypair::new().pubkey(), weight: 10_000,
        };
        let schedule = Schedule {
            init_mint: 1_000, ramp: 0, terminal: 1_000, epoch_len: EPOCH_LEN, delay: 2, max_targets: 1,
        };
        let realm = set_realm(&mut svm, Address::default(), EPOCH_LEN);
        init_with_targets(&mut svm, inc, &payer, &cfg_kp, mint, &schedule, Address::default(), realm, &[first]);
        let target = target_of(inc, cfg, first.key);
        let genesis = read_u64(&svm, &cfg, CFG_GENESIS_SLOT);

        // Op 1 for epoch 0
        let pool = pool_of(inc, target, 0);
        send_ok(&mut svm, ix_open_pool(inc, cfg, target, payer.pubkey(), 0), &payer, &[&payer]);

        // Op 13, then op 2 at the end of the epoch
        let receipt = Keypair::new().pubkey();
        set_vault_receipt(&mut svm, receipt, first.program, first.key, owner.pubkey(), 1, 0, genesis);
        let chk = checkpoint_of(inc, cfg, receipt);
        send_ok(&mut svm, ix_open_checkpoint(inc, cfg, target, receipt, owner.pubkey()), &payer, &[&payer, &owner]);
        set_slot(&mut svm, genesis + EPOCH_LEN);
        send_ok(&mut svm, ix_submit(inc, cfg, target, pool, chk, receipt, owner.pubkey(), true),
            &payer, &[&payer, &owner]);
        assert_eq!(read_u64(&svm, &chk, CHK_SCORE), 1);

        World { svm, payer, owner, inc, cfg, mint, pool, chk, genesis }
    }

    fn claim(&mut self) {
        let dest = create_tok_acc(&mut self.svm, &self.mint, &self.owner.pubkey(), 0);
        let ix = ix_claim(self.inc, self.cfg, self.pool, self.chk, self.owner.pubkey(), self.mint, dest);
        send_ok(&mut self.svm, ix, &self.payer, &[&self.payer, &self.owner]);
        assert_eq!(token_amount(&self.svm, &dest), 1_000);
    }

    fn close_ix(&self, owner: Address, signed: bool, data: &[u8]) -> Instruction {
        ix_close_checkpoint(self.inc, self.cfg, self.chk, owner, signed, data)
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
        w.rejects(&[ix], &[&owner], "InstructionError(0, InvalidArgument)", "unclaimed without forfeit");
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
    w.rejects(&[ix], &[&owner], "InstructionError(0, InvalidArgument)", "one slot too early");

    set_slot(&mut w.svm, w.genesis + CLAIM_OPEN);
    let ix = w.close_ix(thief.pubkey(), true, &[6, 1]);
    w.rejects(&[ix], &[&thief], "InstructionError(0, IllegalOwner)", "wrong owner");
    let ix = w.close_ix(owner.pubkey(), false, &[6, 1]);
    w.rejects(&[ix], &[], "InstructionError(0, MissingRequiredSignature)", "unsigned owner");
    let ix = w.close_ix(w.chk, false, &[6, 1]);
    w.rejects(&[ix], &[], "InstructionError(0, ", "checkpoint as its own owner");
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
