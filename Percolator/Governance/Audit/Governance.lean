import Percolator.Governance.Audit.Close
import Percolator.Governance.Audit.Lock
import Percolator.Governance.Audit.OpenRealm
import Percolator.Governance.Audit.Propose
import Percolator.Governance.Impl.Handlers
import Percolator.GovernanceModule
import LeanSVM.Svm.Decl

/-!
# Percolator.Governance.Audit.Governance

Audited protocol promises and paired 1-to-1 outer-existential (`∃`) non-vacuity witnesses directly
over REAL compiled `Percolator.GovernanceModule.dispatch`, `#128` DSL handlers, `DslLedger`, and
`AgaveTxBounds`. Zero transitive imports of `Percolator.Core` or `Percolator.Verify`.
-/
namespace Percolator.Governance.Audit

open LeanSVM LeanSVM.Svm.Decl LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract Percolator.GovernanceModule Percolator.Governance.Impl

/-! ### Execution & State Helpers Over Real `GovernanceModule.dispatch` -/

/-- Committed post-transaction `Chain` from REAL `Percolator.GovernanceModule.dispatch` under `defaultCpiHandler`. -/
def runGov (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid GovernanceModule.dispatch ms sg ix

/-- `true` iff REAL `Percolator.GovernanceModule.dispatch` succeeds on serialized `(c, ms, sg, ix)`. -/
def govOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

/-- Valid serialized transaction boundary: `AgaveTxBounds` with distinct account keys. -/
def GovTxBounds (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Prop :=
  AgaveTxBounds c ms sg ix ∧ (ms.map TxAccMeta.key).Nodup

/-- Funded non-zero lamports for all accounts in `ks`. -/
def LiveKeys (c : Chain) (ks : List Pubkey) : Prop :=
  ∀ k ∈ ks, ∀ a, c.accts k = some a → a.lamports ≠ 0

/-- No distinct live `GovRealm` account in `ms` SHA-256 collides with `escAuth` under `TAG_GOV_ESCROW`. -/
def NoEscrowPdaCollision (c : Chain) (pid realmKey escAuth : Pubkey) (ms : List TxAccMeta) : Prop :=
  ∀ m ∈ ms, m.key ≠ realmKey → let a := c.acctOrEmpty m.key
    a.owner = pid → a.data.size = GovRealm.size.toNat → (GovRealm.readBytes a.data).magic = GOV_REALM_MAGIC →
    ∀ bump, pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW m.key bump) (pubkeyToBytes pid) ≠ pubkeyToBytes escAuth

/-- Reachable full-reserve escrow invariant for a live realm: live `GovRealm` pinned to a live non-native
    `escAuth`-owned `vaultKey` (no delegate), with `SPL(vaultKey) ≥ Σ live escrow.amount` over all escrows. -/
def RealmEscrowSolvent (pid realmKey vaultKey escAuth : Pubkey) (accts : Pubkey → Option ChainAcct) : Prop :=
  (∃ rA, accts realmKey = some rA ∧ rA.owner = pid ∧ rA.data.size = GovRealm.size.toNat ∧
    (GovRealm.readBytes rA.data).magic = GOV_REALM_MAGIC ∧
    (GovRealm.readBytes rA.data).escrowVault = vaultKey ∧ rA.lamports ≠ 0) ∧
  (∃ vA, accts vaultKey = some vA ∧ vA.owner = splTokenProgId ∧ vA.data.size = 165 ∧
    vA.splOwner = escAuth ∧ vA.splDelegateOpt = 0 ∧ vA.splIsNative = 0 ∧ vA.splState = 1 ∧ vA.lamports ≠ 0) ∧
  (∃ (ks : List Pubkey) (hNd : ks.Nodup),
    (∀ k, escrowContrib pid realmKey k (accts k) ≠ 0 → k ∈ ks) ∧
    (escrowLedger pid realmKey ks hNd).Solvent vaultKey accts)

/-! ### 1. Op 5 (`FinalizeProposal`) & Op 10 (`VetoProposal`) — Exact `↔` Specs -/

/-- Exact `↔` specification for Op 5 (`FinalizeProposal`) over REAL `GovernanceModule.dispatch`. -/
def FinalizeProposalIff : Prop :=
  ∀ c pid prop realm mint rest sg ix,
    let ms := prop :: realm :: mint :: rest
    GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 5 →
    let pA := c.acctOrEmpty prop.key
    let rA := c.acctOrEmpty realm.key
    let p0 := GovProposal.readBytes pA.data
    let r0 := GovRealm.readBytes rA.data
    (govOk c pid ms sg ix = true ↔
      prop.isWritable = true ∧ pA.owner = pid ∧ pA.lamports ≠ 0 ∧ pA.data.size = GovProposal.size.toNat ∧
      p0.magic = GOV_PROP_MAGIC ∧ rA.owner = pid ∧ rA.lamports ≠ 0 ∧ rA.data.size = GovRealm.size.toNat ∧
      r0.magic = GOV_REALM_MAGIC ∧ 82 ≤ (c.acctOrEmpty mint.key).data.size ∧ p0.realm = realm.key ∧
      r0.mint = mint.key ∧ p0.actionKind ≠ 3 ∧ p0.passed = 0 ∧
      p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
      c.slot.toNat < p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
      max p0.snapshotSupply.toNat (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36).toNat < 2 * p0.yesVotes.toNat) ∧
    (govOk c pid ms sg ix = false → (runGov c pid ms sg ix).accts = c.accts) ∧
    (govOk c pid ms sg ix = true → pA.lamports ≠ 0 →
      (∃ p', (runGov c pid ms sg ix).accts prop.key = some p' ∧
        ProposalPassedContract pid realm.key p' ∧ GovProposal.readBytes p'.data = { p0 with passed := 1 }) ∧
      (∀ k a, k ≠ prop.key → c.accts k = some a → a.lamports ≠ 0 → (runGov c pid ms sg ix).accts k = some a))

/-- Exact `↔` specification for Op 10 (`VetoProposal`) over REAL `GovernanceModule.dispatch`. -/
def VetoProposalIff : Prop :=
  ∀ c pid vetoProp origProp realm mint rest sg ix,
    let ms := vetoProp :: origProp :: realm :: mint :: rest
    GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 10 →
    let vpA := c.acctOrEmpty vetoProp.key
    let opA := c.acctOrEmpty origProp.key
    let rA := c.acctOrEmpty realm.key
    let vp0 := GovProposal.readBytes vpA.data
    let op0 := GovProposal.readBytes opA.data
    let r0 := GovRealm.readBytes rA.data
    (govOk c pid ms sg ix = true ↔
      vetoProp.isWritable = true ∧ origProp.isWritable = true ∧
      vpA.owner = pid ∧ vpA.lamports ≠ 0 ∧ vpA.data.size = GovProposal.size.toNat ∧ vp0.magic = GOV_PROP_MAGIC ∧
      opA.owner = pid ∧ opA.lamports ≠ 0 ∧ opA.data.size = GovProposal.size.toNat ∧ op0.magic = GOV_PROP_MAGIC ∧
      rA.owner = pid ∧ rA.lamports ≠ 0 ∧ rA.data.size = GovRealm.size.toNat ∧ r0.magic = GOV_REALM_MAGIC ∧
      82 ≤ (c.acctOrEmpty mint.key).data.size ∧ vp0.realm = realm.key ∧ op0.realm = realm.key ∧
      r0.mint = mint.key ∧ vp0.targetKey = origProp.key ∧ vp0.actionKind = 3 ∧ op0.actionKind ≠ 3 ∧
      vp0.passed = 0 ∧ op0.passed = 1 ∧ vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
      c.slot.toNat < vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
      strictVetoMajority vp0.yesVotes vp0.snapshotSupply
        (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36) op0.yesVotes = true) ∧
    (govOk c pid ms sg ix = false → (runGov c pid ms sg ix).accts = c.accts) ∧
    (govOk c pid ms sg ix = true → vpA.lamports ≠ 0 → opA.lamports ≠ 0 →
      (∃ vp' op', (runGov c pid ms sg ix).accts vetoProp.key = some vp' ∧
        (runGov c pid ms sg ix).accts origProp.key = some op' ∧
        ProposalPassedContract pid realm.key vp' ∧ ProposalVetoedContract pid realm.key op' ∧
        GovProposal.readBytes vp'.data = { vp0 with passed := 1 } ∧
        GovProposal.readBytes op'.data = { op0 with passed := 2 }) ∧
      (∀ k a, k ≠ vetoProp.key → k ≠ origProp.key → c.accts k = some a → a.lamports ≠ 0 →
        (runGov c pid ms sg ix).accts k = some a))

/-! ### 2. Dispatch Completeness, Escrow Exclusivity & Full-Op Reachable Genesis Solvency -/

/-- REAL `GovernanceModule.dispatch` rejects empty ix data and any opcode `≥ 11` with zero mutation. -/
def GovernanceRejectsUnknownOpcode : Prop :=
  ∀ c pid ms sg ix, GovTxBounds c ms sg ix → (ix.size = 0 ∨ 11 ≤ (byteArrayRead ix 0).toNat) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-- Across ALL GovernanceModule ops (0–10 + unknown), a live `VoteEscrow`'s bytes never change unless
    its owner signed (`e0.owner ∈ sg`) via `Lock` (Op 1), `Unlock` (Op 2), `Close` (Op 7, empty & unlocked),
    or `CastVote` (Op 4, preserving `magic/realm/owner/amount` with monotonic `e0.unlockSlot ≤ e'.unlockSlot`). -/
def EscrowBytesOnlyOwnerOrVoteLock : Prop :=
  ∀ c pid ms sg ix k a,
    GovTxBounds c ms sg ix → c.accts k = some a → a.owner = pid → a.data.size = VoteEscrow.size.toNat →
    (VoteEscrow.readBytes a.data).magic = GOV_ESCROW_MAGIC → a.lamports ≠ 0 →
    let e0 := VoteEscrow.readBytes a.data
    let c' := runGov c pid ms sg ix
    (∃ a', c'.accts k = some a' ∧ a'.owner = pid ∧ a'.data = a.data ∧ a'.lamports ≠ 0) ∨
    (e0.owner ∈ sg ∧ 0 < ix.size ∧
      (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨
       (byteArrayRead ix 0 = 7 ∧ e0.amount = 0 ∧ e0.unlockSlot ≤ c.slot) ∨
       (byteArrayRead ix 0 = 4 ∧ ∃ a', c'.accts k = some a' ∧ a'.owner = pid ∧
         a'.data.size = VoteEscrow.size.toNat ∧ (VoteEscrow.readBytes a'.data).magic = GOV_ESCROW_MAGIC ∧
         (VoteEscrow.readBytes a'.data).realm = e0.realm ∧ (VoteEscrow.readBytes a'.data).owner = e0.owner ∧
         (VoteEscrow.readBytes a'.data).amount = e0.amount ∧
         e0.unlockSlot.toNat ≤ (VoteEscrow.readBytes a'.data).unlockSlot.toNat)))

/-- Reachable-state escrow ledger solvency: (1) Genesis — passing Op 0 (`InitGovRealm`) establishes
    `RealmEscrowSolvent` from zero live escrows, and (2) Preservation — EVERY GovernanceModule op (0–10 +
    unknown) preserves `RealmEscrowSolvent` (`SPL(vault) ≥ Σ live escrow.amount`) under off-curve PDA auth. -/
def EscrowGenesisAndPreservation : Prop :=
  (∀ c pid realm mint vault tok rest sg ix,
    let ms := realm :: mint :: vault :: tok :: rest
    GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 0 → govOk c pid ms sg ix = true →
    (c.acctOrEmpty realm.key).lamports ≠ 0 → (c.acctOrEmpty vault.key).lamports ≠ 0 →
    (c.acctOrEmpty vault.key).splIsNative = 0 → (∀ k, escrowContrib pid realm.key k (c.accts k) = 0) →
    RealmEscrowSolvent pid realm.key vault.key (c.acctOrEmpty vault.key).splOwner (runGov c pid ms sg ix).accts) ∧
  (∀ c pid realmKey vaultKey escAuth ms sg ix,
    GovTxBounds c ms sg ix → escAuth ∉ sg → NoEscrowPdaCollision c pid realmKey escAuth ms →
    RealmEscrowSolvent pid realmKey vaultKey escAuth c.accts →
    RealmEscrowSolvent pid realmKey vaultKey escAuth (runGov c pid ms sg ix).accts)

/-! ### 3. Paired 1-to-1 Outer-Existential Non-Vacuity Witnesses (`*NV`) -/

def FinalizeProposalIffNV : Prop :=
  ∃ cBad cGood pid prop realm mint other p0 p' o0, let ms := finalizeProposalMetas prop realm mint
    GovTxBounds cBad ms [] finalizeProposalIx ∧ GovTxBounds cGood ms [] finalizeProposalIx ∧
    cGood.accts prop = some p0 ∧ cGood.accts other = some o0 ∧ other ≠ prop ∧ o0.lamports ≠ 0 ∧
    (GovProposal.readBytes p0.data).passed = 0 ∧ govOk cBad pid ms [] finalizeProposalIx = false ∧
    (runGov cBad pid ms [] finalizeProposalIx).accts = cBad.accts ∧
    govOk cGood pid ms [] finalizeProposalIx = true ∧
    (runGov cGood pid ms [] finalizeProposalIx).accts prop = some p' ∧
    ProposalPassedContract pid realm p' ∧ (runGov cGood pid ms [] finalizeProposalIx).accts other = some o0

def VetoProposalIffNV : Prop :=
  ∃ cBad cGood pid vetoProp origProp realm mint other vp0 op0 vp' op' o0,
    let ms := vetoProposalMetas vetoProp origProp realm mint
    GovTxBounds cBad ms [] vetoProposalIx ∧ GovTxBounds cGood ms [] vetoProposalIx ∧
    cGood.accts vetoProp = some vp0 ∧ cGood.accts origProp = some op0 ∧ cGood.accts other = some o0 ∧
    other ≠ vetoProp ∧ other ≠ origProp ∧ o0.lamports ≠ 0 ∧ (GovProposal.readBytes vp0.data).passed = 0 ∧
    ProposalPassedContract pid realm op0 ∧ govOk cBad pid ms [] vetoProposalIx = false ∧
    (runGov cBad pid ms [] vetoProposalIx).accts = cBad.accts ∧
    govOk cGood pid ms [] vetoProposalIx = true ∧
    (runGov cGood pid ms [] vetoProposalIx).accts vetoProp = some vp' ∧
    (runGov cGood pid ms [] vetoProposalIx).accts origProp = some op' ∧
    ProposalPassedContract pid realm vp' ∧ ProposalVetoedContract pid realm op' ∧
    (runGov cGood pid ms [] vetoProposalIx).accts other = some o0

def GovernanceRejectsUnknownOpcodeNV : Prop :=
  ∃ c pid prop realm mint, let ms := finalizeProposalMetas prop realm mint
    GovTxBounds c ms [] (ByteArray.mk #[11]) ∧ GovTxBounds c ms [] finalizeProposalIx ∧
    govOk c pid ms [] (ByteArray.mk #[11]) = false ∧
    (runGov c pid ms [] (ByteArray.mk #[11])).accts = c.accts ∧ govOk c pid ms [] finalizeProposalIx = true

def EscrowBytesOnlyOwnerOrVoteLockNV : Prop :=
  ∃ c pid prop realm mint escrow a0 a', let ms := finalizeProposalMetas prop realm mint
    GovTxBounds c ms [] finalizeProposalIx ∧ c.accts escrow = some a0 ∧ a0.owner = pid ∧
    a0.data.size = VoteEscrow.size.toNat ∧ (VoteEscrow.readBytes a0.data).magic = GOV_ESCROW_MAGIC ∧
    a0.lamports ≠ 0 ∧ govOk c pid ms [] finalizeProposalIx = true ∧
    (runGov c pid ms [] finalizeProposalIx).accts escrow = some a' ∧ a'.data = a0.data

def EscrowGenesisAndPreservationNV : Prop :=
  ∃ c0 c1 pid realm mint vault escAuth prop,
    let ms0 := [⟨realm, true⟩, ⟨mint, false⟩, ⟨vault, false⟩, ⟨escAuth, false⟩]
    let ix0 := ByteArray.mk ((0 : UInt8) :: u64ToLeBytes 50).toArray
    let ms5 := finalizeProposalMetas prop realm mint
    GovTxBounds c0 ms0 [realm] ix0 ∧ govOk c0 pid ms0 [realm] ix0 = true ∧
    (c0.acctOrEmpty realm).lamports ≠ 0 ∧ (c0.acctOrEmpty vault).lamports ≠ 0 ∧
    (c0.acctOrEmpty vault).splIsNative = 0 ∧ (c0.acctOrEmpty vault).splOwner = escAuth ∧
    (∀ k, escrowContrib pid realm k (c0.accts k) = 0) ∧
    RealmEscrowSolvent pid realm vault escAuth (runGov c0 pid ms0 [realm] ix0).accts ∧
    GovTxBounds c1 ms5 [] finalizeProposalIx ∧ govOk c1 pid ms5 [] finalizeProposalIx = true ∧
    escAuth ∉ ([] : List Pubkey) ∧ NoEscrowPdaCollision c1 pid realm escAuth ms5 ∧
    RealmEscrowSolvent pid realm vault escAuth c1.accts ∧
    RealmEscrowSolvent pid realm vault escAuth (runGov c1 pid ms5 [] finalizeProposalIx).accts

/-! ### 4. Master Audited Promise Bundle -/

@[irreducible] def AllPromises : Prop :=
  FinalizeProposalIff ∧ FinalizeProposalIffNV ∧ VetoProposalIff ∧ VetoProposalIffNV ∧
  GovernanceRejectsUnknownOpcode ∧ GovernanceRejectsUnknownOpcodeNV ∧
  EscrowBytesOnlyOwnerOrVoteLock ∧ EscrowBytesOnlyOwnerOrVoteLockNV ∧
  EscrowGenesisAndPreservation ∧ EscrowGenesisAndPreservationNV ∧
  OpenRealmPromises ∧ OpenRealmPromisesNV ∧
  LockPromises ∧ LockPromisesNV ∧
  ProposePromises ∧ ProposePromisesNV ∧
  ClosePromises ∧ ClosePromisesNV

end Percolator.Governance.Audit
