import Percolator.Governance.Impl.Handlers
import Percolator.GovernanceModule
import LeanSVM.Svm.Decl

/-!
# Percolator.Governance.Audit.Governance

Audited protocol promises and paired 1-to-1 outer-existential (`∃`) non-vacuity witnesses
directly over REAL compiled `Percolator.GovernanceModule.dispatch`, the `#128` DSL handlers
(`finalizeProposalHandler`, `vetoProposalHandler`), `DslLedger.LedgerSpec` (`escrowLedger`),
and `AgaveTxBounds`.
Zero transitive imports of `Percolator.Core` or `Percolator.Verify`.
-/
namespace Percolator.Governance.Audit

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule
open Percolator.Governance.Impl

/-! ### Execution Helpers Over Real `GovernanceModule.dispatch` -/

/-- Committed post-transaction `Chain` from REAL `Percolator.GovernanceModule.dispatch`
    under `defaultCpiHandler` (classic SPL Token v1 + System program). -/
def runGov (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Chain :=
  executeChainTxn c pid GovernanceModule.dispatch ms sg ix

/-- `true` iff REAL `Percolator.GovernanceModule.dispatch` succeeds on serialized `(c, ms, sg, ix)`. -/
def govOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  Contract.succeeded (GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

/-- Valid serialized transaction boundary: `AgaveTxBounds` with distinct account keys. -/
def GovTxBounds (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop :=
  AgaveTxBounds c ms sg ix ∧ (ms.map TxAccMeta.key).Nodup

/-- Funded non-zero lamports for all accounts in `ks` (no unexpected rent-reap). -/
def LiveKeys (c : Chain) (ks : List Pubkey) : Prop :=
  ∀ k ∈ ks, ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### 1. Op 5 (`FinalizeProposal`) — `#128` `VerifiedHandlerEv` + `DeclEvent.silent` -/

/-- Any passing Op 5 on REAL `GovernanceModule.dispatch` refines `finalizeProposalHandler.model`,
    enforces strict coin majority (`max snapshot live < 2 * yes`) within `slot < endSlot + period`,
    `actionKind ≠ 3`, `passed = 0`, transitions `prop` to `ProposalPassedContract`, emits no logs,
    and leaves all other live accounts unchanged. -/
def FinalizeProposalStrictMajority : Prop :=
  ∀ c pid prop realm mint rest sg ix,
    let ms := prop :: realm :: mint :: rest
    GovTxBounds c ms sg ix → (c.acctOrEmpty prop.key).lamports ≠ 0 →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    govOk c pid ms sg ix = true →
    let p0 := GovProposal.readBytes (c.acctOrEmpty prop.key).data
    let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
    let live := byteArrayReadU64 (c.acctOrEmpty mint.key).data 36
    p0.realm = realm.key ∧ r0.mint = mint.key ∧
    p0.actionKind ≠ 3 ∧ p0.passed = 0 ∧
    p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
    c.slot.toNat < p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
    max p0.snapshotSupply.toNat live.toNat < 2 * p0.yesVotes.toNat ∧
    (∃ p', (runGov c pid ms sg ix).accts prop.key = some p' ∧
      ProposalPassedContract pid realm.key p' ∧
      GovProposal.readBytes p'.data = { p0 with passed := 1 }) ∧
    (∀ k a, k ≠ prop.key → c.accts k = some a → a.lamports ≠ 0 →
      (runGov c pid ms sg ix).accts k = some a)

/-- Op 5 rejects (leaving all accounts unchanged) when `strictMajority` fails, the finalization
    window has closed, `actionKind = 3` (veto proposal), or `passed ≠ 0`. -/
def FinalizeProposalRejectsNoMajorityOrLate : Prop :=
  ∀ c pid prop realm mint rest sg ix,
    let ms := prop :: realm :: mint :: rest
    GovTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    let p0 := GovProposal.readBytes (c.acctOrEmpty prop.key).data
    let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
    let live := byteArrayReadU64 (c.acctOrEmpty mint.key).data 36
    (strictMajority p0.yesVotes p0.snapshotSupply live = false ∨
     p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ≤ c.slot.toNat ∨
     p0.actionKind = 3 ∨ p0.passed ≠ 0) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-! ### 2. Op 10 (`VetoProposal`) — `#128` `VerifiedHandlerNEv 2` + `DeclEvent.silent` -/

/-- Any passing Op 10 on REAL `GovernanceModule.dispatch` refines `vetoProposalHandler.model`,
    enforces `strictVetoMajority` within `slot < vetoEndSlot + period`, `vpKind = 3`,
    `opKind ≠ 3`, `vp.targetKey = origProp.key`, `vp.passed = 0`, `op.passed = 1`, atomically flips
    `vetoProp` to `ProposalPassedContract` and `origProp` to `ProposalVetoedContract`, and leaves
    all other live accounts unchanged. -/
def VetoProposalAtomicFlip : Prop :=
  ∀ c pid vetoProp origProp realm mint rest sg ix,
    let ms := vetoProp :: origProp :: realm :: mint :: rest
    GovTxBounds c ms sg ix →
    (c.acctOrEmpty vetoProp.key).lamports ≠ 0 →
    (c.acctOrEmpty origProp.key).lamports ≠ 0 →
    0 < ix.size → byteArrayRead ix 0 = 10 →
    govOk c pid ms sg ix = true →
    let vp0 := GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data
    let op0 := GovProposal.readBytes (c.acctOrEmpty origProp.key).data
    let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
    let live := byteArrayReadU64 (c.acctOrEmpty mint.key).data 36
    vp0.realm = realm.key ∧ op0.realm = realm.key ∧ r0.mint = mint.key ∧
    vp0.targetKey = origProp.key ∧ vp0.actionKind = 3 ∧ op0.actionKind ≠ 3 ∧
    vp0.passed = 0 ∧ op0.passed = 1 ∧
    vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
    c.slot.toNat < vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
    strictVetoMajority vp0.yesVotes vp0.snapshotSupply live op0.yesVotes = true ∧
    (∃ vp' op',
      (runGov c pid ms sg ix).accts vetoProp.key = some vp' ∧
      (runGov c pid ms sg ix).accts origProp.key = some op' ∧
      ProposalPassedContract pid realm.key vp' ∧
      ProposalVetoedContract pid realm.key op' ∧
      GovProposal.readBytes vp'.data = { vp0 with passed := 1 } ∧
      GovProposal.readBytes op'.data = { op0 with passed := 2 }) ∧
    (∀ k a, k ≠ vetoProp.key → k ≠ origProp.key → c.accts k = some a → a.lamports ≠ 0 →
      (runGov c pid ms sg ix).accts k = some a)

/-- Op 10 rejects (leaving all accounts unchanged) when `strictVetoMajority` fails, `origProp`
    is not passed (`op.passed ≠ 1`), `vetoProp` is already decided (`vp.passed ≠ 0`),
    `vp.actionKind ≠ 3`, or the finalization window has closed. -/
def VetoProposalRejectsInsufficientOrUnpassed : Prop :=
  ∀ c pid vetoProp origProp realm mint rest sg ix,
    let ms := vetoProp :: origProp :: realm :: mint :: rest
    GovTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 10 →
    let vp0 := GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data
    let op0 := GovProposal.readBytes (c.acctOrEmpty origProp.key).data
    let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
    let live := byteArrayReadU64 (c.acctOrEmpty mint.key).data 36
    (strictVetoMajority vp0.yesVotes vp0.snapshotSupply live op0.yesVotes = false ∨
     op0.passed ≠ 1 ∨ vp0.passed ≠ 0 ∨ vp0.actionKind ≠ 3 ∨
     vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ≤ c.slot.toNat) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-! ### 3. `DslLedger` Escrow Solvency & Dispatch Completeness -/

/-- Both DSL-ported local governance ops (Op 5 `FinalizeProposal` and Op 10 `VetoProposal`)
    preserve `DslLedger` full-reserve escrow solvency `(escrowLedger pid realm ks hNd).Solvent vaultKey`
    unconditionally over any distinct finite escrow key set `ks`. -/
def EscrowLedgerPreservedAcrossLocalOps : Prop :=
  ∀ c pid realmKey vaultKey ks (hNd : ks.Nodup) ms sg ix,
    GovTxBounds c ms sg ix → LiveKeys c (vaultKey :: ks) →
    0 < ix.size → (byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 10) →
    (escrowLedger pid realmKey ks hNd).Solvent vaultKey c.accts →
    (escrowLedger pid realmKey ks hNd).Solvent vaultKey (runGov c pid ms sg ix).accts

/-- REAL `GovernanceModule.dispatch` rejects empty instruction data and any opcode `≥ 11`,
    leaving all chain accounts unchanged. -/
def GovernanceRejectsUnknownOpcode : Prop :=
  ∀ c pid ms sg ix,
    GovTxBounds c ms sg ix →
    (ix.size = 0 ∨ 11 ≤ (byteArrayRead ix 0).toNat) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-! ### 4. Op 2 (`UnlockVoteCoins`) — Owner Auth, Time-Lock & Reject Guard -/

/-- Op 2 rejects (leaving all accounts unchanged) when `owner` did not sign, `amount = 0`,
    `escrow` is still time-locked (`c.slot < escrow.unlockSlot`), or `escrow.amount < amount`. -/
def UnlockVoteCoinsRejectsUnsignedOrLocked : Prop :=
  ∀ c pid realm escrow owner ownerTok mint vault escAuth tok rest sg ix,
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    GovTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    (owner.key ∉ sg ∨
     (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0) ∨
     c.slot.toNat < e0.unlockSlot.toNat ∨
     (9 ≤ ix.size ∧ e0.amount.toNat < (byteArrayReadU64 ix 1).toNat)) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-! ### 5. Paired 1-to-1 Outer-Existential Non-Vacuity Witnesses (`*NV`) -/

def FinalizeProposalStrictMajorityNV : Prop :=
  ∃ c pid prop realm mint other p0 p' o0,
    let ms := finalizeProposalMetas prop realm mint
    let ix := finalizeProposalIx
    GovTxBounds c ms [] ix ∧
    c.accts prop = some p0 ∧ c.accts other = some o0 ∧ other ≠ prop ∧ o0.lamports ≠ 0 ∧
    (GovProposal.readBytes p0.data).passed = 0 ∧
    govOk c pid ms [] ix = true ∧
    (runGov c pid ms [] ix).accts prop = some p' ∧
    ProposalPassedContract pid realm p' ∧
    (runGov c pid ms [] ix).accts other = some o0

def FinalizeProposalRejectsNoMajorityOrLateNV : Prop :=
  ∃ cBad cGood pid prop realm mint,
    let ms := finalizeProposalMetas prop realm mint
    let ix := finalizeProposalIx
    GovTxBounds cBad ms [] ix ∧ GovTxBounds cGood ms [] ix ∧
    govOk cBad pid ms [] ix = false ∧ (runGov cBad pid ms [] ix).accts = cBad.accts ∧
    govOk cGood pid ms [] ix = true

def VetoProposalAtomicFlipNV : Prop :=
  ∃ c pid vetoProp origProp realm mint other vp0 op0 vp' op' o0,
    let ms := vetoProposalMetas vetoProp origProp realm mint
    let ix := vetoProposalIx
    GovTxBounds c ms [] ix ∧
    c.accts vetoProp = some vp0 ∧ c.accts origProp = some op0 ∧
    c.accts other = some o0 ∧ other ≠ vetoProp ∧ other ≠ origProp ∧ o0.lamports ≠ 0 ∧
    (GovProposal.readBytes vp0.data).passed = 0 ∧
    ProposalPassedContract pid realm op0 ∧
    govOk c pid ms [] ix = true ∧
    (runGov c pid ms [] ix).accts vetoProp = some vp' ∧
    (runGov c pid ms [] ix).accts origProp = some op' ∧
    ProposalPassedContract pid realm vp' ∧
    ProposalVetoedContract pid realm op' ∧
    (runGov c pid ms [] ix).accts other = some o0

def VetoProposalRejectsInsufficientOrUnpassedNV : Prop :=
  ∃ cBad cGood pid vetoProp origProp realm mint,
    let ms := vetoProposalMetas vetoProp origProp realm mint
    let ix := vetoProposalIx
    GovTxBounds cBad ms [] ix ∧ GovTxBounds cGood ms [] ix ∧
    govOk cBad pid ms [] ix = false ∧ (runGov cBad pid ms [] ix).accts = cBad.accts ∧
    govOk cGood pid ms [] ix = true

def EscrowLedgerPreservedAcrossLocalOpsNV : Prop :=
  ∃ c pid realm vault escrow prop mint, ∃ (hNd : [escrow].Nodup),
    let ms := finalizeProposalMetas prop realm mint
    let ix := finalizeProposalIx
    GovTxBounds c ms [] ix ∧ LiveKeys c [vault, escrow] ∧
    (escrowLedger pid realm [escrow] hNd).Solvent vault c.accts ∧
    govOk c pid ms [] ix = true ∧
    (escrowLedger pid realm [escrow] hNd).Solvent vault (runGov c pid ms [] ix).accts

def GovernanceRejectsUnknownOpcodeNV : Prop :=
  ∃ c pid prop realm mint,
    let ms := finalizeProposalMetas prop realm mint
    let badIx := ByteArray.mk #[11]
    GovTxBounds c ms [] badIx ∧ GovTxBounds c ms [] finalizeProposalIx ∧
    govOk c pid ms [] badIx = false ∧ (runGov c pid ms [] badIx).accts = c.accts ∧
    govOk c pid ms [] finalizeProposalIx = true

def UnlockVoteCoinsRejectsUnsignedOrLockedNV : Prop :=
  ∃ c pid realm escrow owner ownerTok mint vault escAuth amt,
    let ms := unlockVoteMetas realm escrow owner ownerTok mint vault escAuth
    let ix := unlockVoteIx amt
    GovTxBounds c ms [] ix ∧ GovTxBounds c ms [owner] ix ∧ 0 < amt ∧
    govOk c pid ms [] ix = false ∧ (runGov c pid ms [] ix).accts = c.accts ∧
    govOk c pid ms [owner] ix = true

/-! ### 6. Master Audited Promise Bundle (`7` Universal Promises + `7` Paired `*NV` Witnesses) -/

@[irreducible] def AllPromises : Prop :=
  FinalizeProposalStrictMajority ∧ FinalizeProposalStrictMajorityNV ∧
  FinalizeProposalRejectsNoMajorityOrLate ∧ FinalizeProposalRejectsNoMajorityOrLateNV ∧
  VetoProposalAtomicFlip ∧ VetoProposalAtomicFlipNV ∧
  VetoProposalRejectsInsufficientOrUnpassed ∧ VetoProposalRejectsInsufficientOrUnpassedNV ∧
  EscrowLedgerPreservedAcrossLocalOps ∧ EscrowLedgerPreservedAcrossLocalOpsNV ∧
  GovernanceRejectsUnknownOpcode ∧ GovernanceRejectsUnknownOpcodeNV ∧
  UnlockVoteCoinsRejectsUnsignedOrLocked ∧ UnlockVoteCoinsRejectsUnsignedOrLockedNV

end Percolator.Governance.Audit
