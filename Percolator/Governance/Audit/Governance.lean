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

/-! ### 1. Op 5 (`FinalizeProposal`) — Exact `↔` Spec (`VerifiedHandlerEv`) -/

/-- Exact `↔` specification for Op 5 (`FinalizeProposal`) over REAL `GovernanceModule.dispatch`:
    succeeds iff proposal/realm/mint ownership, sizes, magics, bindings, `actionKind ≠ 3`,
    `passed = 0`, bounded post-vote window, and strict coin majority hold, rejects with zero
    mutation otherwise, and on success transitions `prop` to `ProposalPassedContract` (`passed := 1`)
    and leaves all other live accounts unchanged. -/
def FinalizeProposalIff : Prop :=
  ∀ c pid prop realm mint rest sg ix,
    let ms := prop :: realm :: mint :: rest
    GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 5 →
    let pA := c.acctOrEmpty prop.key
    let rA := c.acctOrEmpty realm.key
    let mA := c.acctOrEmpty mint.key
    let p0 := GovProposal.readBytes pA.data
    let r0 := GovRealm.readBytes rA.data
    let live := byteArrayReadU64 mA.data 36
    (govOk c pid ms sg ix = true ↔
      prop.isWritable = true ∧
      pA.owner = pid ∧ pA.data.size = GovProposal.size.toNat ∧ p0.magic = GOV_PROP_MAGIC ∧
      rA.owner = pid ∧ rA.data.size = GovRealm.size.toNat ∧ r0.magic = GOV_REALM_MAGIC ∧
      82 ≤ mA.data.size ∧ p0.realm = realm.key ∧ r0.mint = mint.key ∧
      p0.actionKind ≠ 3 ∧ p0.passed = 0 ∧
      p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
      c.slot.toNat < p0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
      max p0.snapshotSupply.toNat live.toNat < 2 * p0.yesVotes.toNat) ∧
    (govOk c pid ms sg ix = false → (runGov c pid ms sg ix).accts = c.accts) ∧
    (govOk c pid ms sg ix = true → pA.lamports ≠ 0 →
      (∃ p', (runGov c pid ms sg ix).accts prop.key = some p' ∧
        ProposalPassedContract pid realm.key p' ∧
        GovProposal.readBytes p'.data = { p0 with passed := 1 }) ∧
      (∀ k a, k ≠ prop.key → c.accts k = some a → a.lamports ≠ 0 →
        (runGov c pid ms sg ix).accts k = some a))

/-! ### 2. Op 10 (`VetoProposal`) — Exact `↔` Spec (`VerifiedHandlerNEv 2`) -/

/-- Exact `↔` specification for Op 10 (`VetoProposal`) over REAL `GovernanceModule.dispatch`:
    succeeds iff veto/orig proposals, realm, mint, target binding, `vpKind = 3`, `opKind ≠ 3`,
    `vpPassed = 0`, `opPassed = 1`, bounded window, and `strictVetoMajority` hold, rejects with
    zero mutation otherwise, and on success atomically flips `vetoProp` to `ProposalPassedContract`
    and `origProp` to `ProposalVetoedContract`, leaving all other live accounts unchanged. -/
def VetoProposalIff : Prop :=
  ∀ c pid vetoProp origProp realm mint rest sg ix,
    let ms := vetoProp :: origProp :: realm :: mint :: rest
    GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 10 →
    let vpA := c.acctOrEmpty vetoProp.key
    let opA := c.acctOrEmpty origProp.key
    let rA := c.acctOrEmpty realm.key
    let mA := c.acctOrEmpty mint.key
    let vp0 := GovProposal.readBytes vpA.data
    let op0 := GovProposal.readBytes opA.data
    let r0 := GovRealm.readBytes rA.data
    let live := byteArrayReadU64 mA.data 36
    (govOk c pid ms sg ix = true ↔
      vetoProp.isWritable = true ∧ origProp.isWritable = true ∧
      vpA.owner = pid ∧ vpA.data.size = GovProposal.size.toNat ∧ vp0.magic = GOV_PROP_MAGIC ∧
      opA.owner = pid ∧ opA.data.size = GovProposal.size.toNat ∧ op0.magic = GOV_PROP_MAGIC ∧
      rA.owner = pid ∧ rA.data.size = GovRealm.size.toNat ∧ r0.magic = GOV_REALM_MAGIC ∧
      82 ≤ mA.data.size ∧ vp0.realm = realm.key ∧ op0.realm = realm.key ∧
      r0.mint = mint.key ∧ vp0.targetKey = origProp.key ∧
      vp0.actionKind = 3 ∧ op0.actionKind ≠ 3 ∧ vp0.passed = 0 ∧ op0.passed = 1 ∧
      vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat < 2 ^ 64 ∧
      c.slot.toNat < vp0.votingEndSlot.toNat + r0.votingPeriodSlots.toNat ∧
      strictVetoMajority vp0.yesVotes vp0.snapshotSupply live op0.yesVotes = true) ∧
    (govOk c pid ms sg ix = false → (runGov c pid ms sg ix).accts = c.accts) ∧
    (govOk c pid ms sg ix = true → vpA.lamports ≠ 0 → opA.lamports ≠ 0 →
      (∃ vp' op',
        (runGov c pid ms sg ix).accts vetoProp.key = some vp' ∧
        (runGov c pid ms sg ix).accts origProp.key = some op' ∧
        ProposalPassedContract pid realm.key vp' ∧
        ProposalVetoedContract pid realm.key op' ∧
        GovProposal.readBytes vp'.data = { vp0 with passed := 1 } ∧
        GovProposal.readBytes op'.data = { op0 with passed := 2 }) ∧
      (∀ k a, k ≠ vetoProp.key → k ≠ origProp.key → c.accts k = some a → a.lamports ≠ 0 →
        (runGov c pid ms sg ix).accts k = some a))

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

/-! ### 4. Op 2 (`UnlockVoteCoins`) — Reject Guards & `∀` Forward Exit Liveness -/

/-- Op 2 rejects (leaving all accounts unchanged) when `owner` did not sign, `escrow.owner ≠ owner`
    (err `711`), `amount = 0`, `escrow` is still time-locked (`c.slot < escrow.unlockSlot`), or
    `escrow.amount < amount`. -/
def UnlockVoteCoinsRejectsUnsignedOrLocked : Prop :=
  ∀ c pid realm escrow owner ownerTok mint vault escAuth tok rest sg ix,
    let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
    GovTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    (owner.key ∉ sg ∨
     e0.owner ≠ owner.key ∨
     (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0) ∨
     c.slot.toNat < e0.unlockSlot.toNat ∨
     (9 ≤ ix.size ∧ e0.amount.toNat < (byteArrayReadU64 ix 1).toNat)) →
    govOk c pid ms sg ix = false ∧ (runGov c pid ms sg ix).accts = c.accts

/-- `∀` forward Op 2 (`UnlockVoteCoins`) liveness: at `c.slot ≥ escrow.unlockSlot`, owner-signed
    `UnlockVoteCoins` for any `0 < amount ≤ escrow.amount` against a funded realm vault succeeds
    on REAL `GovernanceModule.dispatch`, debits `escrow.amount` by `amount` (preserving all other
    fields), moves exactly `amount` from `vault → ownerTok`, and leaves all other live accounts
    unchanged. -/
def UnlockVoteCoinsForward : Prop :=
  ∀ c pid realm escrow owner ownerTok mint vault escAuth sg amount dec,
    let ms := unlockVoteMetas realm escrow owner ownerTok mint vault escAuth
    let ix := unlockVoteIx amount
    let rA := c.acctOrEmpty realm
    let eA := c.acctOrEmpty escrow
    let vA := c.acctOrEmpty vault
    let tA := c.acctOrEmpty ownerTok
    let r0 := GovRealm.readBytes rA.data
    let e0 := VoteEscrow.readBytes eA.data
    LocalTxSetup c ms sg ix pid → owner ∈ sg →
    rA.owner = pid → rA.data.size = GovRealm.size.toNat →
    r0.magic = GOV_REALM_MAGIC → r0.mint = mint → r0.escrowVault = vault →
    eA.owner = pid → eA.data.size = VoteEscrow.size.toNat → eA.lamports ≠ 0 →
    e0.magic = GOV_ESCROW_MAGIC → e0.realm = realm → e0.owner = owner →
    0 < amount → amount ≤ e0.amount → e0.unlockSlot ≤ c.slot →
    vA.lamports ≠ 0 → tA.lamports ≠ 0 →
    SplTransferFacts vA (c.acctOrEmpty mint) tA mint escAuth amount dec →
    pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm r0.escAuthBump) (pubkeyToBytes pid) =
      pubkeyToBytes escAuth →
    ConcreteIsOffCurvePda escAuth →
    let c' := runGov c pid ms sg ix
    govOk c pid ms sg ix = true ∧
    (∃ e', c'.accts escrow = some e' ∧
      e'.owner = pid ∧ e'.data.size = VoteEscrow.size.toNat ∧
      VoteEscrow.readBytes e'.data = { e0 with amount := e0.amount - amount }) ∧
    (c'.acctOrEmpty vault).splAmount = vA.splAmount - amount ∧
    (c'.acctOrEmpty ownerTok).splAmount = tA.splAmount + amount ∧
    (∀ k a, k ≠ escrow → k ≠ vault → k ≠ ownerTok →
      c.accts k = some a → a.lamports ≠ 0 → c'.accts k = some a)

/-! ### 5. Op 1 (`LockVoteCoins`) — Exact Escrow Credit & SPL Vault Transfer -/

/-- Any passing Op 1 (`LockVoteCoins`) on REAL `GovernanceModule.dispatch` requires voter signature
    (plus `escrow` signature when fresh), `0 < amount`, exact realm/mint/vault binding, credits
    `escrow.amount` by exact `amount` (initializing a fresh escrow or preserving owner/unlockSlot
    on an existing one), transfers exact `amount` from `voterTok → vault`, and leaves all other
    live accounts unchanged. -/
def LockVoteCoinsExactCredit : Prop :=
  ∀ c pid realm escrow voter voterTok mint vault tok rest sg ix,
    let ms := realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest
    GovTxBounds c ms sg ix →
    LiveKeys c [escrow.key, voterTok.key, vault.key] →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    govOk c pid ms sg ix = true →
    let rA := c.acctOrEmpty realm.key
    let eA := c.acctOrEmpty escrow.key
    let vtA := c.acctOrEmpty voterTok.key
    let vA := c.acctOrEmpty vault.key
    let r0 := GovRealm.readBytes rA.data
    let e0 := VoteEscrow.readBytes eA.data
    let amount := byteArrayReadU64 ix 1
    let c' := runGov c pid ms sg ix
    9 ≤ ix.size ∧ voter.key ∈ sg ∧ 0 < amount ∧
    r0.mint = mint.key ∧ r0.escrowVault = vault.key ∧
    (e0.magic = 0 → escrow.key ∈ sg) ∧
    (e0.magic ≠ 0 → e0.magic = GOV_ESCROW_MAGIC ∧ e0.realm = realm.key ∧ e0.owner = voter.key) ∧
    (eA.lamports ≠ 0 →
      ∃ e', c'.accts escrow.key = some e' ∧
        e'.owner = pid ∧ e'.data.size = VoteEscrow.size.toNat ∧
        (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
        (VoteEscrow.readBytes e'.data).realm = realm.key ∧
        (VoteEscrow.readBytes e'.data).owner = voter.key ∧
        (VoteEscrow.readBytes e'.data).unlockSlot = (if e0.magic = 0 then 0 else e0.unlockSlot) ∧
        (VoteEscrow.readBytes e'.data).amount.toNat =
          (if e0.magic = 0 then 0 else e0.amount.toNat) + amount.toNat) ∧
    amount.toNat ≤ vtA.splAmount.toNat ∧
    vA.splAmount.toNat + amount.toNat < 2 ^ 64 ∧
    (∀ vt', c'.accts voterTok.key = some vt' → vt'.splAmount = vtA.splAmount - amount) ∧
    (vtA.splIsNative = 0 → vtA.lamports ≠ 0 →
      (c'.acctOrEmpty voterTok.key).splAmount = vtA.splAmount - amount) ∧
    (vA.lamports ≠ 0 → (c'.acctOrEmpty vault.key).splAmount = vA.splAmount + amount) ∧
    (∀ k a, k ≠ escrow.key → k ≠ voterTok.key → k ≠ vault.key →
      c.accts k = some a → a.lamports ≠ 0 → c'.accts k = some a)

/-! ### 6. Paired 1-to-1 Outer-Existential Non-Vacuity Witnesses (`*NV`) -/

def FinalizeProposalIffNV : Prop :=
  ∃ cBad cGood pid prop realm mint other p0 p' o0,
    let ms := finalizeProposalMetas prop realm mint
    let ix := finalizeProposalIx
    GovTxBounds cBad ms [] ix ∧ GovTxBounds cGood ms [] ix ∧
    cGood.accts prop = some p0 ∧ cGood.accts other = some o0 ∧
    other ≠ prop ∧ o0.lamports ≠ 0 ∧ (GovProposal.readBytes p0.data).passed = 0 ∧
    govOk cBad pid ms [] ix = false ∧ (runGov cBad pid ms [] ix).accts = cBad.accts ∧
    govOk cGood pid ms [] ix = true ∧
    (runGov cGood pid ms [] ix).accts prop = some p' ∧
    ProposalPassedContract pid realm p' ∧
    (runGov cGood pid ms [] ix).accts other = some o0

def VetoProposalIffNV : Prop :=
  ∃ cBad cGood pid vetoProp origProp realm mint other vp0 op0 vp' op' o0,
    let ms := vetoProposalMetas vetoProp origProp realm mint
    let ix := vetoProposalIx
    GovTxBounds cBad ms [] ix ∧ GovTxBounds cGood ms [] ix ∧
    cGood.accts vetoProp = some vp0 ∧ cGood.accts origProp = some op0 ∧
    cGood.accts other = some o0 ∧ other ≠ vetoProp ∧ other ≠ origProp ∧ o0.lamports ≠ 0 ∧
    (GovProposal.readBytes vp0.data).passed = 0 ∧ ProposalPassedContract pid realm op0 ∧
    govOk cBad pid ms [] ix = false ∧ (runGov cBad pid ms [] ix).accts = cBad.accts ∧
    govOk cGood pid ms [] ix = true ∧
    (runGov cGood pid ms [] ix).accts vetoProp = some vp' ∧
    (runGov cGood pid ms [] ix).accts origProp = some op' ∧
    ProposalPassedContract pid realm vp' ∧ ProposalVetoedContract pid realm op' ∧
    (runGov cGood pid ms [] ix).accts other = some o0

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
  ∃ c pid realm escrow owner wrongOwner ownerTok mint vault escAuth amt,
    let ms := unlockVoteMetas realm escrow owner ownerTok mint vault escAuth
    let msBad := unlockVoteMetas realm escrow wrongOwner ownerTok mint vault escAuth
    let ix := unlockVoteIx amt
    GovTxBounds c ms [] ix ∧ GovTxBounds c msBad [wrongOwner] ix ∧ GovTxBounds c ms [owner] ix ∧
    0 < amt ∧
    govOk c pid ms [] ix = false ∧ (runGov c pid ms [] ix).accts = c.accts ∧
    govOk c pid msBad [wrongOwner] ix = false ∧ (runGov c pid msBad [wrongOwner] ix).accts = c.accts ∧
    govOk c pid ms [owner] ix = true

def UnlockVoteCoinsForwardNV : Prop :=
  ∃ c pid realm escrow owner ownerTok mint vault escAuth amt e',
    let ms := unlockVoteMetas realm escrow owner ownerTok mint vault escAuth
    let ix := unlockVoteIx amt
    let c' := runGov c pid ms [owner] ix
    GovTxBounds c ms [owner] ix ∧ 0 < amt ∧
    govOk c pid ms [owner] ix = true ∧
    c'.accts escrow = some e' ∧
    (VoteEscrow.readBytes e'.data).amount =
      (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).amount - amt ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amt ∧
    (c'.acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amt

def LockVoteCoinsExactCreditNV : Prop :=
  ∃ c pid realm escrow voter voterTok mint vault amt e',
    let ms := lockVoteMetas realm escrow voter voterTok mint vault
    let ix := lockVoteIx amt
    let c' := runGov c pid ms [voter] ix
    GovTxBounds c ms [voter] ix ∧ 0 < amt ∧
    govOk c pid ms [voter] ix = true ∧
    c'.accts escrow = some e' ∧
    (VoteEscrow.readBytes e'.data).amount.toNat =
      (VoteEscrow.readBytes (c.acctOrEmpty escrow).data).amount.toNat + amt.toNat ∧
    (c'.acctOrEmpty voterTok).splAmount = (c.acctOrEmpty voterTok).splAmount - amt ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount + amt

/-! ### 7. Master Audited Promise Bundle (`7` Universal Promises + `7` Paired `*NV` Witnesses) -/

@[irreducible] def AllPromises : Prop :=
  FinalizeProposalIff ∧ FinalizeProposalIffNV ∧
  VetoProposalIff ∧ VetoProposalIffNV ∧
  EscrowLedgerPreservedAcrossLocalOps ∧ EscrowLedgerPreservedAcrossLocalOpsNV ∧
  GovernanceRejectsUnknownOpcode ∧ GovernanceRejectsUnknownOpcodeNV ∧
  UnlockVoteCoinsRejectsUnsignedOrLocked ∧ UnlockVoteCoinsRejectsUnsignedOrLockedNV ∧
  UnlockVoteCoinsForward ∧ UnlockVoteCoinsForwardNV ∧
  LockVoteCoinsExactCredit ∧ LockVoteCoinsExactCreditNV

end Percolator.Governance.Audit
