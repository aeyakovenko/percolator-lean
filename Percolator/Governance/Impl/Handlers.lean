import Percolator.Governance.Impl.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Governance.Impl.Handlers

`DslLedger` escrow reserve model, cross-program read-only consumer contract, and canonical
instruction/meta builders for `Percolator.GovernanceModule`.
Zero transitive imports of `Percolator.Core` or `Percolator.Verify`.
-/
namespace Percolator.Governance.Impl

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.DslEvent
open Percolator.GovernanceModule

/-! ### 1. `DslLedger` Escrow Liability Model & Cross-Program Consumer Contract -/

/-- Per-account escrow liability contribution for a realm: `VoteEscrow.amount` if the account is
    a live `pid`-owned `VoteEscrow` of `realm`, else `0`. -/
def escrowContrib (pid realm : Pubkey) (_k : Pubkey) (oa : Option ChainAcct) : Nat :=
  match oa with
  | none => 0
  | some a =>
    if a.owner == pid && a.data.size == VoteEscrow.size.toNat then
      let e := VoteEscrow.readBytes a.data
      if e.magic == GOV_ESCROW_MAGIC && e.realm == realm then e.amount.toNat else 0
    else 0

/-- Footprint-framed `DslLedger.LedgerSpec` summing `VoteEscrow.amount` across a finite list
    of distinct account keys `ks` for a given `(pid, realm)`. -/
def escrowLedger (pid realm : Pubkey) (ks : List Pubkey) (hNd : ks.Nodup) : LedgerSpec where
  keys    := ks
  nodup   := hNd
  contrib := escrowContrib pid realm

/-- Clean 1-line cross-program consumer contract (e.g., for read-only `IncentivesModule` reads
    without importing `Percolator.Core` or `IncentivesModule`): a proposal is active-passed iff
    owned by `pid`, exact `GovProposal.size`, `GOV_PROP_MAGIC`, matching `realm`, and `passed = 1`. -/
def ProposalPassedContract (pid realm : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = GovProposal.size.toNat ∧
  let p := GovProposal.readBytes a.data
  p.magic = GOV_PROP_MAGIC ∧ p.realm = realm ∧ p.passed = 1

/-- Clean 1-line vetoed proposal status predicate for downstream consumers. -/
def ProposalVetoedContract (pid realm : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = pid ∧ a.data.size = GovProposal.size.toNat ∧
  let p := GovProposal.readBytes a.data
  p.magic = GOV_PROP_MAGIC ∧ p.realm = realm ∧ p.passed = 2

/-! ### 2. Canonical Account-Meta & Instruction-Data Builders -/

def initRealmMetas (realm mint vault authority : Pubkey) : List TxAccMeta :=
  [⟨realm, true⟩, ⟨mint, false⟩, ⟨vault, false⟩, ⟨authority, false⟩]

def initRealmIx (period : UInt64) : ByteArray :=
  ByteArray.mk (#[(0 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes period)

def lockVoteMetas (realm escrow voter voterTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨voter, false⟩, ⟨voterTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩]

def lockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(1 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes amount)

def unlockVoteMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨escAuth, false⟩, ⟨tokProg, false⟩]

def unlockVoteIx (amount : UInt64) : ByteArray :=
  ByteArray.mk (#[(2 : UInt8)] ++ LeanSVM.Svm.WitnessKit.u64ToLeBytes amount)

def createProposalMetas (realm prop mint : Pubkey) : List TxAccMeta :=
  [⟨realm, true⟩, ⟨prop, true⟩, ⟨mint, false⟩]

def createProposalIx (actionKind targetKind : UInt8) (newValue : UInt64)
    (targetKey receiptProg : Pubkey) : ByteArray :=
  ByteArray.mk (#[(3 : UInt8), actionKind, targetKind] ++
    LeanSVM.Svm.WitnessKit.u64ToLeBytes newValue ++
    LeanSVM.Svm.WitnessKit.pubkeyToBytes targetKey ++
    LeanSVM.Svm.WitnessKit.pubkeyToBytes receiptProg)

def castVoteMetas (prop escrow voteRec voter : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨escrow, true⟩, ⟨voteRec, true⟩, ⟨voter, false⟩]

def castVoteIx : ByteArray := ByteArray.mk #[4]

def finalizeProposalMetas (prop realm mint : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def finalizeProposalIx : ByteArray := ByteArray.mk #[5]

def closeVoteEscrowMetas (escrow owner : Pubkey) : List TxAccMeta :=
  [⟨escrow, true⟩, ⟨owner, true⟩]

def closeVoteEscrowIx : ByteArray := ByteArray.mk #[7]

def closeProposalMetas (prop realm dest : Pubkey) : List TxAccMeta :=
  [⟨prop, true⟩, ⟨realm, false⟩, ⟨dest, true⟩]

def closeProposalIx : ByteArray := ByteArray.mk #[9]

def vetoProposalMetas (vetoProp origProp realm mint : Pubkey) : List TxAccMeta :=
  [⟨vetoProp, true⟩, ⟨origProp, true⟩, ⟨realm, false⟩, ⟨mint, false⟩]

def vetoProposalIx : ByteArray := ByteArray.mk #[10]

end Percolator.Governance.Impl
