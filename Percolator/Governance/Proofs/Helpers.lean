import Percolator.Governance.Audit.Governance
import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.DslLedger
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.Helpers

How `dispatch` picks a handler, and what a serialized transaction gives the older proofs.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslLedger
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

theorem strictPrefix {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (h : GovTxBounds c ms sg ix) :
    StrictInput.Prefix n c ms sg ix pid :=
  ⟨h.1, by
    rw [List.map_take]
    exact h.2.take⟩

theorem numAccounts_sPre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) :
    Input.numAccounts ACC_MEM_LO (canonical hB pid).sPre =
      .ok (UInt64.ofNat ms.length) (canonical hB pid).sPre := by
  have hP := (TxForward.fwd_parseIxOnly (canonical hB pid)).run
  unfold Input.parseIxOnly at hP
  obtain ⟨num, s1, hNum, hRest⟩ := (bind_ok_iff _ _ _ _ _).mp hP
  have hNumEq : Input.numAccounts ACC_MEM_LO (canonical hB pid).sPre =
      .ok ((canonical hB pid).sPre.readU64 ACC_MEM_LO) (canonical hB pid).sPre := rfl
  rw [hNumEq] at hNum
  cases hNum
  obtain ⟨_, _, _, hRest2⟩ := (bind_ok_iff _ _ _ _ _).mp hRest
  obtain ⟨_, _, _, hRest3⟩ := (bind_ok_iff _ _ _ _ _).mp hRest2
  dsimp only [Pure.pure, SolanaM.pure] at hRest3
  have hEq : (canonical hB pid).sPre.readU64 ACC_MEM_LO = UInt64.ofNat ms.length :=
    congrArg (fun t => t.1) (SvmStep.ok.inj hRest3).1
  rw [hNumEq, hEq]

theorem dispatch_eq_of_tag {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) :
    let b := canonical hB pid
    GovernanceModule.dispatch ACC_MEM_LO b.sPre =
      let op := byteArrayRead ix 0
      (if op == 0 then handleInitGovRealm ACC_MEM_LO
       else if op == 1 then handleLockVoteCoins ACC_MEM_LO
       else if op == 2 then handleUnlockVoteCoins ACC_MEM_LO
       else if op == 3 then handleCreateProposal ACC_MEM_LO
       else if op == 4 then handleCastVote ACC_MEM_LO
       else if op == 5 then handleFinalizeProposal ACC_MEM_LO
       else if op == 6 then handleAllocVoteRecord ACC_MEM_LO
       else if op == 7 then handleCloseVoteEscrow ACC_MEM_LO
       else if op == 8 then handleCloseVoteRecord ACC_MEM_LO
       else if op == 9 then handleCloseProposal ACC_MEM_LO
       else if op == 10 then handleVetoProposal ACC_MEM_LO
       else SolanaM.fail GErr.badOp) b.sPre := by
  intro b
  have hParse := (TxForward.fwd_parseIxOnly b).run
  have hLen : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
  have hGe : decide ((TxBuilderAuto.ixSlice b).len ≥ 1) = true := by
    rw [decide_eq_true_eq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [hLen]
      exact hPos)
  have hByte : loadU8 (TxBuilderAuto.ixSlice b).ptr 0 b.sPre = .ok (byteArrayRead ix 0) b.sPre := by
    have h0 := TxBuilderAuto.readIxByte b 0 hPos
    change SvmStep.ok (b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0)) b.sPre = _
    have h0' : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 := h0
    rw [h0']
  simp only [GovernanceModule.dispatch, DslEvent.verifiedBody, Bind.bind, SolanaM.bind, SolanaM.pure,
    hParse, SolanaM.require, hGe,
    ↓reduceIte, hByte]

theorem acct_size_lt_pow64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) {m : TxAccMeta} (hm : m ∈ ms) :
    (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
  have h := hB.2.1 m hm
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
