import Percolator.Insurance.Audit.InsuranceCancel
import Percolator.Insurance.Proofs.RecordRun
set_option autoImplicit false
/-! An old-style call (`insCpiOkL`, `runInsCpiL`) as an `Attempt`. -/
namespace Percolator.Insurance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.InsuranceModule
open Percolator.Insurance.Proofs Percolator.Insurance.Proofs.RecordRun
open Percolator.Insurance.Audit (insCpiOkL runInsCpiL)
variable {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {op : UInt8} {n : Nat}

abbrev asCall (n : Nat) (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) :
    Attempt InsuranceModule.dispatch op n where
  c := c
  pid := pid
  sg := sg
  ix := ix
  metas := ms
  cpi := cpi
  linked := linked
  returns := (DepositRun.start c ms sg ix pid cpi linked).cpiReturnDataHandler
  enough := enough
  fits := bounds
  opcode := opcode
  policy := policy
  unlinked := unlinked

theorem ok_iff (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked) :
    (asCall n bounds enough opcode policy unlinked).ok ↔ insCpiOkL c pid ms sg ix cpi linked = true := by
  change (∃ post, dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) = .ok () post) ↔
    LeanSVM.Verify.HandlerContract.Contract.succeeded
      (dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked)) = true
  cases dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
  | ok u s => exact ⟨fun _ => rfl, fun _ => ⟨s, rfl⟩⟩
  | err e s => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h Bool.false_ne_true⟩

/-- The old chain after the call, compared with `committed`: an account of it was committed, and a committed one with
lamports is in it. -/
theorem old_after (bounds : AgaveTxBounds c ms sg ix) (enough : n ≤ ms.length)
    (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) (policy : CpiPolicyNested pid cpi) (unlinked : PinnedUnlinked linked)
    (ok : (asCall n bounds enough opcode policy unlinked).ok) (k : Pubkey) :
    let d := asCall n bounds enough opcode policy unlinked
    let old := runInsCpiL c pid ms sg ix cpi linked
    (∀ a, old.accts k = some a → d.committed.accts k = some a ∧ (a.lamports ≠ 0 ∨ c.accts k = some a)) ∧
    ((d.committed.acctOrEmpty k).lamports ≠ 0 → old.accts k = some (d.committed.acctOrEmpty k)) := by
  obtain ⟨post, run⟩ := ok
  have run' : dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) = .ok () post := run
  have here : (asCall n bounds enough opcode policy unlinked).committed = commitIx c ms sg post := by
    unfold Attempt.committed
    rw [run]
  have there : runInsCpiL c pid ms sg ix cpi linked = commitTx c ms sg post := by
    change (match dispatch ACC_MEM_LO (DepositRun.start c ms sg ix pid cpi linked) with
      | .ok () s => commitTx c ms sg s
      | .err _ _ => c) = _
    rw [run']
  dsimp only
  rw [here, there]
  refine ⟨fun a get => commitIx_of_commitTx get, fun live => ?_⟩
  cases get : (commitIx c ms sg post).accts k with
  | none => simp [Chain.acctOrEmpty, get] at live
  | some a =>
    simp only [Chain.acctOrEmpty, get] at live ⊢
    exact commitTx_of_commitIx live get
end Percolator.Insurance.Audit
