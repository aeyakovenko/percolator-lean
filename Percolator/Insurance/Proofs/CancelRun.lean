import LeanSVM.Verify.TransactionStepFacts
import LeanSVM.Verify.ExactAccounts
import Percolator.Insurance.Impl.CancelDsl
import Percolator.Insurance.Proofs.Records
import Percolator.Insurance.Audit.InsuranceCancel

/-!
# Percolator.Insurance.Proofs.CancelRun

Op 5 `CancelWithdraw`: what a successful run of the declared handler saw and wrote.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CancelRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem cancelEntry_eq : cancelEntry =
    CheckedDispatch.exactly 2 (cancel.entry LeanSVM.getClockSlot PErr.aliasedAccounts) :=
  funext fun input => congrFun (congrArg (CheckedDispatch.exactly 2)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem cancel_bounded : cancel.toUpdateEv.Bounded := by
  refine cancel.bounded (by decide) fun x _ sat _ => ?_
  have size := UInt64.le_iff_toNat_le.mp ((sat _ (.head _)).minSize (by decide))
  change cancel.read.bounded x
  svm_query_bounds [cancel]
  all_goals
    refine Nat.le_trans ?_ size
    decide

theorem cancel_safe : cancel.toUpdateEv.Safe := by
  refine cancel.safe (.head _) rfl rfl fun _ _ _ _ _ _ _ _ _ => ?_
  exact Rec.Receipt.set_fits _ _ (by decide)

/-- The five words that a cancellation writes. -/
abbrev cancelWords (slot : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, 0), (InsRecOff.withdrawRequestSlot, 0), (InsRecOff.withdrawUnlockSlot, 0),
    (InsRecOff.exitCapPayout, 0), (InsRecOff.startSlot, slot)]

theorem read_iff {x : Query.Inputs (Fin 2)} : cancel.read.eval x = .ok () ↔
    byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 := by
  svm_query_ok [cancel, Rec.Receipt.q.pendingWithdrawShares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, bne_iff_ne.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, bne_iff_ne.mpr h2⟩

theorem did (bounds : AgaveTxBounds c ms sg ix) (ran : Ran cancelEntry c ms sg ix pid c') :
    ms.length = 2 ∧ ∃ x : Query.Inputs (Fin 2), Saw x c ms sg ix pid ∧ (∀ p ∈ cancel.specs, p.2.Sat x p.1) ∧
      byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 ∧
      Wrote c c' pid [(x.key 0, cancelWords c.slot)] := by
  obtain ⟨st, post, same, stack, now, run, after⟩ := ran
  rw [cancelEntry_eq] at run
  obtain ⟨two, run⟩ := CheckedDispatch.exactly_ok bounds same run
  obtain ⟨x, _, _, saw, sat, read, _, wrote⟩ :=
    cancel.did cancel_safe cancel_bounded bounds ⟨st, post, same, stack, now, run, after⟩
  exact ⟨two, x, saw, sat, (read_iff.mp read).1, (read_iff.mp read).2, wrote⟩

end Percolator.Insurance.Proofs.CancelRun
