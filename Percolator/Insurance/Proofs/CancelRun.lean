import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import Percolator.Insurance.Impl.CancelDsl
import Percolator.Insurance.Proofs.RecordRun
import Percolator.Insurance.Proofs.Records
import Percolator.Insurance.Audit.InsuranceCancel

/-!
# Percolator.Insurance.Proofs.CancelRun

Op 5 `CancelWithdraw`: what a successful run of the declared handler saw and wrote.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CancelRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslMultiWrite Percolator.Insurance.Proofs.RecordRun
open LeanSVM.Verify.ConstructiveChainAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem cancelEntry_eq : cancelEntry = CheckedDispatch.exactly 2
    (Handler.entry cancel LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 2 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem cancel_bounded (now : UInt64) : (cancel now).toUpdateN.Bounded := by
  refine (cancel now).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (cancel 0).specs, p.2.WellFormed by decide) fun x _ sat _ => ?_
  have size := UInt64.le_iff_toNat_le.mp ((sat _ (.head _)).minSize (by decide))
  change (cancel now).read.bounded x
  svm_query_bounds [cancel]
  all_goals
    refine Nat.le_trans ?_ size
    decide

theorem cancel_safe (now : UInt64) : (cancel now).toUpdateN.Safe :=
  Rec.Receipt.one_safe _ rfl (.head _) fun _ _ _ _ => Rec.Receipt.set_fits _ _ (by decide)

/-- The five words that a cancellation writes. -/
abbrev cancelWords (slot : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, 0), (InsRecOff.withdrawRequestSlot, 0), (InsRecOff.withdrawUnlockSlot, 0),
    (InsRecOff.exitCapPayout, 0), (InsRecOff.startSlot, slot)]

theorem read_iff {x : Query.Inputs (Fin 2)} : (cancel 0).read.eval x = .ok () ↔
    byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 := by
  svm_query_ok [cancel, Rec.Receipt.q.pendingWithdrawShares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, bne_iff_ne.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, bne_iff_ne.mpr h2⟩

theorem did (bounds : AgaveTxBounds c ms sg ix) (ran : Began cancelEntry c ms sg ix pid c') :
    ms.length = 2 ∧ ∃ x : Query.Inputs (Fin 2), Saw x c ms sg ix pid ∧ (∀ p ∈ (cancel 0).specs, p.2.Sat x p.1) ∧
      byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 ∧
      Wrote c c' pid [(x.key 0, cancelWords c.slot)] := by
  obtain ⟨st, post, same, stack, now, silent, run, rfl⟩ := ran
  rw [cancelEntry_eq] at run
  obtain ⟨two, run⟩ := CheckedDispatch.exactly_ok bounds same run
  obtain ⟨_, _, _, _, saw, sat, read, _, _, wrote⟩ :=
    Handler.ran_no_call cancel (cancel_safe _) (cancel_bounded _) (fun _ _ _ => rfl) bounds same stack now silent run
  exact ⟨two, _, saw, sat, (read_iff.mp read).1, (read_iff.mp read).2, wrote⟩

end Percolator.Insurance.Proofs.CancelRun
