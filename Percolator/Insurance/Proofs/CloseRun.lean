import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerCloses
import Percolator.Insurance.Impl.CloseDsl
import Percolator.Insurance.Proofs.Records

/-!
# Percolator.Insurance.Proofs.CloseRun

Op 3 `CloseReceipt`: what the declared handler does on every start of a transaction, as a contract over the accounts.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.CloseRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem closeReceiptEntry_eq : closeReceiptEntry = CheckedDispatch.exactly 2
    (Handler.entry closeReceipt LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument := rfl

theorem close_safe (now : UInt64) : (emptyReceipt now).toUpdateN.Safe := by
  refine (emptyReceipt now).toVerifiedHandlerN.safe (tSpecs := fun _ => Receipt.account { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem close_bounded (now : UInt64) : (emptyReceipt now).toUpdateN.Bounded := by
  refine (emptyReceipt now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [emptyReceipt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 136 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct CloseReceipt.receipt).data.size = 136 :=
      (sat _ (List.Mem.head _)).exactSize 136 rfl
    simp only [emptyReceipt]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseReceipt.receipt).data.size).toNat
      rw [held]
      decide

/-- The checks of Op 3 and the close, in the sense of `Query.Close`. `apart` are the pairs of accounts that must
    differ: the entry already refuses an account that is named twice. -/
def asClose (apart : List (Fin 2 × Fin 2)) : Query.Close (Fin 2) 1 Unit Unit where
  target := CloseReceipt.receipt
  dest := CloseReceipt.owner
  read := guardedRead (emptyReceipt 0).specs (emptyReceipt 0).errAlias apart (emptyReceipt 0).read
  compute := fun _ _ => return ()
  event := fun _ slot _ _ => ⟨EVT_INS_CLOSE, slot, 0, 0, 0⟩

/-- Op 3 as a close of two different accounts. -/
abbrev closedAs : Query.Close (Fin 2) 1 Unit Unit := asClose [(CloseReceipt.receipt, CloseReceipt.owner)]

/-- The owner of the receipt and its shares, as the handler reads them. -/
theorem read_iff {x : Query.Inputs (Fin 2)} : (emptyReceipt 0).read.eval x = .ok () ↔
    byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.shares.toNat = 0 := by
  svm_query_ok [emptyReceipt, Receipt.q.shares]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, h2⟩

theorem closed_bounded : closedAs.Bounded := fun x long =>
  guardedRead_bounded _ _ _ _ (fun p hp => by
    simp only [emptyReceipt, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 136 by decide⟩
    · exact ⟨trivial, trivial⟩) (fun x _ sat _ => by
    have held : UInt64.ofNat (x.acct CloseReceipt.receipt).data.size = 136 :=
      (sat _ (List.Mem.head _)).exactSize 136 rfl
    simp only [emptyReceipt]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseReceipt.receipt).data.size).toNat
      rw [held]
      decide) x long

/-- When the close goes through. -/
theorem closed_eval {x : Query.Inputs (Fin 2)} {slot : UInt64} : closedAs.eval x slot = .ok () ↔
    1 ≤ x.ix.size ∧ (x.acct 1).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64 ∧
      (∀ p ∈ (emptyReceipt 0).specs, p.2.Sat x p.1) ∧ x.key 0 ≠ x.key 1 ∧
      byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.shares.toNat = 0 := by
  refine (Query.Close.eval_ok ..).trans ⟨?_, ?_⟩
  · rintro ⟨long, room, _, read, _⟩
    obtain ⟨sat, apart, read⟩ := (guardedRead_eval_ok_iff ..).mp read
    exact ⟨long, room, sat, apart _ (.head _), read_iff.mp read⟩
  · rintro ⟨long, room, sat, apart, read⟩
    refine ⟨long, room, (), (guardedRead_eval_ok_iff ..).mpr ⟨sat, fun p member => ?_, read_iff.mpr read⟩, (), rfl⟩
    cases List.mem_singleton.mp member
    exact apart

theorem closed_safe : closedAs.Safe := by
  intro x slot ok
  obtain ⟨_, _, sat, apart, _⟩ := closed_eval.mp ok
  have receipt := sat _ (.head _)
  exact ⟨apart, receipt.writable rfl, (sat _ (.tail _ (.head _))).writable rfl, receipt.owner⟩

/-- With the accounts that follow or without them, the handler runs as that close. -/
theorem run_eq (now slot : UInt64) (p : Cursor (Fin 2)) (rest : Trailing) :
    (closeReceipt now).run (pure slot) { p with rest := rest } = (asClose []).run (pure slot) p := by
  have read : (emptyReceipt now).toUpdateN.read.run { p with rest := rest } = (asClose []).read.run p := rfl
  unfold Handler.run Query.Close.run Query.Close.tail
  change (SolanaM.require _ _ >>= fun _ => (emptyReceipt now).toUpdateN.read.run { p with rest := rest } >>= _) = _
  rw [read]
  simp only [closeReceipt, Handler.closes, Handler.closeTo, emitTargets, emptyReceipt, asClose, bind_assoc, pure_bind]
  rfl

/-- Reading the clock first, or after the checks, makes no difference to a run that succeeds, and two accounts that
    differ need no check. -/
theorem runs_as {x : Query.Inputs (Fin 2)} {p : Cursor (Fin 2)} {s w t : SvmState} {clock : SolanaM UInt64}
    {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size) (apart : x.key 0 ≠ x.key 1)
    (before : 1 ≤ x.ix.size → Decodes 1 x p s) (later : 1 ≤ x.ix.size → Decodes 1 x p w)
    (time : clock s = .ok slot w) :
    (asClose []).run (pure slot) p w = .ok () t ↔ closedAs.run clock p s = .ok () t := by
  have enough : decide (p.ix.len ≥ 1) = true ↔ 1 ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
    rfl
  unfold Query.Close.run
  by_cases h : 1 ≤ x.ix.size
  · have same : (asClose []).read.eval x = .ok () ↔ closedAs.read.eval x = .ok () := by
      refine (guardedRead_eval_ok_iff ..).trans (Iff.trans ?_ (guardedRead_eval_ok_iff ..).symm)
      refine and_congr_right fun _ => and_congr_left fun _ => iff_of_true nofun fun p member => ?_
      cases List.mem_singleton.mp member
      exact apart
    have plain : (asClose []).read.bounded x := close_bounded 0 x h
    simp only [SolanaM.require, enough.mpr h, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      (asClose []).read.valid (later h) plain, closedAs.read.valid (before h) (closed_bounded x h)]
    cases one : (asClose []).read.eval x with
    | error =>
      cases two : closedAs.read.eval x with
      | error =>
        simp only [result]
        exact iff_of_false nofun nofun
      | ok => cases one.symm.trans (same.mpr two)
    | ok =>
      rw [same.mp one]
      simp only [result, time]
      exact Iff.rfl
  · simp only [SolanaM.require, mt enough.mp h, Bind.bind, SolanaM.bind]
    exact iff_of_false nofun nofun

end Percolator.Insurance.Proofs.CloseRun
