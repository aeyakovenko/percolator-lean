import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.PromiseSyntax

/-! # Facts about declared handlers that the matchers' proofs share -/
set_option autoImplicit false

namespace Percolator.Declared
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBranch LeanSVM.Verify.HandlerContract

theorem bind_bounded {ι : Type} {l : Nat} {α β : Type} (q : Query ι l α) (f : α → Query ι l β) (x : Inputs ι)
    (first : q.bounded x) (rest : ∀ v, q.eval x = .ok v → (f v).bounded x) : (q >>= f).bounded x :=
  ⟨first, rest⟩

theorem apply_data (fs : Contract.Words) (db : AccountDb) (k : Pubkey) (a : ChainAcct) (h : db k = a) :
    ((Contract.words k fs).apply db k).data = DslLifecycle.applyWordsBytes a.data fs := by
  induction fs generalizing db a with
  | nil => exact congrArg ChainAcct.data h
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    refine (ih _ { a with data := patch a.data off.toNat (u64ToLeBytes v) } ?_).trans rfl
    simp [Contract.apply, h]

theorem afterWrites_data (a : ChainAcct) (fs : Contract.Words) :
    afterWrites a fs = DslLifecycle.applyWordsBytes a.data fs :=
  apply_data fs _ _ a rfl

/-- A successful call brought the data that the handler asks for. -/
theorem long_of_ok {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n k : Nat} {len : UInt64} {α β : Type}
    (d : Attempt entryPoint op n) (h : UInt64 → Handler k (Fin n) len α β) {rows : CheckedDispatch.OpcodeRows}
    {bad dupErr tooMany : UInt64} (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
    (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
    (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded) (ok : d.ok)
    (fits : n < 2 ^ 64) (unique : (rows.map Prod.fst).Nodup) : len.toNat ≤ d.ix.size := by
  have ran := d.row table member ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran fits
  obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, run, -, -⟩ := ran
  obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from h safe bound d.fits same stack now none run fits
  exact long

/-! ### After a call, and over a history -/

/-- An account that has lamports after the call holds the same right after the instruction. -/
theorem committed_after {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}
    (d : Attempt entry op n) (ok : d.ok) (k : Pubkey)
    (stays : (d.after.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  rw [d.after_eq ok] at stays ⊢
  cases get : d.committed.accts k with
  | none => simp [Chain.acctOrEmpty, removeEmptied, get] at stays
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · refine absurd ?_ stays
      have : (removeEmptied d.c d.committed).accts k = none := by
        simp only [removeEmptied, get]; exact ite_eq_left gone
      simp [Chain.acctOrEmpty, this]
    · have : (removeEmptied d.c d.committed).accts k = some a := by
        simp only [removeEmptied, get]; exact ite_eq_right gone
      simp only [Chain.acctOrEmpty, this, get]

/-- A call that changes only the data of its account `i` either is about `k`, or leaves `k` as it was. -/
theorem on_key {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}
    (d : Attempt entry op n) (ok : d.ok) (i : Fin n) (k : Pubkey)
    (data : (d.account i (R := ByteArray) id).OnlyDataChanges) (only : d.OnlyChanges [d.key i]) :
    (k ≠ d.key i ∧ d.committed.acctOrEmpty k = d.c.acctOrEmpty k) ∨
    (k = d.key i ∧ d.committed.acctOrEmpty k =
      { d.c.acctOrEmpty k with data := (d.account i (R := ByteArray) id).new.data } ∧
      (d.account i (R := ByteArray) id).old.data = (d.c.acctOrEmpty k).data) := by
  by_cases same : k = d.key i
  · refine .inr ⟨same, ?_, same ▸ rfl⟩
    obtain ⟨live, new, -⟩ := data
    change d.after.acctOrEmpty (d.key i) = { d.c.acctOrEmpty (d.key i) with
      data := (d.after.acctOrEmpty (d.key i)).data } at new
    have stays : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by rw [new]; exact live
    rw [same, ← committed_after d ok _ stays]
    exact new
  · exact .inl ⟨same, only k (by simpa using same)⟩

/-- What holds, and is kept by each step, holds at the end of a history if empty accounts and time do not matter. -/
theorem along {R : Chain → TxEntry → Chain → Prop} (I : Chain → Prop)
    (step : ∀ c e c', R c e c' → I c → I c') (reap : ∀ c, I c → I (reapZeroLamportAccounts c))
    (time : ∀ c c' : Chain, c'.accts = c.accts → I c → I c') {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath R c es c') : I c → I c' := by
  induction path with
  | nil => exact id
  | entry first _ ih => exact fun holds => ih (step _ _ _ first holds)
  | reap _ ih => exact fun holds => ih (reap _ holds)
  | time _ same _ ih => exact fun holds => ih (time _ _ same holds)

/-- Removing empty accounts does not touch an account with lamports. -/
theorem reap_live (c : Chain) (k : Pubkey) (live : (c.acctOrEmpty k).lamports ≠ 0) :
    (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty at live ⊢
  unfold reapZeroLamportAccounts
  dsimp only
  cases get : c.accts k with
  | none => rfl
  | some a =>
    rw [get] at live
    have stays : (a.lamports == 0) = false := beq_eq_false_iff_ne.mpr live
    simp only [stays, Bool.false_eq_true, ↓reduceIte]

/-- `along` for a fact about the data of the record `k`. -/
theorem along_record {R : Chain → TxEntry → Chain → Prop} {size marker} (pid k : Pubkey) (Q : ByteArray → Prop)
    (step : ∀ c e c', R c e c' → IsRecord (c.acctOrEmpty k) pid size marker → Q (c.acctOrEmpty k).data →
      IsRecord (c'.acctOrEmpty k) pid size marker ∧ Q (c'.acctOrEmpty k).data)
    {c c' : Chain} {es : List TxEntry} (path : HistoryPath R c es c')
    (record : IsRecord (c.acctOrEmpty k) pid size marker) (holds : Q (c.acctOrEmpty k).data) :
    IsRecord (c'.acctOrEmpty k) pid size marker ∧ Q (c'.acctOrEmpty k).data := by
  refine along (fun c => IsRecord (c.acctOrEmpty k) pid size marker ∧ Q (c.acctOrEmpty k).data)
    (fun c e c' r h => step c e c' r h.1 h.2) (fun c h => ?_) (fun c c' same h => ?_) path ⟨record, holds⟩
  · rw [reap_live c k h.1.1]
    exact h
  · have : c'.acctOrEmpty k = c.acctOrEmpty k := by unfold Chain.acctOrEmpty; rw [same]
    rw [this]
    exact h

end Percolator.Declared
