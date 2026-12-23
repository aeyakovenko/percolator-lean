import LeanSVM.Verify.TransactionHandlerTransfer

/-! `runCore` ends in `commitTx`, which removes written accounts without lamports. The handler theorems of lean-svm end
in `commitIx`, which keeps them until the transaction is over. This file says that nothing else is different. -/
namespace Percolator.Core.Proofs.Committed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {t : SvmState} {k : Pubkey}

private theorem go (all : List TxAccMeta) (specs : List SerializedAccSpec) (t : SvmState) (k : Pubkey)
    (old : Option ChainAcct) : ∀ (ms : List TxAccMeta) (idx : Nat) (ss : List SerializedAccSpec)
      (tx ix : Pubkey → Option ChainAcct),
      ((tx k = old ∧ ix k = old) ∨ (metaIsWritable all k = true ∧ ∃ a, ix k = some a ∧
        tx k = if a.lamports == 0 then none else some a)) →
      ((commitAcctsGo all specs t idx ms ss tx k = old ∧ commitIxAcctsGo all specs t idx ms ss ix k = old) ∨
        (metaIsWritable all k = true ∧ ∃ a, commitIxAcctsGo all specs t idx ms ss ix k = some a ∧
          commitAcctsGo all specs t idx ms ss tx k = if a.lamports == 0 then none else some a)) := by
  intro ms
  induction ms with
  | nil => exact fun _ _ _ _ h => h
  | cons m ms ih =>
    intro idx ss tx ix h
    cases ss with
    | nil => exact h
    | cons sp ss =>
      unfold commitAcctsGo commitIxAcctsGo
      refine ih _ _ _ _ ?_
      by_cases w : (metaIsWritable all m.key && !sp.isDup) = true
      · simp only [w, ↓reduceIte]
        by_cases same : (k == m.key) = true
        · simp only [same, ↓reduceIte]
          rw [beq_iff_eq.mp same]
          exact .inr ⟨(Bool.and_eq_true _ _ ▸ w).1, _, rfl, rfl⟩
        · simp only [same, Bool.false_eq_true, ↓reduceIte]
          exact h
      · simp only [w, Bool.false_eq_true, ↓reduceIte]
        exact h

private theorem either (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (t : SvmState) (k : Pubkey) :
    ((commitTx c ms sg t).accts k = c.accts k ∧ (commitIx c ms sg t).accts k = c.accts k) ∨
      (metaIsWritable ms k = true ∧ ∃ a, (commitIx c ms sg t).accts k = some a ∧
        (commitTx c ms sg t).accts k = if a.lamports == 0 then none else some a) :=
  go ms (txAccSpecs c ms sg) t k (c.accts k) ms 0 _ _ _ (.inl ⟨rfl, rfl⟩)

/-- An account that is not passed writable stays, whatever the program did. -/
theorem readOnly (no : metaIsWritable ms k ≠ true) : (commitIx c ms sg t).accts k = c.accts k := by
  rcases either c ms sg t k with ⟨-, ix⟩ | ⟨w, -⟩
  · exact ix
  · exact absurd w no

/-- An account that holds lamports after the instruction is the same either way. -/
theorem same_of_lamports (live : ((commitIx c ms sg t).acctOrEmpty k).lamports ≠ 0) :
    (commitTx c ms sg t).acctOrEmpty k = (commitIx c ms sg t).acctOrEmpty k := by
  unfold Chain.acctOrEmpty at live ⊢
  rcases either c ms sg t k with ⟨tx, ix⟩ | ⟨-, a, ix, tx⟩
  · rw [tx, ix]
  · rw [ix] at live ⊢
    rw [tx, ite_eq_right (by simpa using live)]

/-- An account that the instruction left alone is the same, or a writable one without lamports is removed. -/
theorem kept (same : (commitIx c ms sg t).acctOrEmpty k = c.acctOrEmpty k) :
    (commitTx c ms sg t).accts k = c.accts k ∨
      (metaIsWritable ms k = true ∧ (c.acctOrEmpty k).lamports = 0 ∧ (commitTx c ms sg t).accts k = none) := by
  rcases either c ms sg t k with ⟨tx, -⟩ | ⟨w, a, ix, tx⟩
  · exact .inl tx
  · have is : a = c.acctOrEmpty k := by
      rw [← same]
      unfold Chain.acctOrEmpty
      rw [ix]
    by_cases zero : a.lamports = 0
    · exact .inr ⟨w, is ▸ zero, by rw [tx, ite_eq_left (by simpa using zero)]⟩
    · refine .inl ?_
      rw [tx, ite_eq_right (by simpa using zero), is]
      cases found : c.accts k with
      | some b =>
        unfold Chain.acctOrEmpty
        rw [found]
      | none =>
        refine absurd ?_ zero
        rw [is]
        unfold Chain.acctOrEmpty
        rw [found]

end Percolator.Core.Proofs.Committed
