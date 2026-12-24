import LeanSVM.Verify.DslCreateRecordSlots
import LeanSVM.Verify.TransactionHandlerTransfer

/-! `commitIx` keeps an account that is not passed writable. -/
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

/-- A call keeps the address of an account and whether it is a program. -/
theorem shell {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (k : Pubkey) :
    (d.committed.acctOrEmpty k).key = (d.c.acctOrEmpty k).key ∧
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  have key_of (c : Chain) : (c.acctOrEmpty k).key = k := by
    unfold Chain.acctOrEmpty
    split
    · exact c.keysConsistent _ _ ‹_›
    · rfl
  refine ⟨(key_of _).trans (key_of _).symm, ?_⟩
  unfold Attempt.committed
  split
  · next post _ =>
    by_cases writable : metaIsWritable d.metas k = true
    · obtain ⟨_, _, _, _, now⟩ := DslCreateRecord.commitIx_writable_slot d.c d.metas d.sg post writable
      rw [show (commitIx d.c d.metas d.sg post).acctOrEmpty k = _ from by
        unfold Chain.acctOrEmpty
        rw [now]]
      rfl
    · have kept := (commitIx_accts_cases d.c d.metas d.sg post k).resolve_right
        fun ⟨_, _, _, yes, _⟩ => writable yes
      unfold Chain.acctOrEmpty
      rw [kept]
  · rfl

end Percolator.Core.Proofs.Committed
