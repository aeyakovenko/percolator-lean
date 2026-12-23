import LeanSVM.Verify.HandlerContract

/-! # An account after the transaction, from the account after the instruction -/
set_option autoImplicit false

namespace Percolator
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- `commitTx` and `commitIx` agree at a key that is not left empty of lamports. -/
private theorem reap_at (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec) (sPost : SvmState)
    (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec) (accIx accTx : Pubkey → Option ChainAcct),
      ((match accIx k with | some a => if a.lamports == 0 then none else some a | none => none) = accTx k) →
      (match commitIxAcctsGo allMetas allSpecs sPost idx ms ss accIx k with
        | some a => if a.lamports == 0 then none else some a
        | none => none) = commitAcctsGo allMetas allSpecs sPost idx ms ss accTx k := by
  intro idx ms
  induction ms generalizing idx with
  | nil => intro ss accIx accTx same; exact same
  | cons m ms' ih =>
    intro ss accIx accTx same
    cases ss with
    | nil => exact same
    | cons sp ss' =>
      unfold commitIxAcctsGo commitAcctsGo
      apply ih (idx + 1) ss'
      by_cases cond : (metaIsWritable allMetas m.key && !sp.isDup) = true
      · simp only [cond, ↓reduceIte]
        by_cases hit : (k == m.key) = true
        · simp only [hit, ↓reduceIte]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte]
          exact same
      · simp only [cond, Bool.false_eq_true, ↓reduceIte]
        exact same

theorem commitTx_at {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {post : SvmState} {k : Pubkey}
    (live : ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    (commitTx c ms sg post).accts k =
      match (commitIx c ms sg post).accts k with
      | some a => if a.lamports == 0 then none else some a
      | none => none := by
  unfold commitTx commitIx
  refine (reap_at _ _ _ k _ _ _ _ _ ?_).symm
  cases get : c.accts k with
  | none => rfl
  | some a => simp [beq_false_of_ne (live a get)]

end Percolator
