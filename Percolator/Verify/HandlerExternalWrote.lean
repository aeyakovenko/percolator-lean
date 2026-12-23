import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.TransactionHandler

/-!
# What a handler wrote makes the transaction an external step for other programs
-/
set_option autoImplicit false

namespace Percolator.Verify.HandlerExternal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A writable account at the end of a transaction is the one at the end of its instruction, or gone if that one has
    no lamports. -/
theorem commit_writable (post : SvmState) {k : Pubkey} (writable : metaIsWritable ms k = true) :
    ∃ b, (commitIx c ms sg post).accts k = some b ∧
      (commitTx c ms sg post).accts k = if b.lamports == 0 then none else some b := by
  obtain ⟨j, hj, key, first, tx⟩ := commitTx_writable_slot c ms sg post writable
  obtain ⟨i, hi, key', first', step⟩ := DslCreateRecord.commitIx_writable_slot c ms sg post writable
  have same : i = j := txAccSpecs_nonDup_unique c ms sg hi hj first' first (key'.trans key.symm)
  subst same
  exact ⟨_, step, tx⟩

/-- An instruction that wrote only accounts of its own program is an external step for every other program. -/
theorem external_of_wrote {post : SvmState} {writes : List (Pubkey × Contract.Words)}
    (wrote : Wrote c (commitIx c ms sg post) pid writes) (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (live : ExistingFunded c ms) (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop) :
    AgaveExternalIxStep pid isOffCurve isProgPda allowedSigners c (commitTx c ms sg post) := by
  refine ⟨Nat.le_refl _, fun k a get other => ⟨a.lamports, Nat.le_refl _, ?_⟩, ?_, fun h => absurd h notSpl⟩
  · cases writable : metaIsWritable ms k with
    | false => exact (commitTx_readOnly_eq c ms sg post writable).trans get
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      cases step.symm.trans (wrote.foreign get other)
      rw [tx, beq_false_of_ne (live k writable a get)]
      rfl
  · intro target k a' ne pre after own i small
    cases writable : metaIsWritable ms k with
    | false =>
      rw [commitTx_readOnly_eq c ms sg post writable] at after
      rcases pre with none | ⟨a, get, other⟩
      · cases none.symm.trans after
      · cases get.symm.trans after
        exact absurd own other
    | true =>
      obtain ⟨b, step, tx⟩ := commit_writable (c := c) (sg := sg) post writable
      rw [tx] at after
      split at after
      · cases after
      cases after
      rcases pre with none | ⟨a, get, other⟩
      · have out : k ∉ writes.map Prod.fst := by
          intro member
          obtain ⟨p, listed, same⟩ := List.mem_map.mp member
          have owned := wrote.owned p listed
          rw [same] at owned
          simp only [Chain.acctOrEmpty, none] at owned
          exact notSystem owned.symm
        have empty := wrote.others k out
        simp only [Chain.acctOrEmpty, none, step] at empty
        subst empty
        exact absurd small (Nat.not_lt_zero _)
      · by_cases ours : a.owner = pid
        · by_cases member : k ∈ writes.map Prod.fst
          · obtain ⟨p, listed, same⟩ := List.mem_map.mp member
            subst same
            cases step.symm.trans (wrote.written p listed a get)
            exact absurd (own.symm.trans ours) ne
          · cases step.symm.trans (wrote.kept k a get member)
            exact absurd own other
        · cases step.symm.trans (wrote.foreign get ours)
          exact absurd own other

end Percolator.Verify.HandlerExternal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.HandlerExternal."
