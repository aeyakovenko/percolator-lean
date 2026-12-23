import LeanSVM.Verify.DslCreateRecordChain
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerPda
import Percolator.Verify.Promise6ProgRg

/-!
# A declared handler without a call is an external step for Core

What a handler wrote (`Wrote`) is enough: no proof about its memory writes is needed. This holds for every call
handler, because the handler makes no call.
-/
set_option autoImplicit false

namespace Percolator.Verify.HandlerExternal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- A writable account at the end of a transaction is the one at the end of its instruction, or gone if that one has
    no lamports. -/
private theorem commit_writable (post : SvmState) {k : Pubkey} (writable : metaIsWritable ms k = true) :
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

/-- A declared handler of another program that makes no call keeps what Core relies on. -/
theorem coreRely_of_handler {k n : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
    (safe : (h c.slot).toUpdateN.Safe) (bound : (h c.slot).toUpdateN.Bounded) {dupErr : UInt64}
    (quiet : ∀ v new p, (h c.slot).after v c.slot new p = Pure.pure ()) {w : TypedWorld} {hCpi : VerifyCpiHandler}
    (notCore : pid ≠ w.progId) (notSystem : pid ≠ Pubkey.zero) (notSpl : pid ≠ splTokenProgId)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (Handler.entry h getClockSlot dupErr) ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, wrote⟩ :=
    Handler.ran_no_call h safe bound quiet (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl run
      fits
  exact coreRely_of_external notCore (external_of_wrote wrote notSystem notSpl live _ _ _)

/-- Asking for exactly `n` accounts changes nothing about this. -/
theorem coreRely_of_exactly {n : Nat} {run : Ptr → SolanaM Unit} {tooMany : UInt64} {w : TypedWorld}
    {hCpi : VerifyCpiHandler} (bounds : AgaveTxBounds c ms sg ix)
    (inner : CoreRely w c (executeChainTxnWithCpi c pid run ms sg ix hCpi)) (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (exactly n run tooMany) ms sg ix hCpi) := by
  have same := exactly_run (st := serializeTxWithCpi c ms sg ix pid hCpi) (pid := pid) (entry := run)
    (tooMany := tooMany) bounds rfl fits
  unfold executeChainTxnWithCpi at inner ⊢
  dsimp only at inner ⊢
  rw [same]
  by_cases few : ms.length < n
  · rw [ite_eq_left few]
    exact coreRely_of_accts_eq rfl
  rw [ite_eq_right few]
  by_cases many : n < ms.length
  · rw [ite_eq_left many]
    exact coreRely_of_accts_eq rfl
  · rw [ite_eq_right many]
    exact inner

/-- The same for a handler behind an address check that takes exactly `n` accounts. -/
theorem coreRely_of_exactly_pda {k n : Nat} {len : UInt64} {α β : Type} {check : DslPdaExt.PdaGate (Fin n)}
    (h : DslPdaExt.PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) {owned : check.seeds.prog = .program}
    (safe : ∀ signer, (h signer c.slot).toUpdateN.Safe) (bound : ∀ signer, (h signer c.slot).toUpdateN.Bounded)
    {dupErr tooMany : UInt64} (quiet : ∀ signer v new p, (h signer c.slot).after v c.slot new p = Pure.pure ())
    {w : TypedWorld} {hCpi : VerifyCpiHandler} (notCore : pid ≠ w.progId) (notSystem : pid ≠ Pubkey.zero)
    (notSpl : pid ≠ splTokenProgId) (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms)
    (fits : n < 2 ^ 64 := by decide) :
    CoreRely w c (executeChainTxnWithCpi c pid (exactly n (Handler.entryPda check h dupErr owned) tooMany) ms sg ix
      hCpi) := by
  refine coreRely_of_exactly bounds ?_ fits
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  have ran := Handler.ran_pda_from h safe bound (st := serializeTxWithCpi c ms sg ix pid hCpi) bounds rfl rfl rfl rfl
    run fits
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrote, stepped, agree, _⟩ := ran
  rw [quiet] at stepped
  cases stepped
  have wrote : Wrote c _ pid _ := ⟨wrote.owned, fun p listed a get => (agree _).trans (wrote.written p listed a get),
    fun q a get out => (agree _).trans (wrote.kept q a get out), fun q out => ?_, wrote.slot⟩
  · exact coreRely_of_external notCore (external_of_wrote wrote notSystem notSpl live _ _ _)
  refine Eq.trans ?_ (wrote.others q out)
  unfold Chain.acctOrEmpty
  rw [agree q]

end Percolator.Verify.HandlerExternal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.HandlerExternal."
