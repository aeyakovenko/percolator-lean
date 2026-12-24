import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.TransactionHandler

/-!
# Percolator.Insurance.Proofs.OneWrite

A handler that writes one account and calls no program, seen as the `Contract` of its one write. Only proofs use this
view: the program reads the clock first and the view reads it after the checks, so they agree on every success.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.OneWrite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslEvent LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto

variable {n : Nat} {len : UInt64} {α β : Type} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {pid : Pubkey}

/-- The handler's parts, with its one write. -/
abbrev viewOf (h : Handler 1 (Fin n) len α β) : VerifiedHandlerEv (Fin n) len α β where
  target := h.targets 0
  specs := h.specs
  distinct := h.distinct
  errAlias := h.errAlias
  read := h.read
  compute := h.compute
  fields := h.fields 0
  event := fun a slot b => some (h.event a slot b)

theorem view_safe {h : Handler 1 (Fin n) len α β} (safe : h.toUpdateN.Safe) : (viewOf h).toUpdateEv.Safe := by
  intro x slot words ev ok
  obtain ⟨long, a, read, b, plan, same, _⟩ := ((viewOf h).toUpdateEv.eval_ok_iff x slot words ev).mp ok
  subst same
  refine (safe x slot (fun i => (h.fields i a slot b).words) ?_).2 0
  have read : h.toUpdateN.read.eval x = .ok a := read
  have plan : (h.toUpdateN.compute a slot).eval = .ok b := plan
  unfold UpdateN.eval
  rw [ite_eq_right (Nat.not_lt.mpr long), read]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, plan]
  rfl

theorem view_bounded {h : Handler 1 (Fin n) len α β} (bound : h.toUpdateN.Bounded) :
    (viewOf h).toUpdateEv.Bounded := bound

/-- Reading the clock first, or after the checks, makes no difference to a run that succeeds. `plain` says that the
    handler does not look at the accounts that follow. -/
theorem runs_as {h : Handler 1 (Fin n) len α β} (quiet : ∀ a slot b p, h.after a slot b p = Pure.pure ())
    (bound : h.toUpdateN.Bounded) {x : Inputs (Fin n)} {p : Cursor (Fin n)} {rest : Trailing} {s w t : SvmState}
    (plain : h.toUpdateN.read.run { p with rest := rest } = h.toUpdateN.read.run p)
    {clock : SolanaM UInt64} {slot : UInt64} (packet : p.ix.len.toNat = x.ix.size)
    (before : len.toNat ≤ x.ix.size → Decodes len.toNat x p s) (later : len.toNat ≤ x.ix.size → Decodes len.toNat x p w)
    (time : clock s = .ok slot w) :
    h.run (Pure.pure slot) { p with rest := rest } w = .ok () t ↔ (viewOf h).run clock p s = .ok () t := by
  have enough : decide (p.ix.len ≥ len) = true ↔ len.toNat ≤ x.ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, packet]
  change _ ↔ (viewOf h).toUpdateEv.run clock p s = .ok () t
  unfold Handler.run UpdateEv.run
  rw [plain]
  by_cases long : len.toNat ≤ x.ix.size
  · have first := h.toUpdateN.read.valid (later long) (bound x long)
    have second : (viewOf h).toUpdateEv.read.run p s = result s (h.toUpdateN.read.eval x) :=
      h.toUpdateN.read.valid (before long) (bound x long)
    simp only [SolanaM.require, enough.mpr long, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, first,
      second]
    cases h.toUpdateN.read.eval x with
    | error =>
      simp only [result]
      exact iff_of_false nofun nofun
    | ok a =>
      simp only [result, time, quiet]
      change (match (h.compute a slot).run w with
        | .ok b u => _
        | .err e u => _) = _ ↔ (match (h.compute a slot).run w with
        | .ok b u => _
        | .err e u => _) = _
      cases (h.compute a slot).run w with
      | err => exact Iff.rfl
      | ok => exact Iff.rfl
  · simp only [SolanaM.require, mt enough.mp long, Bind.bind, SolanaM.bind]
    exact iff_of_false nofun nofun

/-- The program's entry and the view's succeed together, in the same state. -/
theorem entry_as {h : UInt64 → Handler 1 (Fin n) len α β} {slot : UInt64}
    (quiet : ∀ a now b p, (h slot).after a now b p = Pure.pure ()) (bound : (h slot).toUpdateN.Bounded)
    (plain : ∀ (p : Cursor (Fin n)) (rest : Trailing),
      (h slot).toUpdateN.read.run { p with rest := rest } = (h slot).toUpdateN.read.run p)
    (S : StrictInput.Prefix n c ms sg ix pid) (count : n ≤ ms.length) (dupErr : UInt64) {clock : SolanaM UInt64}
    {st w t : SvmState} (same : st.mem = S.slots.sPre.mem) (time : clock st = .ok slot w)
    (frame : MemStackOr st w (fun _ => False)) :
    Handler.entry h clock dupErr ACC_MEM_LO st = .ok () t ↔
      (viewOf (h slot)).entry clock dupErr ACC_MEM_LO st = .ok () t := by
  have full (j : Fin n) : S.slots.nonDup (prefixIndex n count j) = true := S.full _ j.isLt
  have start : MemStackOr S.slots.sPre st (fun _ => False) := Query.Update.memStackOr_of_mem_eq same
  have after : MemStackOr S.slots.sPre w (fun _ => False) := fun q out => (frame q out).trans (start q out)
  unfold Handler.entry VerifiedHandlerEv.entry
  rw [withPrefixTrailing_run n dupErr _ S.slots (validSerializedInput_of_mem_eq same S.slots.validInput) count full,
    CheckedDispatch.bind_ok time, CheckedDispatch.bind_ok
      (parsePrefixStrict_valid_mem n dupErr S.slots count full same)]
  exact runs_as (x := Query.inputs c ms sg ix pid (prefixIndex n count))
    quiet bound (plain _ _) S.slots.ixSlice_len_toNat
    (Query.decodeSlots S.slots (prefixIndex n count) full start)
    (Query.decodeSlots S.slots (prefixIndex n count) full after) time

/-- Two programs that succeed together, in the same state, keep the same contract. -/
theorem _root_.LeanSVM.Verify.HandlerContract.Verified.of_success {K : Contract} {pda : Pubkey → Pubkey → Prop}
    {s : Scope} {st : SvmState} {prog inner : SolanaM Unit} {W : Ptr → Prop} {view : SvmState → Prop}
    (v : Verified K pda s c st inner W view) (agree : ∀ t, prog st = .ok () t ↔ inner st = .ok () t) :
    Verified K pda s c st prog W view := by
  refine ⟨.of_runs (fun t ok => ?_) fun on => ?_, fun on => ?_⟩
  · have valid := v.valid
    rw [(agree t).mp ok] at valid
    cases valid with
    | ok on _ => exact on
  · obtain ⟨t, ok, bytes⟩ := v.valid.success on
    exact ⟨t, (agree t).mpr ok, bytes⟩
  · obtain ⟨r, t, run, seen⟩ := v.forward on
    exact ⟨r, t, { run with run := (agree t).mpr run.run }, seen⟩

end Percolator.Insurance.Proofs.OneWrite
