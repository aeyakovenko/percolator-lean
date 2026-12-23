import LeanSVM.Verify.HandlerMeets
set_option autoImplicit false
namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CallRecord
namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entryPoint op n)
/-- The spec of an account of any owner that has at least this size and this tag. Its lamports are not checked. -/
theorem sat_sized (i : Fin n) (spec : AccountSpec (Fin n)) {marker : UInt32} (owner : spec.owner = .any)
    (magic : spec.magic = none) (tag : spec.tag = some (0, marker)) (exact_ : spec.exactSize = none) :
    spec.Sat d.inputs i ↔
      (spec.writable = true → metaIsWritable d.metas (d.key i) = true) ∧ (spec.signer = true → d.key i ∈ d.sg) ∧
      spec.minSize.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0 = marker := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : spec.minSize ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      spec.minSize.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  constructor
  · intro s
    refine ⟨s.writable, fun f => of_decide_eq_true (s.signer f), ?_, s.tag 0 marker tag⟩
    by_cases more : 0 < spec.minSize
    · exact sized.mp (s.minSize more)
    · rw [UInt64.lt_iff_toNat_lt] at more
      exact Nat.le_trans (Nat.not_lt.mp more) (Nat.zero_le _)
  · rintro ⟨writes, signs, long, tagged⟩
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun _ => sized.mpr long, fun off v e => ?_,
      fun off v e => ?_, fun need => ?_, fun m e => ?_⟩
    · rw [owner]
      trivial
    · rw [magic] at e
      cases e
    · rw [tag] at e
      cases e
      exact tagged
    · rw [owner] at need
      cases need
    · rw [exact_] at e
      cases e

/-- The spec of a record of the program `core`, one of the accounts: at least this size, and this tag. -/
theorem sat_foreign (i core : Fin n) (w : Bool) (size : UInt64) (mark : UInt32) (e : UInt64) (some_ : 0 < size) :
    AccountSpec.Sat d.inputs i
      { writable := w, owner := .account core, minSize := size, tag := some (0, mark), errTag := e } ↔
      (w = true → metaIsWritable d.metas (d.key i) = true) ∧ (d.c.acctOrEmpty (d.key i)).lamports ≠ 0 ∧
      (d.c.acctOrEmpty (d.key i)).owner = d.key core ∧ size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size ∧
      byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0 = mark := by
  have small : (d.c.acctOrEmpty (d.key i)).data.size < 2 ^ 64 := by
    have := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  have sized : size ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size ↔
      size.toNat ≤ (d.c.acctOrEmpty (d.key i)).data.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  constructor
  · exact fun s => ⟨s.writable, s.lamports rfl, s.owner, sized.mp (s.minSize some_), s.tag 0 mark rfl⟩
  · rintro ⟨writes, live, owned, long, tagged⟩
    refine ⟨writes, nofun, owned, fun _ => sized.mpr long, fun off v same => (nomatch same), fun off v same => ?_,
      fun _ => live, fun m same => (nomatch same)⟩
    cases same
    exact tagged

variable {k : Nat} {len : UInt64} {α β : Type} (h : UInt64 → Handler k (Fin n) len α β)
  {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}
/-! ### A handler without a call -/

section Quiet
variable (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
  (member : (op, CheckedDispatch.exactly n (Handler.entry h getClockSlot dupErr) tooMany) ∈ rows)
  (safe : (h d.c.slot).toUpdateN.Safe) (bound : (h d.c.slot).toUpdateN.Bounded)
  (quiet : ∀ v slot new p, (h d.c.slot).after v slot new p = Pure.pure ())

include table member safe bound quiet in
/-- What a successful call of a handler without a call did: the declared words, nothing else, and no call. The
instruction data has the declared length. -/
theorem quiet_did (ok : d.ok) (fits : n < 2 ^ 64 := by decide) (unique : (rows.map Prod.fst).Nodup := by decide) :
    len.toNat ≤ d.ix.size ∧ d.calls = [] ∧ ∀ v new, (h d.c.slot).read.eval d.inputs = .ok v →
      ((h d.c.slot).compute v d.c.slot).eval = .ok new →
      WroteBut d.c d.committed d.pid
        (List.ofFn fun i => (d.key ((h d.c.slot).targets i), ((h d.c.slot).fields i v d.c.slot new).words)) [] := by
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits (d.ran_routed (Routes.of_rows table member unique) ok) fits
  obtain ⟨_, v, new, _, _, read, computed, _, none, wrote⟩ := Handler.ran_quiet h safe bound quiet d.fits ran fits
  refine ⟨?_, none, fun v' new' read' computed' => ?_⟩
  · obtain ⟨_, _, same, stack, now, _, silent, _, _, _, _, _, _, run, _, _⟩ := ran
    obtain ⟨_, _, _, long, _⟩ := Handler.ran_no_call h safe bound (fun v => quiet v _) d.fits same stack now
      silent run fits
    exact long
  · obtain rfl : v = v' := Except.ok.inj (read.symm.trans read')
    obtain rfl : new = new' := Except.ok.inj (computed.symm.trans computed')
    exact wrote

include table member safe bound quiet in
/-- **A call of a handler without a call succeeds exactly when it meets the handler** and its instruction data has the
declared length. -/
theorem quiet_iff (apart : ∀ p ∈ (h d.c.slot).distinct, p.1 ≠ p.2) (fits : n < 2 ^ 64 := by decide)
    (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok ↔ len.toNat ≤ d.ix.size ∧ d.Meets (h d.c.slot) :=
  ⟨fun ok => ⟨(d.quiet_did h table member safe bound quiet ok fits unique).1,
    d.met h table member safe bound ok fits unique⟩,
   fun ⟨long, met⟩ => d.meets h table member safe bound (fun v => quiet v _) apart long met fits unique⟩

end Quiet
end Attempt
end LeanSVM.Verify
