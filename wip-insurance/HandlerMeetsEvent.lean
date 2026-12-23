import LeanSVM.Verify.HandlerMeets

/-!
# What a handler that only writes asks, in the words of an attempt

`HandlerMeets` is about `Handler`, the form with one continuation after the writes. `VerifiedHandlerNEv` and
`VerifiedHandlerEv` have none: they check, write and log. `Attempt.writes_iff` says exactly when a call of such a
handler succeeds, and `Attempt.wrote` what it did: the declared words, nothing else, and no call.

A handler with one target is the case `k = 1`: use `h.many`, whose entry point is that of `h` (`many_entry`).
-/
set_option autoImplicit false

namespace LeanSVM.Verify
open LeanSVM LeanSVM.Verify ConstructiveChainAuto HandlerContract TxForward
open LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslEvent
open LeanSVM.Verify.CallRecord

variable {n k : Nat} {len : UInt64} {α β : Type}

/-- The handler with one target, as one with a list of targets. -/
def DslEvent.VerifiedHandlerEv.many (h : VerifiedHandlerEv (Fin n) len α β) : VerifiedHandlerNEv 1 (Fin n) len α β :=
  ⟨fun _ => h.target, h.specs, h.distinct, h.errAlias, h.read, h.compute, fun _ => h.fields, h.event⟩

theorem DslEvent.VerifiedHandlerEv.many_entry (h : VerifiedHandlerEv (Fin n) len α β) (clock : SolanaM UInt64)
    (dupErr : UInt64) : h.many.entry clock dupErr = h.entry clock dupErr := rfl

theorem DslEvent.VerifiedHandlerEv.many_bounded {h : VerifiedHandlerEv (Fin n) len α β}
    (bound : h.toUpdateEv.Bounded) : h.many.toUpdateNEv.Bounded := bound

theorem DslEvent.VerifiedHandlerEv.many_safe {h : VerifiedHandlerEv (Fin n) len α β} (safe : h.toUpdateEv.Safe) :
    h.many.toUpdateNEv.Safe := fun x slot _ event ok => by
  obtain ⟨long, v, read, new, computed, rfl, logged⟩ := (h.many.toUpdateNEv.eval_ok_iff x slot _ event).mp ok
  exact ⟨fun i j other => absurd (Subsingleton.elim i j) other, fun _ =>
    safe x slot _ event ((h.toUpdateEv.eval_ok_iff ..).mpr ⟨long, v, read, new, computed, rfl, logged⟩)⟩

theorem writeWordsN_cpiCalls (s : SvmState) : ∀ (k : Nat) (ps : Fin k → Ptr) (fs : Fin k → Contract.Words),
    (writeWordsN k ps fs s).cpiCalls = s.cpiCalls
  | 0, _, _ => rfl
  | k + 1, ps, fs => by
    rw [writeWordsN, writeWordsN_cpiCalls _ k, writeWords_cpiCalls]

private theorem prefix_of_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat} {α' : Type} (dupErr : UInt64) (bounds : AgaveTxBounds c ms sg ix)
    {st post : SvmState} (same : st.mem = (serializeTx c ms sg ix pid).mem) (fits : n < 2 ^ 64) {value : α'}
    {rest : Query.Cursor (Fin n) → SolanaM α'}
    (run : (parsePrefixStrict n ACC_MEM_LO dupErr >>= rest) st = .ok value post) :
    ∃ _ : n ≤ ms.length, StrictInput.Prefix n c ms sg ix pid := by
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    validSerializedInput_of_mem_eq same (serializeTx_valid_input_of_bounds c ms sg ix pid bounds)
  have count : n ≤ ms.length := by
    refine Classical.byContradiction fun few => ?_
    have small : decide (st.readU64 ACC_MEM_LO ≥ UInt64.ofNat n) = false := by
      refine decide_eq_false fun enough => ?_
      have le := UInt64.le_iff_toNat_le.mp enough
      have length := bounds.1
      rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega)] at le
      exact few le
    unfold parsePrefixStrict Input.numAccounts rawLoadU64 at run
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, small, Bool.false_eq_true, ↓reduceIte] at run
    cases run
  have unique : ((ms.take n).map TxAccMeta.key).Nodup := by
    refine Classical.byContradiction fun alias => ?_
    have reject := parsePrefixStrict_reject_alias n dupErr valid alias count
    simp only [Bind.bind, SolanaM.bind, reject] at run
    cases run
  exact ⟨count, bounds, unique⟩

/-- The spec of an account of any owner that has at least this size and this tag. Its lamports are not checked. -/
theorem Attempt.sat_sized {n : Nat} {op : UInt8} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (i : Fin n)
    (spec : AccountSpec (Fin n)) {marker : UInt32} (owner : spec.owner = .any) (magic : spec.magic = none)
    (tag : spec.tag = some (0, marker)) (exact_ : spec.exactSize = none) :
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
    refine ⟨writes, fun f => decide_eq_true (signs f), ?_, fun _ => sized.mpr long, fun off v e => ?_, fun off v e => ?_,
      fun need => ?_, fun m e => ?_⟩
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

namespace Attempt
variable {entryPoint : Ptr → SolanaM Unit} {op : UInt8} (d : Attempt entryPoint op n)
  (h : VerifiedHandlerNEv k (Fin n) len α β) {rows : CheckedDispatch.OpcodeRows} {bad dupErr tooMany : UInt64}

/-- With exactly the declared accounts there is none after them. -/
theorem inputs_eq (count : d.metas.length = n) :
    d.inputs = Query.inputs d.c d.metas d.sg d.ix d.pid (prefixIndex n d.enough) := by
  unfold inputs trailingInputs trailingEntries
  rw [List.drop_eq_nil_of_le (by rw [List.length_finRange, count]; exact Nat.le_refl _)]
  rfl

/-- What the handler `h` asks: the declared number of different accounts and data bytes, every spec, and that its
reads and calculation succeed. -/
structure MeetsWrites : Prop where
  count : d.metas.length = n
  distinct : d.Distinct
  long : len.toNat ≤ d.ix.size
  specs : ∀ p ∈ h.specs, p.2.Sat d.inputs p.1
  reads : ∃ v new, h.read.eval d.inputs = .ok v ∧ (h.compute v d.c.slot).eval = .ok new

variable (table : entryPoint = CheckedDispatch.dispatchRows rows bad)
  (member : (op, CheckedDispatch.exactly n (h.entry getClockSlot dupErr) tooMany) ∈ rows)
  (bound : h.toUpdateNEv.Bounded)

include table member bound in
/-- What a call with the declared number of different accounts does: it follows the handler on `d.inputs`, and makes no
call to another program. -/
private theorem performs (count : d.metas.length = n) (distinct : d.Distinct) (fits : n < 2 ^ 64)
    (unique : (rows.map Prod.fst).Nodup) : match h.toUpdateNEv.eval d.inputs d.c.slot with
      | .error _ => ¬ d.ok
      | .ok _ => d.ok ∧ d.calls = [] := by
  have alone : ((d.metas.take n).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  let P : StrictInput.Prefix n d.c d.metas d.sg d.ix d.pid := ⟨d.fits, alone⟩
  let idx := prefixIndex n d.enough
  have full (j : Fin n) : P.slots.nonDup (idx j) = true := P.full _ j.isLt
  obtain ⟨value, w, clock, rfl⟩ := fwd_getClockSlot_at_entry d.start (by exact rfl)
  have silent : w.cpiCalls = [] := by
    rw [getClockSlot_frame clock.run]
    rfl
  have done := h.toUpdateNEv.performs bound (x := d.inputs) (p := Query.slotCursor P.slots idx) (s := d.start)
    P.slots.ixSlice_len_toNat (fun long => d.inputs_eq count ▸
      Query.decodeSlots P.slots idx full (Query.Update.memStackOr_of_mem_eq (by exact rfl)) long) clock.run
  have run : entryPoint ACC_MEM_LO d.start = h.toUpdateNEv.run getClockSlot (Query.slotCursor P.slots idx) d.start := by
    rw [d.at_start (Routes.of_rows table member unique), CheckedDispatch.exactly_run (st := d.start) d.fits rfl fits,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact CheckedDispatch.bind_ok (parsePrefixStrict_valid_mem n dupErr P.slots d.enough full (by exact rfl))
  rw [← run, show d.start.slot = d.c.slot from rfl] at done
  cases eval : h.toUpdateNEv.eval d.inputs d.c.slot with
  | error e =>
    rw [eval] at done
    obtain ⟨_, no⟩ := done
    rintro ⟨_, yes⟩
    rw [yes] at no
    cases no
  | ok pair =>
    rw [eval] at done
    have post := done.trans ((DslPostStage.wordStoresN_eq ..).trans (DeclEvent.emit_eq ..))
    refine ⟨⟨_, post⟩, ?_⟩
    unfold Attempt.calls
    rw [post]
    have kept := (writeWordsN_cpiCalls w k
      (fun i => ((Query.slotCursor P.slots idx).slot (h.toUpdateNEv.targets i)).dataPtr) pair.1).trans silent
    obtain ⟨fields, event⟩ := pair
    cases event with
    | none => exact kept
    | some _ => exact kept

include table member in
/-- A successful call had the declared number of different accounts. -/
private theorem ok_distinct (ok : d.ok) (fits : n < 2 ^ 64) (unique : (rows.map Prod.fst).Nodup) :
    d.metas.length = n ∧ d.Distinct := by
  obtain ⟨post, run⟩ := ok
  rw [d.at_start (Routes.of_rows table member unique)] at run
  obtain ⟨count, run⟩ := CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run fits
  obtain ⟨_, P⟩ := prefix_of_ok dupErr d.fits (st := d.start) (by exact rfl) fits run
  have alone := P.unique
  rw [List.take_of_length_le (Nat.le_of_eq count)] at alone
  exact ⟨count, alone⟩

include table member bound in
/-- **A call of a handler that only writes succeeds exactly when it meets the handler.** -/
theorem writes_iff (apart : ∀ p ∈ h.distinct, p.1 ≠ p.2) (fits : n < 2 ^ 64 := by decide)
    (unique : (rows.map Prod.fst).Nodup := by decide) : d.ok ↔ d.MeetsWrites h := by
  constructor
  · intro ok
    obtain ⟨count, distinct⟩ := d.ok_distinct h table member ok fits unique
    have done := d.performs h table member bound count distinct fits unique
    cases eval : h.toUpdateNEv.eval d.inputs d.c.slot with
    | error e =>
      rw [eval] at done
      exact absurd ok done
    | ok pair =>
      obtain ⟨long, v, read, new, computed, -⟩ := (h.toUpdateNEv.eval_ok_iff _ _ pair.1 pair.2).mp eval
      obtain ⟨sat, -, read⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ v).mp read
      exact ⟨count, distinct, long, sat, v, new, read, computed⟩
  · rintro ⟨count, distinct, long, sat, v, new, read, computed⟩
    have done := d.performs h table member bound count distinct fits unique
    rw [(h.toUpdateNEv.eval_ok_iff _ _ _ _).mpr ⟨long, v, (guardedRead_eval_ok_iff _ _ _ _ _ v).mpr
      ⟨sat, fun p listed => d.apart_of_distinct count distinct (apart p listed), read⟩, new, computed, rfl,
      rfl⟩] at done
    exact done.1

include table member bound in
/-- **What a successful call of a handler that only writes did**: the declared words, nothing else, and no call. -/
theorem wrote (safe : h.toUpdateNEv.Safe) (ok : d.ok) {v : α} {new : β} (read : h.read.eval d.inputs = .ok v)
    (computed : (h.compute v d.c.slot).eval = .ok new) (fits : n < 2 ^ 64 := by decide)
    (unique : (rows.map Prod.fst).Nodup := by decide) :
    WroteBut d.c d.committed d.pid
      (List.ofFn fun i => (d.key (h.targets i), (h.fields i v d.c.slot new).words)) [] ∧ d.calls = [] := by
  obtain ⟨count, distinct⟩ := d.ok_distinct h table member ok fits unique
  have done := d.performs h table member bound count distinct fits unique
  obtain ⟨st, post, same, stack, now, -, -, -, -, -, -, -, -, run, after, -⟩ :=
    d.ran_routed (Routes.of_rows table member unique) ok
  obtain ⟨-, run⟩ := CheckedDispatch.exactly_ok d.fits same run fits
  obtain ⟨many, -, accts⟩ := h.holds_of_ok safe bound dupErr d.fits same stack now run fits
  have x_eq : Query.inputs d.c d.metas d.sg d.ix d.pid (prefixIndex n many) = d.inputs := (d.inputs_eq count).symm
  rw [x_eq] at accts
  change ∀ a, (commitIx d.c d.metas d.sg post).accts a = if metaIsWritable d.metas a then
    some ((UpdateN.contract (fun i => d.inputs.key (h.targets i))
      (h.toUpdateNEv.evalWords d.inputs d.c.slot)).apply d.c.acctOrEmpty a) else d.c.accts a at accts
  cases eval : h.toUpdateNEv.eval d.inputs d.c.slot with
  | error e =>
    rw [eval] at done
    exact absurd ok done
  | ok pair =>
    rw [eval] at done
    obtain ⟨fields, event⟩ := pair
    rw [show h.toUpdateNEv.evalWords d.inputs d.c.slot = .ok fields by simp only [UpdateNEv.evalWords, eval]] at accts
    obtain ⟨apart, each⟩ := safe d.inputs d.c.slot fields event eval
    obtain ⟨_, v', read', new', computed', rfl, _⟩ := (h.toUpdateNEv.eval_ok_iff _ _ fields event).mp eval
    obtain ⟨_, _, read'⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ v').mp read'
    obtain rfl := Except.ok.inj (read.symm.trans read')
    obtain rfl := Except.ok.inj (computed.symm.trans computed')
    rw [after]
    exact ⟨WroteBut.of_agree (Wrote.of_many apart (fun i => (each i).1) (fun i => (each i).2.1) accts rfl)
      (fun _ _ => rfl) rfl, done.2⟩

end Attempt
end LeanSVM.Verify

