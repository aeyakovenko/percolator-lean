import LeanSVM.Verify.HandlerMeets
import LeanSVM.Verify.DslEvent
import LeanSVM.Verify.TypedRecord
import LeanSVM.Verify.WitnessAuto
import Percolator.Matchers.Proofs.PropAmmUpdate

/-! # Proofs of the PropAMM's promises: `InitPropAmm` and the number of calls -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open Percolator.Declared LeanSVM.Verify.DslPubkeyQuery

namespace Percolator.PropAmm.Proofs

theorem onlyThreeCalls : Audit.OnlyThreeCalls := by
  intro op d three ok
  have ran := d.ran ok
  have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls := table ▸ ran
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran unique
  rw [d.opcode.2] at member
  have listed := List.mem_map_of_mem (f := Prod.fst) member
  have : op = 0 ∨ op = 1 ∨ op = 2 := by simpa [rows] using listed
  rcases this with rfl | rfl | rfl <;> exact absurd three (by decide)

theorem initEntry_eq :
    initEntry = Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem init_row : ((0 : UInt8), CheckedDispatch.exactly 2
    (Handler.entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← initEntry_eq]
  exact List.Mem.head _

end Percolator.PropAmm.Proofs

namespace Percolator.PropAmm.Steps

/-- Market slot `i` of the instruction. -/
abbrev marketOf (ix : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 ix (28 + 8 * i)

/-- The context that the instruction asks for. -/
def madeOf (x : Inputs (Fin 2)) : Context :=
  { status := 0, seq := 0, owner := x.key 1, halfSpreadBps := byteArrayReadU64 x.ix 4,
    impactBps := byteArrayReadU64 x.ix 12, maxFillQty := byteArrayReadU64 x.ix 20,
    paused := byteArrayRead x.ix 1, allowedCount := byteArrayRead x.ix 2, unused1 := 0, unused2 := 0, unused3 := 0,
    market0 := marketOf x.ix 0, market1 := marketOf x.ix 1, market2 := marketOf x.ix 2,
    market3 := marketOf x.ix 3, market4 := marketOf x.ix 4, market5 := marketOf x.ix 5,
    market6 := marketOf x.ix 6, market7 := marketOf x.ix 7 }

/-- The checks of the read. -/
def Fresh (x : Inputs (Fin 2)) : Prop :=
  let n := byteArrayRead x.ix 2
  1 ≤ n ∧ n ≤ 8 ∧ byteArrayRead x.ix 1 ≤ 1 ∧ byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧
    byteArrayReadU64 x.ix 12 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 x.ix 20 ∧
    (byteArrayReadU64 x.ix 20).toNat * (byteArrayReadU64 x.ix 12).toNat + (byteArrayReadU64 x.ix 4).toNat < 2 ^ 64 ∧
    ∀ i < 8, i < n.toNat ↔ marketOf x.ix i ≠ 0

theorem init_read (x : Inputs (Fin 2)) (v : Context) :
    initHandler.read.eval x = .ok v ↔ Fresh x ∧ v = madeOf x := by
  unfold initHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, readKey, marketSlot]
  have at_ : (UInt64.toNat 1 = 1) ∧ (UInt64.toNat 2 = 2) ∧ (UInt64.toNat 4 = 4) ∧ (UInt64.toNat 12 = 12) ∧
      (UInt64.toNat 20 = 20) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have places : ∀ i < 8, UInt64.toNat (28 + 8 * UInt64.ofNat i) = 28 + 8 * i := by decide
  have p0 : UInt64.toNat 28 = 28 + 8 * 0 := rfl
  have p1 : UInt64.toNat 36 = 28 + 8 * 1 := rfl
  have p2 : UInt64.toNat 44 = 28 + 8 * 2 := rfl
  have p3 : UInt64.toNat 52 = 28 + 8 * 3 := rfl
  have p4 : UInt64.toNat 60 = 28 + 8 * 4 := rfl
  have p5 : UInt64.toNat 68 = 28 + 8 * 5 := rfl
  have p6 : UInt64.toNat 76 = 28 + 8 * 6 := rfl
  have p7 : UInt64.toNat 84 = 28 + 8 * 7 := rfl
  simp only [at_.1, at_.2.1, at_.2.2.1, at_.2.2.2.1, at_.2.2.2.2, p0, p1, p2, p3, p4, p5, p6, p7, and_assoc,
    exists_and_left, exists_eq_left']
  have low : byteArrayReadU64 x.ix 4 ≤ BPS_DEN → ∀ f, quoteFits (byteArrayReadU64 x.ix 4) (byteArrayReadU64 x.ix 12) f =
      true ↔ f.toNat * (byteArrayReadU64 x.ix 12).toNat + (byteArrayReadU64 x.ix 4).toNat < 2 ^ 64 :=
    fun h f => quoteFits_iff _ _ _ h
  have one : 1 ≤ (byteArrayRead x.ix 2).toUInt64 ↔ 1 ≤ byteArrayRead x.ix 2 := by
    rw [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64]; rfl
  have eight : (byteArrayRead x.ix 2).toUInt64 ≤ 8 ↔ byteArrayRead x.ix 2 ≤ 8 := by
    rw [UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64]; rfl
  have listed : ∀ (i : UInt64) (id : UInt64),
      decide (i < (byteArrayRead x.ix 2).toUInt64) = (id != 0) ↔ (i.toNat < (byteArrayRead x.ix 2).toNat ↔ id ≠ 0) := by
    intro i id
    rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]
  have split8 : ∀ P : Nat → Prop, (∀ i < 8, P i) ↔
      P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
    intro P
    constructor
    · intro h
      exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
        h 6 (by omega), h 7 (by omega)⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i small
      rcases i with _|_|_|_|_|_|_|_|i <;> first | assumption | omega
  unfold Fresh madeOf marketOf
  dsimp only
  rw [split8, one, eight]
  simp only [listed, show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl,
    show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 3 = 3 from rfl, show UInt64.toNat 4 = 4 from rfl,
    show UInt64.toNat 5 = 5 from rfl, show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 7 = 7 from rfl]
  constructor
  · rintro ⟨n1, n8, paused, half, impact, fill, fits, m0, m1, m2, m3, m4, m5, m6, m7, is⟩
    exact ⟨⟨n1, n8, paused, half, impact, fill, (low half _).mp fits, m0, m1, m2, m3, m4, m5, m6, m7⟩, is.symm⟩
  · rintro ⟨⟨n1, n8, paused, half, impact, fill, fits, m0, m1, m2, m3, m4, m5, m6, m7⟩, is⟩
    exact ⟨n1, n8, paused, half, impact, fill, (low half _).mpr fits, m0, m1, m2, m3, m4, m5, m6, m7, is.symm⟩

end Percolator.PropAmm.Steps

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem made_iff (r b : Context) : (initHandler.compute r 0).eval = .ok b ↔ b = r := by
  change Except.ok r = Except.ok b ↔ _
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

/-- The writes of an `InitPropAmm`: the quotes' words, then the context. -/
def written (r : Context) : Contract.Words := zeroList 16 16 0 ++ (Context.init r).words

theorem init_words (r b : Context) (now : UInt64) : (initHandler.fields 0 r now b).words = written b := rfl

theorem marked_miss (r : Context) (j : Nat) (low : 16 ≤ j) (high : j + 8 ≤ 144) :
    TypedRecord.Miss (Context.init r).words j 8 := by
  intro w m
  simp [Context.init, Context.set, Context.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
  repeat' rcases m with rfl | m
  all_goals first | (subst m; simp; omega) | (simp; omega)

theorem written_fits (r : Context) : Contract.Fits 272 (written r) := by
  intro f member
  rcases List.mem_append.mp member with m | m
  · exact (show ∀ f ∈ zeroList 16 16 0, f.1.toNat + 8 ≤ 272 by decide) f m
  · simp [Context.init, Context.set, Context.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
    repeat' rcases m with rfl | m
    all_goals first | (subst m; simp) | simp

theorem init_safe : initHandler.toUpdateN.Safe := by
  refine initHandler.safe (tSpecs := fun _ => freshSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 272 (written b)
  exact written_fits b

theorem init_bounded : initHandler.toUpdateN.Bounded := by
  refine initHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 272 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have has : ∀ n : Nat, n ≤ 92 → n ≤ x.ix.size := fun n h => Nat.le_trans h long
    have slot : ∀ (i count id : UInt64), (marketSlot i count id).bounded x := fun _ _ _ =>
      bind_bounded _ _ x trivial fun _ _ => trivial
    unfold initHandler
    dsimp only
    repeat' first
      | exact trivial
      | exact slot _ _ _
      | refine bind_bounded _ _ x (has _ (by decide)) fun _ _ => ?_
      | refine bind_bounded _ _ x (slot _ _ _) fun _ _ => ?_
      | refine bind_bounded _ _ x trivial fun _ _ => ?_

/-- The two accounts' checks, in the words of the promise. -/
theorem init_specs (d : Audit.Init) :
    (∀ p ∈ initHandler.specs, p.2.Sat d.inputs p.1) ↔
      (metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid 272 0) ∧
        d.key 1 ∈ d.sg := by
  have zero : freshSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid 272 0 := by
    refine (d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩⟩
  have one : ({ signer := true } : AccountSpec (Fin 2)).Sat d.inputs (1 : Fin 2) ↔ d.key 1 ∈ d.sg := by
    refine (d.sat_plain 1 _ rfl rfl rfl rfl rfl).trans ⟨fun h => h.2 rfl, fun h => ⟨fun w => ?_, fun _ => h⟩⟩
    cases w
  simp only [initHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, zero, one]

theorem init_exactly : Audit.Init.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table init_row h unique)

/-- A word among the quotes is zero after the writes. -/
theorem quote_zeroed (data : ByteArray) (size : data.size = 272) (r : Context) (i : Nat) (small : i < 16) :
    byteArrayReadU64 (applyWordsBytes data (written r)) (16 + 8 * i) = 0 := by
  have parts : ∀ i < 16, zeroList 16 16 0 = (zeroList 16 16 0).take i ++
        (16 + 8 * UInt64.ofNat i, 0) :: (zeroList 16 16 0).drop (i + 1) := by decide
  have later : ∀ i < 16, TypedRecord.Miss ((zeroList 16 16 0).drop (i + 1)) (16 + 8 * i) 8 := by
    unfold TypedRecord.Miss
    decide
  have place : ∀ i < 16, (16 + 8 * UInt64.ofNat i).toNat = 16 + 8 * i := by decide
  unfold written
  rw [DslLifecycle.applyWordsBytes_append,
    TypedRecord.read64_miss _ _ _ (marked_miss r _ (by omega) (by omega)), parts i small,
    DslLifecycle.applyWordsBytes_append]
  change byteArrayReadU64 (applyWordsBytes (TypedRecord.store _ (16 + 8 * UInt64.ofNat i).toNat 0) _) _ = 0
  rw [TypedRecord.read64_miss _ _ _ (later i small), place i small]
  exact TypedRecord.read64_in _ _ _ (by rw [DslLifecycle.applyWordsBytes_size, size]; omega)

theorem init_both (d : Audit.Init) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have met := d.met (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  have long := long_of_ok d (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨accept, rfl⟩ := (init_read _ v).mp read
  have same := (made_iff _ _).mp computed
  subst same
  obtain ⟨one, eight, paused, half, low, fill, fits, listed⟩ := accept
  obtain ⟨⟨writes, signs, record⟩, ownerSigns⟩ := (init_specs d).mp specs
  have ran := d.row table init_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  obtain ⟨_, v', new', _, -, read', computed', -, silent, wrote⟩ :=
    Handler.ran_quiet (fun _ => initHandler) init_safe init_bounded (fun _ _ _ _ => rfl) d.fits ran (by decide)
  have vv : v' = madeOf d.inputs := Except.ok.inj (read'.symm.trans read)
  subst vv
  have nn := (made_iff _ _).mp computed'
  subst nn
  have listed' : (d.key 0, written (madeOf d.inputs)) ∈
      List.ofFn fun i : Fin 1 => (d.key (initHandler.targets i),
        (initHandler.fields i (madeOf d.inputs) d.c.slot (madeOf d.inputs)).words) :=
    List.mem_ofFn.mpr ⟨0, rfl⟩
  have live := record.1
  have data := d.newData ok wrote listed' (List.not_mem_nil) live (R := ByteArray) id
  have only := d.onlyData ok wrote listed' (List.not_mem_nil) live (R := ByteArray) id
  have others : d.OnlyChanges [d.key 0] := by
    refine d.onlyChanges wrote (fun p member => ?_) (fun _ m => nomatch m)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact List.mem_singleton.mpr rfl
  have size : (d.c.acctOrEmpty (d.key 0)).data.size = 272 := record.2.2.1
  refine ⟨⟨count, distinct, long, signs, writes, record, ownerSigns, paused, one, eight, half, low, fill, fits,
    listed⟩, ?_, only, others, silent⟩
  have bytes : d.context.new.data = applyWordsBytes d.context.old.data (written (madeOf d.inputs)) :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  have size' : d.context.old.data.size = 272 := size
  unfold Audit.Init.Effect
  dsimp only
  rw [bytes]
  refine ⟨?_, ?_, fun i small => quote_zeroed _ size' _ i small⟩
  · unfold written
    rw [DslLifecycle.applyWordsBytes_append]
    exact Context.init_marker _ _ (by rw [DslLifecycle.applyWordsBytes_size, size']; decide)
  · unfold written
    rw [DslLifecycle.applyWordsBytes_append]
    show Context.readBytes _ = _
    rw [Context.readBytes_init _ _ (by rw [DslLifecycle.applyWordsBytes_size, size']; decide)]
    rfl

theorem init_works (d : Audit.Init) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, signs, writes, record, ownerSigns, paused, one, eight, half, low, fill, fits,
    listed⟩ := al
  refine d.meets (fun _ => initHandler) table init_row init_safe init_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  have accept : Fresh d.inputs := ⟨one, eight, paused, half, low, fill, fits, listed⟩
  exact ⟨count, distinct, (init_specs d).mpr ⟨⟨writes, signs, record⟩, ownerSigns⟩, madeOf d.inputs, madeOf d.inputs,
    (init_read _ _).mpr ⟨accept, rfl⟩, (made_iff _ _).mpr rfl⟩

theorem initExactlyWhenAllowed : Audit.InitExactlyWhenAllowed :=
  ⟨init_exactly, fun d => ⟨fun ok => (init_both d ok).1, init_works d⟩⟩

theorem initEffect : Audit.InitEffect := fun d ok => (init_both d ok).2

/-! ### A setup that works -/

/-- An untouched account of the program. -/
def blankAcct : ChainAcct := ⟨contextKey, progKey, 1, ⟨⟨List.replicate 272 0⟩⟩, false⟩

/-- One market, number 7: spread 10 bps, impact 0, fill limit 100, not paused. -/
def initIx : ByteArray :=
  ⟨#[0, 0, 1, 0] ++ (u64ToLeBytes 10).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 100).toArray ++
    (u64ToLeBytes 7).toArray ++ (List.replicate 56 0).toArray⟩

def setup : Audit.Init where
  c := WitnessAuto.mkChain 10 [blankAcct, ownerAcct]
  pid := progKey
  sg := [contextKey, ownerKey]
  ix := initIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide +kernel) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : ((WitnessAuto.mkChain 10 [blankAcct, ownerAcct]).acctOrEmpty m.key).data.size ≤ 10_000)
      (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

theorem setup_allowed : setup.Allowed := by
  unfold Audit.Init.Allowed Attempt.Distinct IsRecord
  refine ⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, ⟨by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, .tail _ (.head _), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem someInitSucceeds : Audit.SomeInitSucceeds := ⟨setup, init_works setup setup_allowed⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
