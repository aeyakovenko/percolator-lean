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

theorem onlyFourCalls : Audit.OnlyFourCalls := by
  intro op d four ok
  have ran := d.ran ok
  have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls := table ▸ ran
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran unique
  rw [d.opcode.2] at member
  have listed := List.mem_map_of_mem (f := Prod.fst) member
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by simpa [rows] using listed
  rcases this with rfl | rfl | rfl | rfl <;> exact absurd four (by decide)

theorem emptyRefused : Audit.EmptyRefused := by
  intro c c' ms sg ix pid bounds ran
  exact (Ran.row bounds (table ▸ ran) unique).1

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
abbrev slotOf (ix : ByteArray) (i : Nat) : UInt64 := byteArrayReadU64 ix (28 + 8 * i)

/-- Adapter slot `i` of the instruction. -/
abbrev adapterSlot (ix : ByteArray) (i : Nat) : Pubkey := byteArrayReadPubkey ix (148 + 32 * i)

/-- What the instruction asks to be written. -/
def madeOf (x : Inputs (Fin 2)) : Made :=
  ⟨{ status := 0, seq := 0, owner := x.key 1, halfSpreadBps := byteArrayReadU64 x.ix 4,
     impactBps := byteArrayReadU64 x.ix 12, maxFillQty := byteArrayReadU64 x.ix 20,
     paused := byteArrayRead x.ix 1, allowedCount := byteArrayRead x.ix 2, unused1 := 0, unused2 := 0, unused3 := 0,
     market0 := slotOf x.ix 0, market1 := slotOf x.ix 1, market2 := slotOf x.ix 2, market3 := slotOf x.ix 3,
     market4 := slotOf x.ix 4, market5 := slotOf x.ix 5, market6 := slotOf x.ix 6, market7 := slotOf x.ix 7,
     maxAge := byteArrayReadU64 x.ix 92, maxConfBps := byteArrayReadU64 x.ix 100,
     staleCentiBps := byteArrayReadU64 x.ix 108, adapterProg := byteArrayReadPubkey x.ix 116 },
    adapterSlot x.ix 0, adapterSlot x.ix 1, adapterSlot x.ix 2, adapterSlot x.ix 3, adapterSlot x.ix 4,
    adapterSlot x.ix 5, adapterSlot x.ix 6, adapterSlot x.ix 7⟩

/-- The checks of the read, with the list as the program walks it: slot by slot, against the earlier ones. -/
def Fresh (x : Inputs (Fin 2)) : Prop :=
  let n := byteArrayRead x.ix 2
  1 ≤ n ∧ n ≤ 8 ∧ byteArrayRead x.ix 1 ≤ 1 ∧ byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧
    byteArrayReadU64 x.ix 12 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 x.ix 20 ∧ 0 < byteArrayReadU64 x.ix 92 ∧
    byteArrayReadU64 x.ix 100 ≤ BPS_DEN ∧
    NeverOverflows (byteArrayReadU64 x.ix 4) (byteArrayReadU64 x.ix 12) (byteArrayReadU64 x.ix 20)
      (byteArrayReadU64 x.ix 92) (byteArrayReadU64 x.ix 108) ∧
    (∀ i < 8, i < n.toNat ↔ slotOf x.ix i ≠ 0) ∧
    ∀ i < 8, slotOf x.ix i = 0 ∨ ∀ j < i, slotOf x.ix i ≠ slotOf x.ix j

theorem init_read (x : Inputs (Fin 2)) (v : Made) :
    initHandler.read.eval x = .ok v ↔ Fresh x ∧ v = madeOf x := by
  unfold initHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, readKey, marketSlot, argPubkey]
  have at_ : (UInt64.toNat 1 = 1) ∧ (UInt64.toNat 2 = 2) ∧ (UInt64.toNat 4 = 4) ∧ (UInt64.toNat 12 = 12) ∧
      (UInt64.toNat 20 = 20) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have rest : (UInt64.toNat 92 = 92) ∧ (UInt64.toNat 100 = 100) ∧ (UInt64.toNat 108 = 108) ∧
      (UInt64.toNat 116 = 116) := ⟨rfl, rfl, rfl, rfl⟩
  have m : (UInt64.toNat 28 = 28 + 8 * 0) ∧ (UInt64.toNat 36 = 28 + 8 * 1) ∧ (UInt64.toNat 44 = 28 + 8 * 2) ∧
      (UInt64.toNat 52 = 28 + 8 * 3) ∧ (UInt64.toNat 60 = 28 + 8 * 4) ∧ (UInt64.toNat 68 = 28 + 8 * 5) ∧
      (UInt64.toNat 76 = 28 + 8 * 6) ∧ (UInt64.toNat 84 = 28 + 8 * 7) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a : (UInt64.toNat 148 = 148 + 32 * 0) ∧ (UInt64.toNat 180 = 148 + 32 * 1) ∧
      (UInt64.toNat 212 = 148 + 32 * 2) ∧ (UInt64.toNat 244 = 148 + 32 * 3) ∧ (UInt64.toNat 276 = 148 + 32 * 4) ∧
      (UInt64.toNat 308 = 148 + 32 * 5) ∧ (UInt64.toNat 340 = 148 + 32 * 6) ∧ (UInt64.toNat 372 = 148 + 32 * 7) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [at_.1, at_.2.1, at_.2.2.1, at_.2.2.2.1, at_.2.2.2.2, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2,
    m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1, m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2,
    a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2,
    and_assoc, exists_and_left, exists_eq_left']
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
  unfold Fresh madeOf
  dsimp only
  rw [split8, split8 (fun i => slotOf x.ix i = 0 ∨ _), one, eight]
  simp only [listed, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, implies_true, true_and, or_true,
    and_assoc, show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl,
    show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 3 = 3 from rfl, show UInt64.toNat 4 = 4 from rfl,
    show UInt64.toNat 5 = 5 from rfl, show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 7 = 7 from rfl]
  constructor
  · rintro ⟨n1, n8, paused, half, impact, fill, age, conf, fits, l0, l1, d1, l2, d2, l3, d3, l4, d4, l5, d5, l6, d6,
      l7, d7, is⟩
    exact ⟨n1, n8, paused, half, impact, fill, age, conf, (settings_iff _ _ _ _ _ half impact).mp fits,
      l0, l1, l2, l3, l4, l5, l6, l7, d1, d2, d3, d4, d5, d6, d7, is.symm⟩
  · rintro ⟨n1, n8, paused, half, impact, fill, age, conf, fits, l0, l1, l2, l3, l4, l5, l6, l7, d1, d2, d3, d4,
      d5, d6, d7, is⟩
    exact ⟨n1, n8, paused, half, impact, fill, age, conf, (settings_iff _ _ _ _ _ half impact).mpr fits, l0, l1, d1,
      l2, d2, l3, d3, l4, d4, l5, d5, l6, d6, l7, d7, is.symm⟩

end Percolator.PropAmm.Steps

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem made_iff (r b : Made) : (initHandler.compute r 0).eval = .ok b ↔ b = r := by
  change Except.ok r = Except.ok b ↔ _
  exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]⟩

/-! ### The writes, and what reads back from them -/

/-- `n` words from byte `base` on. -/
def run (base n : Nat) (v : Nat → UInt64) : Contract.Words :=
  (List.range n).map fun k => (UInt64.ofNat (base + 8 * k), v k)

theorem run_miss (base n : Nat) (v : Nat → UInt64) (small : base + 8 * n < 2 ^ 64) (j w : Nat)
    (away : j + w ≤ base ∨ base + 8 * n ≤ j) : TypedRecord.Miss (run base n v) j w := by
  intro word member
  obtain ⟨k, below, rfl⟩ := List.mem_map.mp member
  have := List.mem_range.mp below
  have place : (UInt64.ofNat (base + 8 * k)).toNat = base + 8 * k :=
    UInt64.toNat_ofNat_of_lt' (show base + 8 * k < 2 ^ 64 by omega)
  dsimp only
  rw [place]
  omega

theorem run_read (data : ByteArray) (base : Nat) (v : Nat → UInt64) (n m : Nat) (below : m < n)
    (fits : base + 8 * n ≤ data.size) (small : base + 8 * n < 2 ^ 64) :
    byteArrayReadU64 (applyWordsBytes data (run base n v)) (base + 8 * m) = v m := by
  induction n with
  | zero => omega
  | succ n ih =>
    have last : run base (n + 1) v = run base n v ++ [(UInt64.ofNat (base + 8 * n), v n)] := by
      unfold run
      rw [List.range_succ, List.map_append]
      rfl
    have place : (UInt64.ofNat (base + 8 * n)).toNat = base + 8 * n :=
      UInt64.toNat_ofNat_of_lt' (show base + 8 * n < 2 ^ 64 by omega)
    rw [last, DslLifecycle.applyWordsBytes_append]
    change byteArrayReadU64 (applyWordsBytes (TypedRecord.store _ (UInt64.ofNat (base + 8 * n)).toNat (v n)) []) _ = _
    rw [place]
    by_cases here : m = n
    · subst here
      exact TypedRecord.read64_in _ _ _ (by rw [DslLifecycle.applyWordsBytes_size]; omega)
    · have missed : TypedRecord.Miss [(UInt64.ofNat (base + 8 * n), v n)] (base + 8 * m) 8 := by
        intro word member
        rw [List.mem_singleton.mp member]
        dsimp only
        rw [place]
        omega
      have := TypedRecord.read64_miss (applyWordsBytes data (run base n v)) _ _ missed
      change byteArrayReadU64 (TypedRecord.store _ (UInt64.ofNat (base + 8 * n)).toNat (v n)) _ = _ at this
      rw [place] at this
      exact this.trans (ih (by omega) (by omega) (by omega))

/-- The eight adapters' words. -/
def adapterWords (r : Made) : Contract.Words :=
  (LeanSVM.Writes.putPubkey 328 r.a0 <| LeanSVM.Writes.putPubkey 360 r.a1 <| LeanSVM.Writes.putPubkey 392 r.a2 <|
    LeanSVM.Writes.putPubkey 424 r.a3 <| LeanSVM.Writes.putPubkey 456 r.a4 <| LeanSVM.Writes.putPubkey 488 r.a5 <|
    LeanSVM.Writes.putPubkey 520 r.a6 <| LeanSVM.Writes.putPubkey 552 r.a7 Writes.nil).words

/-- The writes of an `InitPropAmm`: the quotes' words, the noted prices, the adapters, then the context. -/
def written (r : Made) : Contract.Words :=
  Writes.zeroWordList 16 16 [] ++ (Writes.zeroWordList 584 24 [] ++ (adapterWords r ++ (Context.init r.record).words))

theorem init_words (r b : Made) (now : UInt64) : (initHandler.fields 0 r now b).words = written b := rfl

theorem quotes_run : Writes.zeroWordList 16 16 [] = run 16 16 (fun _ => 0) := by decide

theorem notes_run : Writes.zeroWordList 584 24 [] = run 584 24 (fun _ => 0) := by decide

theorem adapters_run (x : Inputs (Fin 2)) :
    adapterWords (madeOf x) = run 328 32 (fun m => byteArrayReadU64 x.ix (148 + 8 * m)) := rfl

theorem context_miss (r : Context) (j : Nat) (away : 16 ≤ j ∧ j + 8 ≤ 144 ∨ 328 ≤ j) :
    TypedRecord.Miss (Context.init r).words j 8 := by
  intro w m
  simp [Context.init, Context.set, Context.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
  repeat' rcases m with rfl | m
  all_goals first | (subst m; simp; omega) | (simp; omega)

theorem written_fits (r : Made) : Contract.Fits 776 (written r) := by
  intro f member
  rcases List.mem_append.mp member with m | m
  · exact (show ∀ f ∈ Writes.zeroWordList 16 16 [], f.1.toNat + 8 ≤ 776 by decide) f m
  rcases List.mem_append.mp m with m | m
  · exact (show ∀ f ∈ Writes.zeroWordList 584 24 [], f.1.toNat + 8 ≤ 776 by decide) f m
  rcases List.mem_append.mp m with m | m
  · simp [adapterWords, LeanSVM.Writes.putPubkey, LeanSVM.Writes.putPubkeyWords, LeanSVM.Writes.put,
      LeanSVM.Writes.nil] at m
    repeat' rcases m with rfl | m
    all_goals first | (subst m; simp) | simp
  · simp [Context.init, Context.set, Context.Put.writes, LeanSVM.Writes.put, LeanSVM.Writes.nil] at m
    repeat' rcases m with rfl | m
    all_goals first | (subst m; simp) | simp

theorem init_safe : initHandler.toUpdateN.Safe := by
  refine initHandler.safe (tSpecs := fun _ => freshSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl) (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 776 (written b)
  exact written_fits b

theorem init_bounded : initHandler.toUpdateN.Bounded := by
  refine initHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [initHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 776 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have has : ∀ n : Nat, n ≤ 404 → n ≤ x.ix.size := fun n h => Nat.le_trans h long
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
      (metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid 776 0) ∧
        d.key 1 ∈ d.sg := by
  have zero : freshSpec.Sat d.inputs (0 : Fin 2) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧ IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid 776 0 := by
    refine (d.sat_record 0 freshSpec rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun h => ⟨h.1 rfl, h.2.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩⟩
  have one : ({ signer := true } : AccountSpec (Fin 2)).Sat d.inputs (1 : Fin 2) ↔ d.key 1 ∈ d.sg := by
    refine (d.sat_plain 1 _ rfl rfl rfl rfl rfl).trans ⟨fun h => h.2 rfl, fun h => ⟨fun w => ?_, fun _ => h⟩⟩
    cases w
  simp only [initHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, zero, one]

theorem init_exactly : Audit.Init.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table init_row h unique)

/-- The page's two sentences about the list are the program's walk along it. -/
theorem list_iff (m : Nat → UInt64) (n : Nat) (few : n ≤ 8) (ends : ∀ i < 8, i < n ↔ m i ≠ 0) :
    (∀ i < 8, m i = 0 ∨ ∀ j < i, m i ≠ m j) ↔ ∀ i < n, ∀ j < n, m i = m j → i = j := by
  constructor
  · intro walk i hi j hj same
    have live : ∀ k < n, m k ≠ 0 := fun k hk => (ends k (by omega)).mp hk
    rcases Nat.lt_trichotomy i j with less | equal | more
    · rcases walk j (by omega) with zero | apart
      · exact absurd zero (live j hj)
      · exact absurd same.symm (apart i less)
    · exact equal
    · rcases walk i (by omega) with zero | apart
      · exact absurd zero (live i hi)
      · exact absurd same (apart j more)
  · intro once i hi
    by_cases zero : m i = 0
    · exact .inl zero
    refine .inr fun j hj same => ?_
    have inside := (ends i hi).mpr zero
    have := once i inside j (by omega) same
    omega

theorem init_allowed (d : Audit.Init) (long : 404 ≤ d.ix.size)
    (count : d.metas.length = 2) (distinct : d.Distinct) :
    d.Allowed ↔ (metaIsWritable d.metas (d.key 0) = true ∧ d.key 0 ∈ d.sg ∧
        IsRecord (d.c.acctOrEmpty (d.key 0)) d.pid 776 0) ∧ d.key 1 ∈ d.sg ∧ Fresh d.inputs := by
  have walk : d.count ≤ 8 → (∀ i < 8, i < d.count.toNat ↔ d.market i ≠ 0) →
      ((∀ i < 8, d.market i = 0 ∨ ∀ j < i, d.market i ≠ d.market j) ↔
        ∀ i < d.count.toNat, ∀ j < d.count.toNat, d.market i = d.market j → i = j) :=
    fun few ends => list_iff d.market _ (UInt8.le_iff_toNat_le.mp few) ends
  constructor
  · rintro ⟨-, -, -, signs, writes, record, owner, paused, one, eight, half, low, fill, never, age, conf, ends, once⟩
    exact ⟨⟨writes, signs, record⟩, owner, one, eight, paused, half, low, fill, age, conf, never, ends,
      (walk eight ends).mpr once⟩
  · rintro ⟨⟨writes, signs, record⟩, owner, one, eight, paused, half, low, fill, age, conf, never, ends, once⟩
    exact ⟨count, distinct, long, signs, writes, record, owner, paused, one, eight, half, low, fill, never, age, conf,
      ends, (walk eight ends).mp once⟩

theorem init_both (d : Audit.Init) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have met := d.met (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  have long : 404 ≤ d.ix.size :=
    long_of_ok d (fun _ => initHandler) table init_row init_safe init_bounded ok (by decide) unique
  obtain ⟨count, distinct, specs, v, new, read, computed⟩ := met
  obtain ⟨accept, rfl⟩ := (init_read _ v).mp read
  have same := (made_iff _ _).mp computed
  subst same
  obtain ⟨⟨writes, signs, record⟩, ownerSigns⟩ := (init_specs d).mp specs
  have allowed : d.Allowed :=
    (init_allowed d long count distinct).mpr ⟨⟨writes, signs, record⟩, ownerSigns, accept⟩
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
  refine ⟨allowed, ?_, only, others, silent⟩
  have size : d.context.old.data.size = 776 := record.2.2.1
  have bytes : d.context.new.data = applyWordsBytes d.context.old.data (written (madeOf d.inputs)) :=
    (congrArg ChainAcct.data data).trans (afterWrites_data _ _)
  unfold Audit.Init.Effect
  dsimp only
  rw [bytes]
  unfold written
  rw [DslLifecycle.applyWordsBytes_append, DslLifecycle.applyWordsBytes_append,
    DslLifecycle.applyWordsBytes_append, quotes_run, notes_run, adapters_run]
  generalize firstIs : applyWordsBytes d.context.old.data (run 16 16 fun _ => 0) = first
  generalize secondIs : applyWordsBytes first (run 584 24 fun _ => 0) = second
  generalize thirdIs : applyWordsBytes second (run 328 32 fun m => byteArrayReadU64 d.inputs.ix (148 + 8 * m)) = third
  have firstSize : first.size = 776 := by rw [← firstIs, DslLifecycle.applyWordsBytes_size, size]
  have secondSize : second.size = 776 := by rw [← secondIs, DslLifecycle.applyWordsBytes_size, firstSize]
  have thirdSize : third.size = 776 := by rw [← thirdIs, DslLifecycle.applyWordsBytes_size, secondSize]
  have below : ∀ j, 16 ≤ j ∧ j + 8 ≤ 144 ∨ 328 ≤ j →
      byteArrayReadU64 (applyWordsBytes third (Context.init (madeOf d.inputs).record).words) j =
        byteArrayReadU64 third j :=
    fun j away => TypedRecord.read64_miss _ _ _ (context_miss _ j away)
  have noAdapter : ∀ j, j + 8 ≤ 328 ∨ 584 ≤ j → byteArrayReadU64 third j = byteArrayReadU64 second j := by
    intro j away
    rw [← thirdIs]
    exact TypedRecord.read64_miss _ _ _ (run_miss _ _ _ (by omega) _ _ (by omega))
  have noted : ∀ i < 24, byteArrayReadU64 second (584 + 8 * i) = 0 := by
    intro i hi
    rw [← secondIs]
    exact run_read first 584 _ 24 i hi (by omega) (by omega)
  have zeros : ∀ i < 24,
      byteArrayReadU64 (applyWordsBytes third (Context.init (madeOf d.inputs).record).words) (584 + 8 * i) = 0 :=
    fun i hi => by rw [below _ (.inr (by omega)), noAdapter _ (.inr (by omega)), noted i hi]
  refine ⟨Context.init_marker _ _ (by rw [thirdSize]; decide), ?_, fun i small => ?_, fun i small => ?_⟩
  · show Context.readBytes _ = _
    rw [Context.readBytes_init _ _ (by rw [thirdSize]; decide)]
    rfl
  · rw [below _ (.inl (by omega)), noAdapter _ (.inl (by omega)), ← secondIs,
      TypedRecord.read64_miss _ _ _ (run_miss 584 24 _ (by omega) _ _ (.inl (by omega))), ← firstIs]
    exact run_read _ 16 _ 16 i small (by omega) (by omega)
  · have word : ∀ k < 4, byteArrayReadU64 (applyWordsBytes third (Context.init (madeOf d.inputs).record).words)
        (328 + 32 * i + 8 * k) = byteArrayReadU64 d.ix (148 + 32 * i + 8 * k) := by
      intro k hk
      rw [below _ (.inr (by omega)), ← thirdIs,
        show 328 + 32 * i + 8 * k = 328 + 8 * (4 * i + k) by omega,
        run_read second 328 _ 32 (4 * i + k) (by omega) (by omega) (by omega),
        show 148 + 8 * (4 * i + k) = 148 + 32 * i + 8 * k by omega]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · have w0 := word 0 (by omega)
      have w1 := word 1 (by omega)
      have w2 := word 2 (by omega)
      have w3 := word 3 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul] at w0 w1 w2 w3
      unfold adapterOf Audit.Init.adapter byteArrayReadPubkey
      rw [w0, w1, w2, w3]
    · exact zeros i (by omega)
    · have := zeros (8 + i) (by omega)
      rwa [show 584 + 8 * (8 + i) = 648 + 8 * i by omega] at this
    · have := zeros (16 + i) (by omega)
      rwa [show 584 + 8 * (16 + i) = 712 + 8 * i by omega] at this

theorem init_works (d : Audit.Init) (al : d.Allowed) : d.ok := by
  have count : d.metas.length = 2 := al.1
  have distinct := al.2.1
  have long : 404 ≤ d.ix.size := al.2.2.1
  obtain ⟨⟨writes, signs, record⟩, ownerSigns, accept⟩ := (init_allowed d long count distinct).mp al
  refine d.meets (fun _ => initHandler) table init_row init_safe init_bounded (fun _ _ _ => rfl)
    (fun _ m => nomatch m) long ?_ (by decide) unique
  exact ⟨count, distinct, (init_specs d).mpr ⟨⟨writes, signs, record⟩, ownerSigns⟩, madeOf d.inputs, madeOf d.inputs,
    (init_read _ _).mpr ⟨accept, rfl⟩, (made_iff _ _).mpr rfl⟩

theorem initExactlyWhenAllowed : Audit.InitExactlyWhenAllowed :=
  ⟨init_exactly, fun d => ⟨fun ok => (init_both d ok).1, init_works d⟩⟩

theorem initEffect : Audit.InitEffect := fun d ok => (init_both d ok).2

/-! ### A setup that works -/

/-- An untouched account of the program. -/
def blankAcct : ChainAcct := ⟨contextKey, progKey, 1, ⟨⟨List.replicate 776 0⟩⟩, false⟩

/-- One market, number 7, with adapter `⟨9, 9, 9, 9⟩` of program `⟨8, 8, 8, 8⟩`: spread 2 bps, impact 0, fill limit
100, age limit 60, confidence 100 bps, age part 0.5 bps, not paused. -/
def initIx : ByteArray :=
  ⟨⟨[0, 0, 1, 0] ++ u64ToLeBytes 2 ++ u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ u64ToLeBytes 7 ++ List.replicate 56 0 ++
    u64ToLeBytes 60 ++ u64ToLeBytes 100 ++ u64ToLeBytes 50 ++ pubkeyToBytes ⟨8, 8, 8, 8⟩ ++
    pubkeyToBytes ⟨9, 9, 9, 9⟩ ++ List.replicate 224 0⟩⟩

/-- A plain adapter of that program for market 7, with a Pyth price of 1000000 published at unix time 1000. -/
def adapterAcct : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨8, 8, 8, 8⟩, 1, ⟨⟨u32ToLeBytes Oracle.Rec.Adapter.marker ++ [0, 1, 0, 0] ++ List.replicate 312 0 ++
    u64ToLeBytes 1 ++ List.replicate 8 0 ++ u64ToLeBytes 1000000 ++ List.replicate 8 0 ++ u64ToLeBytes 1000 ++
    List.replicate 96 0 ++ u64ToLeBytes 7⟩⟩, false⟩

def setup : Audit.Init where
  c := WitnessAuto.mkChain 10 [blankAcct, ownerAcct, adapterAcct]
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
      decide +kernel :
        ((WitnessAuto.mkChain 10 [blankAcct, ownerAcct, adapterAcct]).acctOrEmpty m.key).data.size ≤ 10_000)
      (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

theorem setup_allowed : setup.Allowed := by
  unfold Audit.Init.Allowed Attempt.Distinct IsRecord NeverOverflows
  refine ⟨rfl, ?c1, ?c2, ?c3, rfl, ⟨?r1, ?r2, ?r3, ?r4⟩, ?c4, ?c5, ?c6, ?c7, ?c8, ?c9, ?c10, ?c11, ?c12, ?c13,
    ?c14, ?c15⟩
  case c1 => decide +kernel
  case c2 => decide +kernel
  case c3 => exact .head _
  case r1 => decide +kernel
  case r2 => decide +kernel
  case r3 => decide +kernel
  case r4 => decide +kernel
  case c4 => exact .tail _ (.head _)
  case c5 => decide +kernel
  case c6 => decide +kernel
  case c7 => decide +kernel
  case c8 => decide +kernel
  case c9 => decide +kernel
  case c10 => decide +kernel
  case c11 => decide +kernel
  case c12 => decide +kernel
  case c13 => decide +kernel
  case c14 => decide +kernel
  case c15 =>
    intro i hi j hj _
    have one : setup.count.toNat = 1 := by decide +kernel
    omega

theorem someInitSucceeds : Audit.SomeInitSucceeds := ⟨setup, init_works setup setup_allowed⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
