import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.PropAmm.QuoteProof
import Percolator.LimitBook.FillView
import Percolator.Matchers.Proofs.Declared

/-! # The PropAMM's quote: its read, and the loop on bytes -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch LeanSVM.Verify.StepHandler Percolator Percolator.PropAmm
  Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss)
open Percolator.Declared

namespace Percolator.PropAmm.Steps

/-- What the quote's read gives. -/
def quotingOf (ix : ByteArray) : Quoting := ⟨byteArrayReadU64 ix 8, (byteArrayRead ix 1).toUInt64⟩

theorem quote_read (x : Inputs (Fin 3)) (a : Quoting) :
    quoteHandler.read.eval x = .ok a ↔
      (view (x.acct 0).data).paused = 0 ∧
      (1 ≤ (quotingOf x.ix).count ∧ (quotingOf x.ix).count ≤ 8 ∧
        16 + (quotingOf x.ix).count * 48 ≤ UInt64.ofNat x.ix.size) ∧
      ((view (x.acct 0).data).halfSpreadBps ≤ BPS_DEN ∧ 0 < (view (x.acct 0).data).maxFillQty) ∧
      quoteFits (view (x.acct 0).data).halfSpreadBps (view (x.acct 0).data).impactBps
        (view (x.acct 0).data).maxFillQty = true ∧ a = quotingOf x.ix := by
  unfold quoteHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, Context.q.paused, Context.q.maxFillQty, Context.q.halfSpreadBps,
    Context.q.impactBps]
  change (byteArrayRead (x.acct 0).data 200 = 0 ∧
    ((1 ≤ (quotingOf x.ix).count ∧ (quotingOf x.ix).count ≤ 8) ∧
      16 + (quotingOf x.ix).count * 48 ≤ UInt64.ofNat x.ix.size) ∧
    (byteArrayReadU64 (x.acct 0).data 176 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 (x.acct 0).data 192) ∧
    quoteFits (byteArrayReadU64 (x.acct 0).data 176) (byteArrayReadU64 (x.acct 0).data 184)
      (byteArrayReadU64 (x.acct 0).data 192) = true ∧ quotingOf x.ix = a) ↔ _
  rw [and_assoc (a := 1 ≤ (quotingOf x.ix).count)]
  exact ⟨fun ⟨p, c, m, f, e⟩ => ⟨p, c, m, f, e.symm⟩, fun ⟨p, c, m, f, e⟩ => ⟨p, c, m, f, e.symm⟩⟩

theorem count_toNat (ix : ByteArray) : (quotingOf ix).count.toNat = (byteArrayRead ix 1).toNat :=
  UInt8.toNat_toUInt64 _

/-- The number of asks, as a number. -/
theorem count_ok (ix : ByteArray) (small : ix.size < 2 ^ 64) :
    (1 ≤ (quotingOf ix).count ∧ (quotingOf ix).count ≤ 8 ∧ 16 + (quotingOf ix).count * 48 ≤ UInt64.ofNat ix.size) ↔
      1 ≤ (byteArrayRead ix 1).toNat ∧ (byteArrayRead ix 1).toNat ≤ 8 ∧
        16 + (byteArrayRead ix 1).toNat * 48 ≤ ix.size := by
  have byte : (byteArrayRead ix 1).toNat < 256 := UInt8.toNat_lt _
  have size : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat']; omega
  have all : (16 + (quotingOf ix).count * 48).toNat = 16 + (byteArrayRead ix 1).toNat * 48 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, count_toNat]
    simp only [UInt64.reduceToNat]
    omega
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, all, size, count_toNat]
  exact Iff.rfl

theorem quote_checked : StepHandler.Checked (fun _ => quoteHandler) (quoteLoop 0 Quoting.count) := by
  intro slot x a new sat read computed
  obtain ⟨-, counted, -, -, rfl⟩ := (quote_read x a).mp read
  obtain rfl : quotingOf x.ix = new := Except.ok.inj computed
  have size : UInt64.ofNat (x.acct 0).data.size = 272 := (sat _ (List.Mem.head _)).exactSize 272 rfl
  have eight : (quotingOf x.ix).count.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp counted.2.1
  refine ⟨size, eight, ?_⟩
  have low := UInt64.le_iff_toNat_le.mp counted.2.2
  have all : (16 + (quotingOf x.ix).count * 48).toNat = 16 + (quotingOf x.ix).count.toNat * 48 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    simp only [UInt64.reduceToNat]
    omega
  rw [all, UInt64.toNat_ofNat'] at low
  have := Nat.le_trans low (Nat.mod_le _ _)
  change 16 + 48 * (quotingOf x.ix).count.toNat ≤ x.ix.size
  omega

theorem quote_safe : quoteHandler.toUpdateN.Safe := by
  refine quoteHandler.safe (tSpecs := fun _ => contextSpec)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 272 (Context.set [.header 0, .seq b.number]).words
  exact Context.set_fits _ _ (Nat.le_refl _)

theorem quote_bounded : quoteHandler.toUpdateN.Bounded := by
  refine quoteHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [quoteHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 272 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 272 := (sat _ (List.Mem.head _)).exactSize 272 rfl
    have has : 2 ≤ x.ix.size := Nat.le_trans (by decide) long
    unfold quoteHandler
    dsimp only
    refine bind_bounded _ _ x (Context.fits_q.paused size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x has fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.halfSpreadBps size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.impactBps size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.maxFillQty size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    exact bind_bounded _ _ x trivial fun _ _ => trivial

/-! ### The loop on bytes -/

/-- The words of a quote lie between byte 16 and byte 144. -/
theorem quote_miss (j : UInt64) (small : j.toNat < 8) (q : UInt64 × UInt64) (off n : Nat)
    (away : off + n ≤ 16 + 16 * j.toNat ∨ 32 + 16 * j.toNat ≤ off) : Miss (quoteWords j q) off n := by
  intro w member
  have first : (16 + j * 16 : UInt64).toNat = 16 + 16 * j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    simp only [UInt64.reduceToNat]
    omega
  have second : (24 + j * 16 : UInt64).toNat = 24 + 16 * j.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    simp only [UInt64.reduceToNat]
    omega
  simp only [quoteWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · dsimp only; omega
  · dsimp only; omega

/-- A step reads of the context only the settings and the list. -/
theorem quoteE_same (ix t t' : ByteArray) (count : UInt64) (j : Nat) (byte : byteArrayRead t 201 = byteArrayRead t' 201)
    (list : ∀ k, byteArrayReadU64 t (208 + 8 * k) = byteArrayReadU64 t' (208 + 8 * k))
    (spread : byteArrayReadU64 t 176 = byteArrayReadU64 t' 176)
    (impact : byteArrayReadU64 t 184 = byteArrayReadU64 t' 184)
    (fill : byteArrayReadU64 t 192 = byteArrayReadU64 t' 192) : quoteE ix t count j = quoteE ix t' count j := by
  have listed : ∀ market, isListed t market = isListed t' market := by
    intro market
    unfold isListed
    simp only [byte, list]
  unfold quoteE
  simp only [byte, listed, spread, impact, fill]

/-- A step reads only the settings and the list: storing a quote changes nothing for the next steps. -/
theorem quoteE_stored (ix t : ByteArray) (count : UInt64) (k : Nat) (j : UInt64) (small : j.toNat < 8)
    (q : UInt64 × UInt64) :
    quoteE ix (applyWordsBytes t (quoteWords j q)) count k = quoteE ix t count k := by
  have word : ∀ off, 144 ≤ off → byteArrayReadU64 (applyWordsBytes t (quoteWords j q)) off = byteArrayReadU64 t off :=
    fun off h => TypedRecord.read64_miss _ _ _ (quote_miss j small q _ _ (.inr (by omega)))
  have byte : byteArrayRead (applyWordsBytes t (quoteWords j q)) 201 = byteArrayRead t 201 :=
    TypedRecord.read8_miss _ _ _ (quote_miss j small q _ _ (.inr (by omega)))
  exact quoteE_same _ _ _ _ _ byte (fun k => word _ (by omega)) (word 176 (by decide)) (word 184 (by decide))
    (word 192 (by decide))

/-- All asks have a quote, and `last` holds them. -/
def apply (t : ByteArray) (r : Nat → UInt64 × UInt64) (n : Nat) : ByteArray :=
  (List.range n).foldl (fun t j => applyWordsBytes t (quoteWords (.ofNat j) (r j))) t

theorem apply_succ (t : ByteArray) (r : Nat → UInt64 × UInt64) (n : Nat) :
    apply t r (n + 1) = applyWordsBytes (apply t r n) (quoteWords (.ofNat n) (r n)) := by
  unfold apply
  rw [List.range_succ, List.foldl_append]
  rfl

theorem small_ofNat (j : Nat) (h : j < 8) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)

theorem quoteE_apply (ix t : ByteArray) (count : UInt64) (k : Nat) (r : Nat → UInt64 × UInt64) (n : Nat)
    (few : n ≤ 8) : quoteE ix (apply t r n) count k = quoteE ix t count k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [apply_succ, quoteE_stored _ _ _ _ _ (by rw [small_ofNat n (by omega)]; omega), ih (by omega)]

theorem apply_size (t : ByteArray) (r : Nat → UInt64 × UInt64) (n : Nat) : (apply t r n).size = t.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [apply_succ, DslLifecycle.applyWordsBytes_size, ih]

theorem apply_congr (t : ByteArray) (r r' : Nat → UInt64 × UInt64) (n : Nat) (same : ∀ j < n, r j = r' j) :
    apply t r n = apply t r' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [apply_succ, apply_succ, ih fun j hj => same j (by omega), same n (Nat.lt_succ_self n)]

/-- The fold of the steps succeeds exactly when every ask has a quote. -/
theorem fold_iff (ix t : ByteArray) (count : UInt64) (n : Nat) (few : n ≤ 8) (last : ByteArray) :
    (List.range n).foldlM (fun t j => (quoteE ix t count j).map fun q =>
        applyWordsBytes t (quoteWords (.ofNat j) q)) t = .ok last ↔
      ∃ r : Nat → UInt64 × UInt64, (∀ j < n, quoteE ix t count j = .ok (r j)) ∧ last = apply t r n := by
  induction n generalizing last with
  | zero =>
    exact ⟨fun h => ⟨fun _ => (0, 0), fun j hj => absurd hj (Nat.not_lt_zero j), (Except.ok.inj h).symm⟩,
      fun ⟨_, _, e⟩ => e ▸ rfl⟩
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append]
    constructor
    · intro h
      cases before : (List.range n).foldlM (fun t j => (quoteE ix t count j).map fun q =>
          applyWordsBytes t (quoteWords (.ofNat j) q)) t with
      | error e => rw [before] at h; exact absurd h (by nofun)
      | ok mid =>
        rw [before] at h
        obtain ⟨r, each, rfl⟩ := (ih (by omega) mid).mp before
        simp only [Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil] at h
        rw [quoteE_apply _ _ _ _ _ _ (by omega)] at h
        cases step : quoteE ix t count n with
        | error e => rw [step] at h; exact absurd h (by nofun)
        | ok q =>
          rw [step] at h
          refine ⟨fun j => if j = n then q else r j, fun j hj => ?_, ?_⟩
          · by_cases hn : j = n
            · subst hn; dsimp only; rw [step, ite_eq_left rfl]
            · dsimp only; rw [ite_eq_right hn]; exact each j (by omega)
          · have same : apply t (fun j => if j = n then q else r j) n = apply t r n :=
              apply_congr t _ _ n fun j hj => ite_eq_right (Nat.ne_of_lt hj)
            rw [apply_succ, same, ite_eq_left rfl]
            exact (Except.ok.inj h).symm
    · rintro ⟨r, each, rfl⟩
      rw [(ih (by omega) (apply t r n)).mpr ⟨r, fun j hj => each j (by omega), rfl⟩]
      simp only [Bind.bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
      rw [quoteE_apply _ _ _ _ _ _ (by omega), each n (Nat.lt_succ_self n), apply_succ]
      rfl

/-- What the stored quotes look like afterwards. -/
theorem apply_reads (t : ByteArray) (size : t.size = 272) (r : Nat → UInt64 × UInt64) (n : Nat) (few : n ≤ 8) :
    (∀ j < n, quotePrice (apply t r n) j = (r j).1 ∧ quoteQty (apply t r n) j = (r j).2) ∧
    (∀ off w, off + w ≤ 16 ∨ 16 + 16 * n ≤ off → (w = 1 → byteArrayRead (apply t r n) off = byteArrayRead t off) ∧
      (w = 4 → byteArrayReadU32 (apply t r n) off = byteArrayReadU32 t off) ∧
      (w = 8 → byteArrayReadU64 (apply t r n) off = byteArrayReadU64 t off)) := by
  induction n with
  | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun off w _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨stored, rest⟩ := ih (by omega)
    have nNat := small_ofNat n (by omega)
    rw [apply_succ]
    refine ⟨fun j hj => ?_, fun off w away => ?_⟩
    · have len : (apply t r n).size = 272 := (apply_size ..).trans size
      by_cases last : j = n
      · subst last
        have first : (16 + UInt64.ofNat j * 16 : UInt64).toNat = 16 + 16 * j := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, nNat]
          simp only [UInt64.reduceToNat]
          omega
        have words : quoteWords (.ofNat j) (r j) =
            Percolator.LimitBook.quoteWords (16 + UInt64.ofNat j * 16) (r j).1 (r j).2 := by
          unfold quoteWords Percolator.LimitBook.quoteWords
          rw [show (24 + UInt64.ofNat j * 16 : UInt64) = 16 + UInt64.ofNat j * 16 + 8 by
            rw [UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat j * 16), ← UInt64.add_assoc]; rfl]
        have written := Percolator.LimitBook.quote_written (apply t r j) (16 + UInt64.ofNat j * 16) (r j).1 (r j).2
          (by rw [first]; omega) (by omega)
        rw [← words] at written
        have eight : (16 + UInt64.ofNat j * 16 + 8 : UInt64).toNat = 24 + 16 * j := by
          rw [u64_add_toNat_noWrap (by rw [first]; simp only [UInt64.reduceToNat]; omega), first]
          simp only [UInt64.reduceToNat]
          omega
        have price := congrArg Percolator.LimitBook.Quote.price written
        have qty := congrArg Percolator.LimitBook.Quote.qty written
        simp only [Percolator.LimitBook.Quote.readBytesAt, first, eight] at price qty
        exact ⟨price, qty⟩
      · have old := stored j (by omega)
        have miss : ∀ off, off + 8 ≤ 16 + 16 * n →
            byteArrayReadU64 (applyWordsBytes (apply t r n) (quoteWords (.ofNat n) (r n))) off =
              byteArrayReadU64 (apply t r n) off := fun off h =>
          TypedRecord.read64_miss _ _ _ (quote_miss _ (by omega) _ _ _ (.inl (by omega)))
        unfold quotePrice quoteQty at old ⊢
        rw [miss _ (by omega), miss _ (by omega)]
        exact old
    · have gone := rest off w (by omega)
      have miss : Miss (quoteWords (.ofNat n) (r n)) off w := quote_miss _ (by omega) _ _ _ (by rw [nNat]; omega)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · subst h; rw [TypedRecord.read8_miss _ _ _ miss]; exact gone.1 rfl
      · subst h; rw [TypedRecord.read32_miss _ _ _ miss]; exact gone.2.1 rfl
      · subst h; rw [TypedRecord.read64_miss _ _ _ miss]; exact gone.2.2 rfl

end Percolator.PropAmm.Steps
