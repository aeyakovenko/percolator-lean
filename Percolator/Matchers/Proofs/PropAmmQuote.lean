import Percolator.Matchers.Proofs.PropAmmUpdate
import Percolator.PropAmm.QuoteProof
import Percolator.LimitBook.FillView

/-! # Proofs of the PropAMM's promises: the quote -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch LeanSVM.Verify.StepHandler Percolator Percolator.PropAmm
  Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss)
open Percolator.LimitBook.Proofs (long_of_ok bind_bounded)

namespace Percolator.PropAmm.Steps

/-- What the quote's read gives. -/
def quotingOf (ix : ByteArray) : Quoting := ⟨byteArrayReadU64 ix 8, (byteArrayRead ix 1).toUInt64⟩

theorem quote_read (x : Inputs (Fin 1)) (a : Quoting) :
    quoteHandler.read.eval x = .ok a ↔
      (view (x.acct 0).data).paused = 0 ∧
      (1 ≤ (quotingOf x.ix).count ∧ (quotingOf x.ix).count ≤ 8 ∧
        16 + (quotingOf x.ix).count * 48 ≤ UInt64.ofNat x.ix.size) ∧
      0 < (view (x.acct 0).data).maxFillQty ∧ a = quotingOf x.ix := by
  unfold quoteHandler
  dsimp only
  query_ok [Query.argByteAt, Query.arg, Context.q.paused, Context.q.maxFillQty]
  change (byteArrayRead (x.acct 0).data 200 = 0 ∧
    ((1 ≤ (quotingOf x.ix).count ∧ (quotingOf x.ix).count ≤ 8) ∧
      16 + (quotingOf x.ix).count * 48 ≤ UInt64.ofNat x.ix.size) ∧
    0 < byteArrayReadU64 (x.acct 0).data 192 ∧ quotingOf x.ix = a) ↔ _
  rw [and_assoc (a := 1 ≤ (quotingOf x.ix).count)]
  exact ⟨fun ⟨p, c, m, e⟩ => ⟨p, c, m, e.symm⟩, fun ⟨p, c, m, e⟩ => ⟨p, c, m, e.symm⟩⟩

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
  intro slot x a sat read
  obtain ⟨-, counted, -, rfl⟩ := (quote_read x a).mp read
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
  refine quoteHandler.safe (tSpecs := fun _ => Context.accountOf contextSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne)
    (fun _ => List.Mem.head _) (fun _ => rfl) (fun _ => rfl)
    (fun x a slot b long sat apart read computed _ => ?_)
  change Contract.Fits 272 (Context.set [.header 0, .seq b.number]).words
  exact Context.set_fits _ _ (Nat.le_refl _)

theorem quote_bounded : quoteHandler.toUpdateN.Bounded := by
  refine quoteHandler.bounded (fun p listed => ?_) (fun x long sat _ => ?_)
  · simp only [quoteHandler, List.mem_cons, List.not_mem_nil, or_false] at listed
    subst listed
    exact ⟨trivial, show 0 + 4 ≤ 272 by decide⟩
  · have size : UInt64.ofNat (x.acct 0).data.size = 272 := (sat _ (List.Mem.head _)).exactSize 272 rfl
    have has : 2 ≤ x.ix.size := Nat.le_trans (by decide) long
    unfold quoteHandler
    dsimp only
    refine bind_bounded _ _ x (Context.fits_q.paused size (by decide)) fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x has fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x trivial fun _ _ => ?_
    refine bind_bounded _ _ x (Context.fits_q.maxFillQty size (by decide)) fun _ _ => ?_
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

theorem small_ofNat (j : Nat) (h : j < 8) : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)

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
        simp only [Percolator.LimitBook.Quote.readBytesAt, UInt64.add_zero, first, eight] at price qty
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

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem quoteEntry_eq : quoteEntry = Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_row : ((2 : UInt8), CheckedDispatch.exactly 1
    (Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← quoteEntry_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem quote_exactly : Audit.Quote.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table quote_row h unique)

/-! ### `quoteE` says what the promise says -/

def countOf (d : Audit.Quote) : UInt64 := (quotingOf d.ix).count

theorem countOf_toNat (d : Audit.Quote) : (countOf d).toNat = d.count := count_toNat _

theorem value_eq (d : Audit.Quote) (pick : UInt8 → Bool) :
    PropAmm.value d.ix d.settings.maxFillQty pick d.count = d.value pick := by
  unfold Audit.Quote.value
  generalize d.count = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PropAmm.value, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

theorem listed_iff (d : Audit.Quote) (market : UInt64) :
    isListed d.context.old.data market = true ↔ d.Listed market := by
  unfold isListed Audit.Quote.Listed
  rw [List.any_eq_true]
  have same : d.settings.allowedCount.toNat = (byteArrayRead d.context.old.data 201).toNat := rfl
  simp only [List.mem_range, beq_iff_eq, same]

/-- What of the context a step needs, besides the ask. -/
def Ready (d : Audit.Quote) : Prop :=
  d.settings.allowedCount.toNat ≤ 8 ∧ d.settings.halfSpreadBps ≤ BPS_DEN ∧
    ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE

theorem quoteE_ok (d : Audit.Quote) (j : Nat) (r : UInt64 × UInt64) :
    quoteE d.ix d.context.old.data (countOf d) j = .ok r ↔
      Ready d ∧ d.Answerable (d.ask j) ∧ r = (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j)) := by
  have itemIs : itemAt d.ix j = ⟨(d.ask j).takerBuys, (d.ask j).oldPrice, (d.ask j).market, (d.ask j).qty,
    (d.ask j).mark, (d.ask j).band⟩ := rfl
  have marksIs : (∀ i < (countOf d).toNat, (itemAt d.ix i).mark ≤ MAX_PRICE) ↔
      ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE := by
    rw [countOf_toNat]
    exact Iff.rfl
  have allowedIs : (byteArrayRead d.context.old.data 201).toNat = d.settings.allowedCount.toNat := rfl
  have spreadIs : byteArrayReadU64 d.context.old.data 176 = d.settings.halfSpreadBps := rfl
  have impactIs : byteArrayReadU64 d.context.old.data 184 = d.settings.impactBps := rfl
  have fillIs : byteArrayReadU64 d.context.old.data 192 = d.settings.maxFillQty := rfl
  have spread : d.settings.halfSpreadBps.toNat ≤ 10000 ↔ d.settings.halfSpreadBps ≤ BPS_DEN := by
    change d.settings.halfSpreadBps.toNat ≤ BPS_DEN.toNat ↔ _
    exact UInt64.le_iff_toNat_le.symm
  have halfIs : halfAfter d.settings.halfSpreadBps.toNat
      (PropAmm.value d.ix d.settings.maxFillQty (· == (d.ask j).takerBuys) (countOf d).toNat)
      (PropAmm.value d.ix d.settings.maxFillQty (fun b => !(b == (d.ask j).takerBuys)) (countOf d).toNat) =
        d.half (d.ask j) := by
    rw [countOf_toNat, value_eq, value_eq]
    rfl
  have filledIs : capped (d.ask j).qty d.settings.maxFillQty = d.filled (d.ask j) := rfl
  unfold quoteE
  dsimp only
  rw [itemIs]
  dsimp only
  rw [allowedIs, spreadIs, impactIs, fillIs, halfIs, filledIs]
  unfold answerE Audit.Quote.Answerable Ready
  have moveIs : (d.filled (d.ask j)).toNat * d.settings.impactBps.toNat / POS_SCALE.toNat = d.impact (d.ask j) := rfl
  dsimp only
  rw [moveIs]
  have priceIs : (if (d.ask j).takerBuys ≠ 0 then (d.ask j).mark.toNat +
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).band.toNat / BPS_DEN.toNat
      else max 1 ((d.ask j).mark.toNat -
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).band.toNat / BPS_DEN.toNat)) =
      d.price (d.ask j) := rfl
  rw [priceIs]
  -- the distance never passes the mark
  have near : (d.ask j).band ≤ BPS_DEN → (d.ask j).mark ≤ MAX_PRICE →
      (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).band.toNat / BPS_DEN.toNat < 2 ^ 64 ∧
      (d.ask j).mark.toNat +
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).band.toNat / BPS_DEN.toNat <
          2 ^ 64 := by
    intro band mark
    have b : (d.ask j).band.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp band
    have m : (d.ask j).mark.toNat ≤ 1000000000000 := UInt64.le_iff_toNat_le.mp mark
    have le : (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).band.toNat /
        BPS_DEN.toNat ≤ (d.ask j).mark.toNat := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm BPS_DEN.toNat]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_right _ _) b)
    omega
  have zero : (d.ask j).oldPrice ≠ 0 ↔ ¬ (d.ask j).oldPrice = 0 := Iff.rfl
  by_cases old : (d.ask j).oldPrice = 0
  case neg =>
    rw [ite_eq_left (zero.mpr old)]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd a.1 old⟩
  rw [ite_eq_right (not_not_intro old)]
  by_cases params : (d.ask j).takerBuys ≤ 1 ∧ 0 < (d.ask j).qty ∧ 0 < (d.ask j).mark ∧
      (d.ask j).mark ≤ MAX_PRICE ∧ (d.ask j).band ≤ BPS_DEN
  case neg =>
    rw [ite_eq_left params]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩ params⟩
  rw [ite_eq_right (not_not_intro params)]
  by_cases allowed : d.settings.allowedCount.toNat ≤ 8
  case neg =>
    rw [ite_eq_left allowed]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.1 allowed⟩
  rw [ite_eq_right (not_not_intro allowed)]
  cases listed : isListed d.context.old.data (d.ask j).market
  · rw [ite_eq_left rfl]
    refine ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => ?_⟩
    have := (listed_iff d _).mpr a.2.2.2.2.2.2.1
    rw [listed] at this
    exact nomatch this
  rw [ite_eq_right (by decide)]
  by_cases spreadNat : d.settings.halfSpreadBps.toNat ≤ 10000
  case neg =>
    rw [ite_eq_left spreadNat]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd (spread.mpr a.2.1) spreadNat⟩
  rw [ite_eq_right (not_not_intro spreadNat)]
  have spreadOk := spread.mp spreadNat
  by_cases marks : ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE
  case neg =>
    rw [ite_eq_left (fun h => marks (marksIs.mp h))]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.2.2 marks⟩
  rw [ite_eq_right (not_not_intro (marksIs.mpr marks))]
  have close := near params.2.2.2.2 params.2.2.2.1
  by_cases sum : d.half (d.ask j) + d.impact (d.ask j) < 2 ^ 64
  case neg =>
    rw [ite_eq_left sum]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd a.2.2.2.2.2.2.2.2 sum⟩
  rw [ite_eq_right (not_not_intro sum), ite_eq_right (not_not_intro close.1),
    ite_eq_right (fun h => h.2 close.2)]
  by_cases within : d.price (d.ask j) ≤ MAX_PRICE.toNat
  case neg =>
    rw [ite_eq_left within]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd a.2.2.2.2.2.2.2.1 within⟩
  rw [ite_eq_right (not_not_intro within)]
  refine ⟨fun h => ⟨⟨allowed, spreadOk, marks⟩, ⟨old, params.1, params.2.1, params.2.2.1, params.2.2.2.1,
    params.2.2.2.2, (listed_iff d _).mp listed, within, sum⟩, (Except.ok.inj h).symm⟩,
    fun ⟨_, _, e⟩ => by rw [e]⟩

/-! ### The call -/

theorem quote_specs (d : Audit.Quote) :
    (∀ p ∈ quoteHandler.specs, p.2.Sat d.inputs p.1) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
  have one : (Context.accountOf contextSize { writable := true }).Sat d.inputs (0 : Fin 1) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
    refine (d.sat_record 0 (Context.accountOf contextSize { writable := true }) rfl rfl rfl rfl
      (UInt64.le_refl _)).trans ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  simp only [quoteHandler, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, one]

/-- The context with the request's number in its header. -/
def started (d : Audit.Quote) : ByteArray :=
  applyWordsBytes d.context.old.data (Context.set [.header 0, .seq d.number]).words

theorem started_facts (d : Audit.Quote) (record : IsContext d.context.old d.pid) :
    (started d).size = 272 ∧ byteArrayReadU32 (started d) 0 = Context.marker ∧ (view (started d)).status = 0 ∧
      (view (started d)).seq = d.number ∧
      ∀ off, 16 ≤ off → byteArrayReadU64 (started d) off = byteArrayReadU64 d.context.old.data off ∧
        byteArrayRead (started d) off = byteArrayRead d.context.old.data off := by
  have size : d.context.old.data.size = 272 := record.2.2.1
  have tagged : byteArrayReadU32 d.context.old.data 0 = Context.marker := record.2.2.2
  have whole : view (started d) = { view d.context.old.data with status := 0, seq := d.number } := by
    unfold view started
    exact (Context.readBytes_set d.context.old.data _ (by omega)).trans rfl
  have miss : ∀ j n : Nat, 16 ≤ j → Miss (Context.set [.header 0, .seq d.number]).words j n := by
    intro j n far w m
    simp [Context.set, Context.Put.writes, LeanSVM.Writes.put] at m
    rcases m with rfl | rfl | nothing
    · exact Or.inl (by show 0 + 8 ≤ j; omega)
    · exact Or.inl (by show 8 + 8 ≤ j; omega)
    · exact nomatch nothing
  refine ⟨(DslLifecycle.applyWordsBytes_size ..).trans size,
    Context.set_marker _ [.header 0, .seq d.number] (by omega) tagged, ?_, ?_, fun off far => ?_⟩
  · rw [whole]
  · rw [whole]
  · exact ⟨TypedRecord.read64_miss _ _ _ (miss _ _ far), TypedRecord.read8_miss _ _ _ (miss _ _ far)⟩

theorem quoteE_started (d : Audit.Quote) (record : IsContext d.context.old d.pid) (j : Nat) :
    quoteE d.ix (started d) (countOf d) j = quoteE d.ix d.context.old.data (countOf d) j := by
  obtain ⟨-, -, -, -, same⟩ := started_facts d record
  exact quoteE_same _ _ _ _ _ (same 201 (by decide)).2 (fun k => (same _ (by omega)).1) (same 176 (by decide)).1
    (same 184 (by decide)).1 (same 192 (by decide)).1

/-- What the loop does from the chain before the call. -/
def Loops (d : Audit.Quote) (last : ByteArray) : Prop :=
  (quoteLoop (0 : Fin 1) Quoting.count).result (quotingOf d.ix) d.ix
    (StepHandler.startTable (fun _ => quoteHandler) (quoteLoop (0 : Fin 1) Quoting.count) d.inputs (quotingOf d.ix)
      d.c.slot (quotingOf d.ix)) = .ok last

theorem loops_iff (d : Audit.Quote) (record : IsContext d.context.old d.pid) (few : d.count ≤ 8) (last : ByteArray) :
    Loops d last ↔ ∃ r : Nat → UInt64 × UInt64,
      (∀ j < d.count, quoteE d.ix d.context.old.data (countOf d) j = .ok (r j)) ∧ last = apply (started d) r d.count := by
  unfold Loops StepHandler.Loop.result
  change (List.range (countOf d).toNat).foldlM (fun t j => (quoteE d.ix t (countOf d) j).map fun q =>
    applyWordsBytes t (quoteWords (.ofNat j) q)) (started d) = .ok last ↔ _
  rw [countOf_toNat, fold_iff d.ix (started d) (countOf d) d.count few]
  simp only [quoteE_started d record]

theorem quote_both (d : Audit.Quote) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have ran := d.row table quote_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  have long : 64 ≤ d.ix.size :=
    long_of_ok d quoteSteps table quote_row quote_safe quote_bounded ok (by decide) unique
  obtain ⟨count, distinct, -⟩ := d.met quoteSteps table quote_row quote_safe quote_bounded ok (by decide) unique
  have steps := StepHandler.ran (fun _ => quoteHandler) (quoteLoop 0 Quoting.count) (fun _ => quote_safe)
    (fun _ => quote_bounded) (refines 0 Quoting.count) quote_checked
  obtain ⟨_, a, new, last, specs, read, computed, folded, silent, changed⟩ :=
    steps d.c d.committed d.metas d.sg d.ix d.pid PErr.aliasedAccounts d.calls d.fits ran
  obtain ⟨writes, record⟩ := (quote_specs d).mp specs
  obtain ⟨running, counted, filling, rfl⟩ := (quote_read _ a).mp read
  have same : new = quotingOf d.ix := by
    have : (Pure.pure (quotingOf d.ix) : Scalar Quoting).eval = .ok new := computed
    exact (Except.ok.inj this).symm
  subst same
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  obtain ⟨some_, most, inside⟩ := (count_ok d.ix ixSmall).mp counted
  change Loops d last at folded
  obtain ⟨r, each, rfl⟩ := (loops_iff d record most last).mp folded
  have all : ∀ j < d.count, Ready d ∧ d.Answerable (d.ask j) ∧
      r j = (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j)) := fun j hj => (quoteE_ok d j _).mp (each j hj)
  obtain ⟨⟨allowed, spread, -⟩, -, -⟩ := all 0 (show 0 < (byteArrayRead d.ix 1).toNat by omega)
  have live := record.1
  have eight : d.count ≤ 8 := most
  have committed : d.committed.acctOrEmpty (d.key 0) =
      { d.c.acctOrEmpty (d.key 0) with data := apply (started d) r d.count } := changed.1
  have after : d.after.acctOrEmpty (d.key 0) =
      { d.c.acctOrEmpty (d.key 0) with data := apply (started d) r d.count } :=
    (d.after_acct ok (.inl (by rw [committed]; exact live))).trans committed
  have dataNew : d.context.new.data = apply (started d) r d.count := congrArg ChainAcct.data after
  obtain ⟨size, marker, status, seq, kept⟩ := started_facts d record
  obtain ⟨stored, rest⟩ := apply_reads (started d) size r d.count most
  have allowedAll : d.Allowed := ⟨count, distinct, long, writes, record, running, some_, most, inside, filling,
    allowed, spread, fun j hj => (all j hj).2.1⟩
  refine ⟨allowedAll, ?_, ?_, ?_, silent⟩
  · unfold Audit.Quote.Effect
    dsimp only
    rw [dataNew]
    have header : view (apply (started d) r d.count) = view (apply (started d) r d.count) := rfl
    refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj more => ?_, fun i hi => ?_⟩
    · exact ((rest 0 4 (.inl (by omega))).2.1 rfl).trans marker
    · exact ((rest 4 4 (.inl (by omega))).2.1 rfl).trans status
    · exact ((rest 8 8 (.inl (by omega))).2.2 rfl).trans seq
    · have answer := (all j hj).2
      obtain ⟨price, qty⟩ := stored j hj
      rw [price, qty, answer.2]
      have small : d.price (d.ask j) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt answer.1.2.2.2.2.2.2.2.1 (by decide)
      exact ⟨UInt64.toNat_ofNat_of_lt' small, rfl⟩
    · unfold quotePrice quoteQty
      rw [(rest _ 8 (.inr (by omega))).2.2 rfl, (rest _ 8 (.inr (by omega))).2.2 rfl]
      exact ⟨(kept _ (by omega)).1, (kept _ (by omega)).1⟩
    · rw [(rest _ 8 (.inr (by omega))).2.2 rfl]
      exact (kept _ (by omega)).1
  · refine ⟨live, ?_, ?_⟩
    · change d.after.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with data := d.context.new.data }
      rw [dataNew]; exact after
    · change d.context.new.data.size = d.context.old.data.size
      rw [dataNew, apply_size, size]
      exact record.2.2.1.symm
  · exact fun k away => changed.2.1 k fun is => away (is ▸ List.mem_singleton.mpr rfl)

theorem quote_works (d : Audit.Quote) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, writes, record, running, some_, most, inside, filling, allowed, spread, each⟩ := al
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have ready : Ready d := ⟨allowed, spread, fun i hi => (each i hi).2.2.2.2.1⟩
  have unique_ : ((d.metas.take 1).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  have specs := (quote_specs d).mpr ⟨writes, record⟩
  have read : quoteHandler.read.eval d.inputs = .ok (quotingOf d.ix) :=
    (quote_read d.inputs (quotingOf d.ix)).mpr
      ⟨running, (count_ok d.ix ixSmall).mpr ⟨some_, most, inside⟩, filling, rfl⟩
  have result : Loops d (apply (started d)
      (fun j => (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j))) d.count) :=
    (loops_iff d record most _).mpr
      ⟨_, fun j hj => (quoteE_ok d j _).mpr ⟨ready, each j hj, rfl⟩, rfl⟩
  obtain ⟨post, run, -⟩ := StepHandler.works_run (fun _ => quoteHandler) (quoteLoop (0 : Fin 1) Quoting.count)
    (fun _ => quote_safe) (fun _ => quote_bounded) (refines (0 : Fin 1) Quoting.count) quote_checked d.c d.metas d.sg
    d.ix d.pid PErr.aliasedAccounts d.cpi d.linked d.returns d.fits d.enough unique_ long (quotingOf d.ix)
    (quotingOf d.ix) _ specs (fun p listed => nomatch listed) read rfl result
  refine ⟨post, ?_⟩
  have routed : entry ACC_MEM_LO d.start = CheckedDispatch.exactly 1
      (Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts) Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact quote_row) unique)
  have one : d.metas.length = 1 := count
  rw [routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

theorem quoteExactlyWhenAllowed : Audit.QuoteExactlyWhenAllowed :=
  ⟨quote_exactly, fun d => ⟨fun ok => (quote_both d ok).1, quote_works d⟩⟩

theorem quoteEffect : Audit.QuoteEffect := fun d ok => (quote_both d ok).2

theorem quoteGood : Audit.QuoteGood := by
  intro d ok j hj
  obtain ⟨al, effect, -⟩ := quote_both d ok
  have answer := al.2.2.2.2.2.2.2.2.2.2.2.2 j hj
  have filling := al.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, quotes, -⟩ := effect
  obtain ⟨price, qty⟩ := quotes j hj
  obtain ⟨-, -, some_, marked, under, band, -, within, -⟩ := answer
  have m : 0 < (d.ask j).mark.toNat := UInt64.lt_iff_toNat_lt.mp marked
  have near : d.distance (d.ask j) ≤ (d.ask j).mark.toNat := by
    have b : (d.ask j).band.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp band
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm BPS_DEN.toNat]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_right _ _) b)
  have bounds : 0 < d.price (d.ask j) ∧ ((d.ask j).takerBuys ≠ 0 → (d.ask j).mark.toNat ≤ d.price (d.ask j)) ∧
      ((d.ask j).takerBuys = 0 → d.price (d.ask j) ≤ (d.ask j).mark.toNat) := by
    unfold Audit.Quote.price
    split
    · next buys => exact ⟨by omega, fun _ => Nat.le_add_right _ _, fun h => absurd h buys⟩
    · next sells => exact ⟨by omega, fun h => absurd h sells, fun _ => by omega⟩
  have filled : 0 < d.filled (d.ask j) ∧ d.filled (d.ask j) ≤ (d.ask j).qty := by
    have q := UInt64.lt_iff_toNat_lt.mp some_
    have f := UInt64.lt_iff_toNat_lt.mp filling
    have is : d.filled (d.ask j) = if (d.ask j).qty ≤ d.settings.maxFillQty then (d.ask j).qty
        else d.settings.maxFillQty := rfl
    rw [is]
    split
    · exact ⟨some_, UInt64.le_refl _⟩
    · next gt =>
      refine ⟨filling, UInt64.le_iff_toNat_le.mpr ?_⟩
      have : ¬ (d.ask j).qty.toNat ≤ d.settings.maxFillQty.toNat := fun h => gt (UInt64.le_iff_toNat_le.mpr h)
      omega
  dsimp only
  rw [qty]
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [price]; exact bounds.1), UInt64.le_iff_toNat_le.mpr (by rw [price]; exact within),
    fun h => UInt64.le_iff_toNat_le.mpr (by rw [price]; exact bounds.2.1 h),
    fun h => UInt64.le_iff_toNat_le.mpr (by rw [price]; exact bounds.2.2 h), filled.1, filled.2⟩

/-! ### A quote that works -/

/-- A context of `ownerKey`: spread 10 bps, no impact, fill limit 100, market 7 on the list. -/
def quoteContext : ChainAcct :=
  ⟨contextKey, progKey, 1, ⟨⟨u32ToLeBytes Context.marker ++ List.replicate 140 0 ++ pubkeyToBytes ownerKey ++
    u64ToLeBytes 10 ++ u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ [0, 1, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 7 ++
    List.replicate 56 0⟩⟩, false⟩

/-- The request number 5: the taker buys 50 of market 7 at the mark 1000000, band 500 bps. -/
def quoteIx : ByteArray :=
  ⟨#[2, 1, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes 5).toArray ++ #[1, 0, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes 7).toArray ++
    (u64ToLeBytes 50).toArray ++ (u64ToLeBytes 1000000).toArray ++ (u64ToLeBytes 500).toArray ++
    (u64ToLeBytes 0).toArray⟩

def quoting : Audit.Quote where
  c := WitnessAuto.mkChain 10 [quoteContext]
  pid := progKey
  sg := []
  ix := quoteIx
  metas := [⟨contextKey, true⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 1
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 1 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : ((WitnessAuto.mkChain 10 [quoteContext]).acctOrEmpty m.key).data.size ≤ 10_000)
      (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

theorem quoteWorks : Audit.QuoteWorks :=
  ⟨quoting, quote_works quoting (by
    unfold Audit.Quote.Allowed Attempt.Distinct IsContext IsRecord
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, fun j small => ?_⟩
    have one : quoting.count = 1 := by decide +kernel
    obtain rfl : j = 0 := by omega
    unfold Audit.Quote.Answerable Audit.Quote.Listed
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨0, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩)⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
