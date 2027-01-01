import Percolator.PropAmm.Impl.Handlers
import Percolator.PropAmm.Proofs.QuoteWalk
import Percolator.Oracles.Proofs.AdapterRead

/-!
# The compiled loop does what `quoteE` says
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract
open Percolator.LimitBook (Held stored load_then)
open Percolator.Oracle (Now freshAt)
open Percolator.Oracles.Audit.AdapterRead (Young)

/-- A young publication is at most `maxAge` old. -/
theorem young_age (inSeconds : Bool) (now : Now) (maxAge time : UInt64) (young : freshAt inSeconds now time maxAge = true) :
    (if inSeconds then now.time else now.slot).toNat - time.toNat ≤ maxAge.toNat := by
  have h := (Percolator.Oracles.Proofs.AdapterRead.young inSeconds now maxAge time).mp young
  unfold Young at h
  cases inSeconds <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-- The program's test says that no quote can overflow. -/
theorem spreadFits_iff (half move maxAge rate : UInt64) (small : half.toNat ≤ 10000) :
    spreadFits half move maxAge rate = true ↔
      100 * (half.toNat + move.toNat) + rate.toNat * maxAge.toNat < 2 ^ 64 := by
  have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have most : maxSpread.toNat = (2 ^ 64 - 1) / 100 := rfl
  have hundred : (100 : UInt64).toNat = 100 := rfl
  unfold spreadFits
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  by_cases one : move.toNat ≤ maxSpread.toNat
  case neg => exact ⟨fun h => absurd h.1.1 one, fun h => by omega⟩
  have sum : (half + move).toNat = half.toNat + move.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  by_cases two : (half + move).toNat ≤ maxSpread.toNat
  case neg => exact ⟨fun h => absurd h.1.2 two, fun h => by omega⟩
  have product : (100 * (half + move)).toNat = 100 * (half.toNat + move.toNat) := by
    rw [UInt64.toNat_mul, hundred, sum, Nat.mod_eq_of_lt (by omega)]
  have room : (0xFFFFFFFFFFFFFFFF - 100 * (half + move)).toNat = 2 ^ 64 - 1 - 100 * (half.toNat + move.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), top, product]
  by_cases zero : rate = 0
  · subst zero
    simp only [UInt64.toNat_zero, Nat.zero_mul]
    exact ⟨fun _ => by omega, fun _ => ⟨⟨one, two⟩, by simp⟩⟩
  · have positive : 0 < rate.toNat := Nat.pos_of_ne_zero fun h => zero (UInt64.toNat_inj.mp h)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, room, Nat.le_div_iff_mul_le positive, Nat.mul_comm maxAge.toNat]
    constructor
    · rintro ⟨_, h | h⟩
      · exact absurd h zero
      · omega
    · exact fun h => ⟨⟨one, two⟩, .inr (by omega)⟩

section
variable {s : SvmState} {d ix : Ptr} {table data : ByteArray}

theorem priceAt_eval (mark real share : UInt64) (takerBuys : UInt8) (s : SvmState) :
    priceAt mark real share takerBuys s =
      let delta := mark.toNat * share.toNat / 1000000
      if ¬ delta < 2 ^ 64 then .err Err.arithmeticOverflow s
      else if takerBuys ≠ 0 ∧ ¬ max mark.toNat real.toNat + delta < 2 ^ 64 then .err Err.arithmeticOverflow s
      else .ok (UInt64.ofNat
        (if takerBuys ≠ 0 then max mark.toNat real.toNat + delta else min mark.toNat real.toNat - delta)) s := by
  have nonzero : (1000000 : UInt64) ≠ 0 := by decide
  have scale : (1000000 : UInt64).toNat = 1000000 := rfl
  unfold priceAt
  dsimp only
  generalize product : mark.toNat * share.toNat / 1000000 = delta
  by_cases fits : delta < 2 ^ 64
  case neg =>
    rw [ite_eq_left fits]
    simp only [Bind.bind, SolanaM.bind, mulDiv64_eval, scale, product, fits, and_false, ↓reduceIte]
  have word : (UInt64.ofNat delta).toNat = delta := UInt64.toNat_ofNat_of_lt' fits
  rw [ite_eq_right (not_not_intro fits)]
  simp only [Bind.bind, SolanaM.bind, mulDiv64_eval, scale, product, ne_eq, nonzero, not_false_eq_true, fits,
    and_self, ↓reduceIte]
  have larger : (if real > mark then real else mark).toNat = max mark.toNat real.toNat := by
    split
    · next gt => have := UInt64.lt_iff_toNat_lt.mp gt; omega
    · next le =>
      have : ¬ mark.toNat < real.toNat := fun h => le (UInt64.lt_iff_toNat_lt.mpr h)
      omega
  have smaller : (if real < mark then real else mark).toNat = min mark.toNat real.toNat := by
    split
    · next lt => have := UInt64.lt_iff_toNat_lt.mp lt; omega
    · next ge =>
      have : ¬ real.toNat < mark.toNat := fun h => ge (UInt64.lt_iff_toNat_lt.mpr h)
      omega
  by_cases buys : takerBuys = 0
  · simp only [buys, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, false_and, Pure.pure,
      SolanaM.pure]
    congr 1
    apply UInt64.toNat_inj.mp
    have less : min mark.toNat real.toNat - delta < 2 ^ 64 := by
      have := mark.toNat_lt
      omega
    rw [UInt64.toNat_ofNat_of_lt' less]
    by_cases above : (if real < mark then real else mark) > UInt64.ofNat delta
    · have lt := UInt64.lt_iff_toNat_lt.mp above
      rw [word, smaller] at lt
      rw [ite_eq_left above, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [word, smaller]; omega)),
        word, smaller]
    · have le : ¬ delta < min mark.toNat real.toNat := fun h =>
        above (UInt64.lt_iff_toNat_lt.mpr (by rwa [word, smaller]))
      rw [ite_eq_right above, UInt64.toNat_zero]
      omega
  · have on : (takerBuys != 0) = true := by simpa using buys
    simp only [on, ↓reduceIte, checkedAdd_eval, word, larger, buys, not_false_eq_true, true_and]
    by_cases room : max mark.toNat real.toNat + delta < 2 ^ 64
    · simp only [room, ↓reduceIte, not_true_eq_false]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, word, larger, Nat.mod_eq_of_lt room, UInt64.toNat_ofNat_of_lt' room]
    · simp only [room, ↓reduceIte, not_false_eq_true]

/-- The tail of a step: price, check, store. -/
theorem answer_eval (d : Ptr) (s : SvmState) (j : UInt64) (jNat : j.toNat < 8) (room : d.toNat + 776 < 2 ^ 64)
    (takerBuys : UInt8) (mark band qty impact : UInt64) (h : Nat) (hSmall : h ≤ 10000) (real age rate : UInt64)
    (markOk : mark.toNat ≤ 1000000000000) (bandOk : band.toNat ≤ 10000)
    (small : 100 * (h + qty.toNat * impact.toNat / POS_SCALE.toNat) + rate.toNat * age.toNat < 2 ^ 64) :
    match answerE takerBuys mark band qty impact h real age.toNat rate.toNat with
    | .ok r => answer d j takerBuys mark band qty impact (UInt64.ofNat h) real age rate s =
        .ok () (Contract.writeWords d s (quoteWords j r))
    | .error e => answer d j takerBuys mark band qty impact (UInt64.ofNat h) real age rate s = .err e s := by
  have hWord : (UInt64.ofNat h).toNat = h := UInt64.toNat_ofNat_of_lt' (show h < 2 ^ 64 by omega)
  have scale : POS_SCALE ≠ 0 := by decide
  unfold answerE answer
  dsimp only
  simp only [Bind.bind, SolanaM.bind, require_eval]
  generalize moveIs : qty.toNat * impact.toNat / POS_SCALE.toNat = move at small ⊢
  have fits : move < 2 ^ 64 := by omega
  have moveWord : (UInt64.ofNat move).toNat = move := UInt64.toNat_ofNat_of_lt' fits
  have sum : h + move < 2 ^ 64 := by omega
  have added : (UInt64.ofNat h + UInt64.ofNat move).toNat = h + move := by
    rw [UInt64.toNat_add, hWord, moveWord, Nat.mod_eq_of_lt sum]
  have hundred : (100 : UInt64).toNat = 100 := rfl
  have share : (100 * (UInt64.ofNat h + UInt64.ofNat move) + rate * age).toNat =
      100 * (h + move) + rate.toNat * age.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, hundred, added,
      Nat.mod_eq_of_lt (show 100 * (h + move) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show rate.toNat * age.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt small]
  simp only [mulDiv64_eval, moveIs, ne_eq, scale, not_false_eq_true, fits, and_self, ↓reduceIte, checkedAdd_eval,
    hWord, moveWord, sum, priceAt_eval, share]
  generalize deltaIs : mark.toNat * (100 * (h + move) + rate.toNat * age.toNat) / 1000000 = delta
  by_cases deltaFits : delta < 2 ^ 64
  case neg => simp only [deltaFits, not_false_eq_true, ↓reduceIte]
  by_cases addFits : takerBuys ≠ 0 ∧ ¬ max mark.toNat real.toNat + delta < 2 ^ 64
  · have buys := addFits.1
    have over := addFits.2
    simp only [deltaFits, not_true_eq_false, ↓reduceIte, buys, over, not_false_eq_true, and_self]
  simp only [deltaFits, not_true_eq_false, ↓reduceIte, addFits]
  generalize priceIs : (if takerBuys ≠ 0 then max mark.toNat real.toNat + delta
    else min mark.toNat real.toNat - delta) = price
  have priceFits : price < 2 ^ 64 := by
    rw [← priceIs]
    have := mark.toNat_lt
    split
    · next buys => exact Classical.not_not.mp fun no => addFits ⟨buys, no⟩
    · omega
  have priceWord : (UInt64.ofNat price).toNat = price := UInt64.toNat_ofNat_of_lt' priceFits
  have test : (decide (0 < UInt64.ofNat price) && decide (UInt64.ofNat price ≤ MAX_PRICE)) =
      decide (0 < price ∧ price ≤ MAX_PRICE.toNat) := by
    rw [Bool.decide_and]
    congr 1
    · rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, priceWord, UInt64.toNat_zero]
    · rw [decide_eq_decide, UInt64.le_iff_toNat_le, priceWord]
  simp only [test, decide_eq_true_eq]
  by_cases within : 0 < price ∧ price ≤ MAX_PRICE.toNat
  case neg => simp only [within, ↓reduceIte, not_false_eq_true]
  rw [ite_eq_left within, ite_eq_right (not_not_intro within)]
  have far : (if UInt64.ofNat price > mark then UInt64.ofNat price - mark else mark - UInt64.ofNat price).toNat =
      (price - mark.toNat) + (mark.toNat - price) := by
    split
    · next gt =>
      have := UInt64.lt_iff_toNat_lt.mp gt
      rw [priceWord] at this
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [priceWord]; omega)), priceWord]
      omega
    · next le =>
      have : ¬ mark.toNat < price := fun x => le (UInt64.lt_iff_toNat_lt.mpr (by rwa [priceWord]))
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [priceWord]; omega)), priceWord]
      omega
  have bps : BPS_DEN.toNat = 10000 := rfl
  have nonzero : BPS_DEN ≠ 0 := by decide
  have mostFits : mark.toNat * band.toNat / BPS_DEN.toNat < 2 ^ 64 := by
    have : mark.toNat * band.toNat ≤ 1000000000000 * 10000 := Nat.mul_le_mul markOk bandOk
    rw [bps]
    omega
  have mostWord : (UInt64.ofNat (mark.toNat * band.toNat / BPS_DEN.toNat)).toNat =
      mark.toNat * band.toNat / BPS_DEN.toNat := UInt64.toNat_ofNat_of_lt' mostFits
  have close : ((if UInt64.ofNat price > mark then UInt64.ofNat price - mark else mark - UInt64.ofNat price) ≤
        UInt64.ofNat (mark.toNat * band.toNat / BPS_DEN.toNat)) =
      ((price - mark.toNat) + (mark.toNat - price) ≤ mark.toNat * band.toNat / BPS_DEN.toNat) :=
    propext (by rw [UInt64.le_iff_toNat_le, far, mostWord])
  simp only [nonzero, not_false_eq_true, mostFits, and_self, ↓reduceIte, close]
  by_cases inside : (price - mark.toNat) + (mark.toNat - price) ≤ mark.toNat * band.toNat / BPS_DEN.toNat
  case neg => simp only [inside, ↓reduceIte, not_false_eq_true]
  simp only [inside, ↓reduceIte, not_true_eq_false]
  have off : ∀ b : UInt64, b.toNat ≤ 24 → (b + j * 16).toNat = b.toNat + 16 * j.toNat := by
    intro b h
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have p0 : (d + (16 + j * 16)).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [off 16 (by decide)]; simp; omega), off 16 (by decide)]
    simp
    omega
  have p1 : (d + (24 + j * 16)).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by rw [off 24 (by decide)]; simp; omega), off 24 (by decide)]
    simp
    omega
  rw [(TxForward.fwd_storeU64 d (16 + j * 16) _ s p0).run]
  dsimp only
  rw [(TxForward.fwd_storeU64 d (24 + j * 16) _ _ p1).run]
  rfl

/-- **One step of the loop does what `quoteE` says.** -/
theorem quoteOne_eval (m : Held s d table) (q : Held s ix data) (size : table.size = 776)
    (room : d.toNat + 776 < 2 ^ 64) (count j slot time : UInt64) (countIs : count = (byteArrayRead data 1).toUInt64)
    (below : j.toNat < count.toNat) (few : count.toNat ≤ 8) (long : 16 + 48 * count.toNat ≤ data.size) :
    match quoteE data table ⟨slot, time⟩ count j.toNat with
    | .ok r => quoteOne d ix j slot time s = .ok () (Contract.writeWords d s (quoteWords j r))
    | .error e => quoteOne d ix j slot time s = .err e s := by
  have jNat : j.toNat < 8 := by omega
  have at_ : (16 + j * 48 : UInt64).toNat = 16 + 48 * j.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have item : ix + 16 + j * 48 = ix + (16 + j * 48) := by rw [UInt64.add_assoc]
  have field : ∀ k : UInt64, k.toNat ≤ 40 → ((16 + j * 48) + k).toNat = 16 + 48 * j.toNat + k.toNat := by
    intro k h
    rw [u64_add_toNat_noWrap (by omega), at_]
  have c0 := q.load8 0 1 (by rw [UInt64.zero_add]; simp; omega)
  have b0 := q.load8 (16 + j * 48) 0 (by rw [field 0 (by decide)]; simp; omega)
  have b1 := q.load8 (16 + j * 48) 1 (by rw [field 1 (by decide)]; simp; omega)
  have w8 := q.load64 (16 + j * 48) 8 (by rw [field 8 (by decide)]; simp; omega)
  have w16 := q.load64 (16 + j * 48) 16 (by rw [field 16 (by decide)]; simp; omega)
  have w24 := q.load64 (16 + j * 48) 24 (by rw [field 24 (by decide)]; simp; omega)
  have w32 := q.load64 (16 + j * 48) 32 (by rw [field 32 (by decide)]; simp; omega)
  rw [UInt64.add_zero] at c0
  simp only [UInt64.zero_add, UInt64.reduceToNat] at c0
  rw [field 0 (by decide), UInt64.toNat_zero, Nat.add_zero] at b0
  rw [field 1 (by decide), UInt64.toNat_one] at b1
  rw [field 8 (by decide)] at w8
  rw [field 16 (by decide)] at w16
  rw [field 24 (by decide)] at w24
  rw [field 32 (by decide)] at w32
  simp only [UInt64.reduceToNat] at w8 w16 w24 w32
  have word : ∀ off : UInt64, off.toNat + 8 ≤ 776 →
      loadU64 d off s = .ok (byteArrayReadU64 table off.toNat) s := by
    intro off h
    have := m.load64 0 off (by rw [UInt64.zero_add, size]; omega)
    rwa [UInt64.zero_add, UInt64.add_zero] at this
  have c1 := m.load8 0 201 (by rw [UInt64.zero_add]; simp; omega)
  have h1 := word 176 (by decide)
  have h2 := word 184 (by decide)
  have h3 := word 192 (by decide)
  have h4 := word 272 (by decide)
  have h5 := word 288 (by decide)
  simp only [UInt64.zero_add, UInt64.add_zero, UInt64.reduceToNat] at c1 h1 h2 h3 h4 h5
  have e0 : byteArrayRead data (16 + 48 * j.toNat) = (itemAt data j.toNat).takerBuys := rfl
  have e1 : byteArrayRead data (16 + 48 * j.toNat + 1) = (itemAt data j.toNat).oldPrice := rfl
  have e8 : byteArrayReadU64 data (16 + 48 * j.toNat + 8) = (itemAt data j.toNat).marketId := rfl
  have e16 : byteArrayReadU64 data (16 + 48 * j.toNat + 16) = (itemAt data j.toNat).qty := rfl
  have e24 : byteArrayReadU64 data (16 + 48 * j.toNat + 24) = (itemAt data j.toNat).mark := rfl
  have e32 : byteArrayReadU64 data (16 + 48 * j.toNat + 32) = (itemAt data j.toNat).bandBps := rfl
  rw [e0] at b0
  rw [e1] at b1
  rw [e8] at w8
  rw [e16] at w16
  rw [e24] at w24
  rw [e32] at w32
  unfold quoteE
  unfold quoteOne
  dsimp only
  generalize itemAt data j.toNat = a at *
  rw [load_then c0, ← countIs, item, load_then b0, load_then b1, load_then w8, load_then w16, load_then w24,
    load_then w32, require_then]
  by_cases old : a.oldPrice = 0
  case neg =>
    rw [ite_eq_left old]
    simp only [beq_iff_eq, old, ↓reduceIte]
  rw [ite_eq_right (not_not_intro old)]
  simp only [old, beq_self_eq_true, ↓reduceIte]
  rw [require_then]
  by_cases params : a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.bandBps ≤ BPS_DEN
  case neg =>
    have no : (decide (a.takerBuys ≤ 1) && decide (a.qty > 0) && decide (a.mark > 0) &&
        decide (a.mark ≤ MAX_PRICE) && decide (a.bandBps ≤ BPS_DEN)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact params ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    rw [ite_eq_left params]
    simp only [no, Bool.false_eq_true, ↓reduceIte]
  have yes : (decide (a.takerBuys ≤ 1) && decide (a.qty > 0) && decide (a.mark > 0) &&
      decide (a.mark ≤ MAX_PRICE) && decide (a.bandBps ≤ BPS_DEN)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨params.1, params.2.1⟩, params.2.2.1⟩, params.2.2.2.1⟩, params.2.2.2.2⟩
  rw [ite_eq_right (not_not_intro params)]
  simp only [yes, ↓reduceIte]
  rw [load_then c1, require_then]
  have allowed : ((byteArrayRead table 201).toUInt64).toNat = (byteArrayRead table 201).toNat := UInt8.toNat_toUInt64 _
  have fitsCount : decide ((byteArrayRead table 201).toUInt64 ≤ 8) = decide ((byteArrayRead table 201).toNat ≤ 8) := by
    rw [decide_eq_decide, UInt64.le_iff_toNat_le, allowed]
    rfl
  simp only [fitsCount, decide_eq_true_eq]
  by_cases markets : (byteArrayRead table 201).toNat ≤ 8
  case neg => simp only [markets, ↓reduceIte, not_false_eq_true]
  simp only [markets, ↓reduceIte, not_true_eq_false]
  have list := listed_eval m size a.marketId (byteArrayRead table 201).toUInt64 (by omega)
    (byteArrayRead table 201).toNat 0 (by rw [allowed]; rfl)
  rw [UInt64.toNat_zero, ← List.range_eq_range'] at list
  change listed d a.marketId 0 (byteArrayRead table 201).toUInt64 s =
    (match placeOf table a.marketId with
    | some k => .ok (UInt64.ofNat k) s
    | none => .err marketNotAllowed s) at list
  cases found : placeOf table a.marketId with
  | none =>
    rw [found] at list
    exact fail_then list
  | some p =>
  rw [found] at list
  have pSmall : p < 8 := by
    have := List.mem_range.mp (List.mem_of_find?_eq_some found)
    omega
  have pWord : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt' (show p < 2 ^ 64 by omega)
  have spot : ∀ base : UInt64, base.toNat ≤ 712 →
      loadU64 d (base + UInt64.ofNat p * 8) s = .ok (byteArrayReadU64 table (base.toNat + 8 * p)) s := by
    intro base h
    have address : (base + UInt64.ofNat p * 8).toNat = base.toNat + 8 * p := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, pWord, UInt64.reduceToNat, Nat.reducePow]
      omega
    rw [← address]
    exact word _ (by omega)
  have spreadTest : (byteArrayReadU64 table 176 ≤ BPS_DEN) = ((byteArrayReadU64 table 176).toNat ≤ 10000) :=
    propext UInt64.le_iff_toNat_le
  dsimp only
  rw [load_then list, load_then h1, require_then]
  simp only [decide_eq_true_eq, spreadTest]
  by_cases spread : (byteArrayReadU64 table 176).toNat ≤ 10000
  case neg => simp only [spread, ↓reduceIte, not_false_eq_true]
  simp only [spread, ↓reduceIte, not_true_eq_false]
  rw [load_then h2, load_then h3, load_then h4, load_then h5]
  have scale : POS_SCALE ≠ 0 := by decide
  generalize mostIs : (byteArrayReadU64 table 192).toNat * (byteArrayReadU64 table 184).toNat / POS_SCALE.toNat = most
  have run : mulDiv64 (byteArrayReadU64 table 192) (byteArrayReadU64 table 184) POS_SCALE s =
      if most < 2 ^ 64 then .ok (UInt64.ofNat most) s else .err Err.arithmeticOverflow s := by
    rw [mulDiv64_eval, mostIs]
    simp only [ne_eq, scale, not_false_eq_true, true_and]
  by_cases mostFits : most < 2 ^ 64
  case neg =>
    rw [ite_eq_right mostFits] at run
    rw [ite_eq_left mostFits]
    exact fail_then run
  rw [ite_eq_left mostFits] at run
  have mostWord : (UInt64.ofNat most).toNat = most := UInt64.toNat_ofNat_of_lt' mostFits
  have test := spreadFits_iff (byteArrayReadU64 table 176) (UInt64.ofNat most) (byteArrayReadU64 table 272)
    (byteArrayReadU64 table 288) spread
  rw [mostWord] at test
  rw [ite_eq_right (not_not_intro mostFits), load_then run, require_then]
  by_cases fitting : 100 * ((byteArrayReadU64 table 176).toNat + most) +
      (byteArrayReadU64 table 288).toNat * (byteArrayReadU64 table 272).toNat < 2 ^ 64
  case neg =>
    rw [ite_eq_left fitting, ite_eq_right (fun h => fitting (test.mp h))]
  rw [ite_eq_right (not_not_intro fitting), ite_eq_left (test.mpr fitting)]
  have r1 := spot 584 (by decide)
  have r2 := spot 648 (by decide)
  have r3 := spot 712 (by decide)
  simp only [UInt64.reduceToNat] at r1 r2 r3
  rw [load_then r1, require_then]
  generalize realIs : byteArrayReadU64 table (584 + 8 * p) = real
  by_cases noted : real = 0
  · subst noted
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have on : (real != 0) = true := by simpa using noted
  rw [ite_eq_right noted]
  simp only [on, ↓reduceIte]
  rw [load_then r2, load_then r3, require_then]
  generalize publishedIs : byteArrayReadU64 table (648 + 8 * p) = published
  generalize secondsIs : (byteArrayReadU64 table (712 + 8 * p) != 0) = inSeconds
  cases fresh : freshAt inSeconds ⟨slot, time⟩ published (byteArrayReadU64 table 272)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.true_eq_false, ↓reduceIte]
  have half := halfOf_eval q (byteArrayReadU64 table 192) count (byteArrayReadU64 table 176) a.takerBuys few long spread
  by_cases marks : ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE
  case neg =>
    rw [ite_eq_right marks] at half
    rw [ite_eq_left marks]
    exact fail_then half
  rw [ite_eq_left marks] at half
  rw [ite_eq_right (not_not_intro marks), load_then half]
  generalize halfIs : halfAfter (byteArrayReadU64 table 176).toNat
    (value data (byteArrayReadU64 table 192) (· == a.takerBuys) count.toNat)
    (value data (byteArrayReadU64 table 192) (fun b => !(b == a.takerBuys)) count.toNat) = h
  have hLe : h ≤ (byteArrayReadU64 table 176).toNat := by
    rw [← halfIs]
    unfold halfAfter
    split <;> omega
  have nowIs : (if inSeconds then time else slot) =
      (if inSeconds then (⟨slot, time⟩ : Now).time else (⟨slot, time⟩ : Now).slot) :=
    rfl
  have old_ := young_age inSeconds ⟨slot, time⟩ (byteArrayReadU64 table 272) published fresh
  rw [← nowIs] at old_ ⊢
  generalize (if inSeconds then time else slot) = now at old_ ⊢
  have ageNat : (if now > published then now - published else 0).toNat = now.toNat - published.toNat := by
    split
    · next gt =>
      have := UInt64.lt_iff_toNat_lt.mp gt
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    · next le =>
      have : ¬ published.toNat < now.toNat := fun x => le (UInt64.lt_iff_toNat_lt.mpr x)
      rw [UInt64.toNat_zero]
      omega
  have filled : (capped a.qty (byteArrayReadU64 table 192)).toNat ≤ (byteArrayReadU64 table 192).toNat := by
    unfold capped
    split
    · next le => exact UInt64.le_iff_toNat_le.mp le
    · exact Nat.le_refl _
  have move : (capped a.qty (byteArrayReadU64 table 192)).toNat * (byteArrayReadU64 table 184).toNat /
      POS_SCALE.toNat ≤ most :=
    mostIs ▸ Nat.div_le_div_right (Nat.mul_le_mul_right _ filled)
  have small : 100 * (h + (capped a.qty (byteArrayReadU64 table 192)).toNat * (byteArrayReadU64 table 184).toNat /
        POS_SCALE.toNat) + (byteArrayReadU64 table 288).toNat *
        (if now > published then now - published else 0).toNat < 2 ^ 64 := by
    have aged : (byteArrayReadU64 table 288).toNat * (if now > published then now - published else 0).toNat ≤
        (byteArrayReadU64 table 288).toNat * (byteArrayReadU64 table 272).toNat :=
      Nat.mul_le_mul_left _ (ageNat ▸ old_)
    omega
  have done := answer_eval d s j jNat room a.takerBuys a.mark a.bandBps (capped a.qty (byteArrayReadU64 table 192))
    (byteArrayReadU64 table 184) h (by omega) real (if now > published then now - published else 0)
    (byteArrayReadU64 table 288) (UInt64.le_iff_toNat_le.mp params.2.2.2.1)
    (UInt64.le_iff_toNat_le.mp params.2.2.2.2) small
  rw [ageNat] at done
  exact done

end

theorem refines {n : Nat} {α : Type} (context : Fin n) (count : α → UInt64) (now : α → Now) :
    (quoteLoop context count now).Refines := by
  intro a x p j valid below table s ready
  obtain ⟨sized, few, long, countIs⟩ := valid
  have size : table.size = 776 := by
    have whole : table.size < 2 ^ 64 := by have := ready.room; omega
    have low := congrArg UInt64.toNat sized
    rw [← show table.size = (x.acct context).data.size from ready.size, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt whole] at low
    exact low
  have jc : j.toNat < (count a).toNat := UInt64.lt_iff_toNat_lt.mp below
  let d := AccountView.dataPtr (p.slot context)
  have m : Held s d table := ⟨ready.holds, Nat.le_of_lt ready.room⟩
  have q : Held s p.ix.ptr x.ix := ⟨ready.ix, ready.ixRoom⟩
  have room : d.toNat + 776 < 2 ^ 64 := size ▸ ready.room
  have run := quoteOne_eval m q size room (count a) j (now a).slot (now a).time countIs jc few long
  change StepLoop.Runs _ (quoteOne d p.ix.ptr j (now a).slot (now a).time) s
    (((quoteE x.ix table (now a) (count a) j.toNat).map _).map _)
  unfold StepLoop.Runs
  cases result : quoteE x.ix table (now a) (count a) j.toNat with
  | error e =>
    rw [show (⟨(now a).slot, (now a).time⟩ : Now) = now a from rfl, result] at run
    exact ⟨s, run⟩
  | ok r =>
    rw [show (⟨(now a).slot, (now a).time⟩ : Now) = now a from rfl, result] at run
    dsimp only [Except.map]
    rw [UInt64.ofNat_toNat]
    refine ⟨_, run, stored m (size ▸ room) _ ?_⟩
    intro w member
    simp only [quoteWords, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow] <;> omega

end Percolator.PropAmm
