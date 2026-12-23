import Percolator.PropAmm.Quote
import Percolator.LimitBook.FillStore

/-!
# The compiled loop does what `quoteE` says (`percolator-lean#278`)
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract
open Percolator.LimitBook (Held stored load_then)

theorem require_eval (c : Bool) (e : UInt64) (s : SvmState) :
    SolanaM.require c e s = if c = true then .ok () s else .err e s := by
  cases c <;> rfl

theorem checkedAdd_eval (a b : UInt64) (s : SvmState) : checkedAdd64 a b s =
    if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) s else .err Err.arithmeticOverflow s := by
  have wraps : (a + b ≥ a) ↔ a.toNat + b.toNat < 2 ^ 64 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add]
    have := a.toNat_lt
    have := b.toNat_lt
    omega
  by_cases fits : a.toNat + b.toNat < 2 ^ 64
  · simp only [checkedAdd64, Bind.bind, SolanaM.bind, require_eval, decide_eq_true (wraps.mpr fits), ↓reduceIte, fits,
      Pure.pure, SolanaM.pure]
  · have no : ¬ a + b ≥ a := fun h => fits (wraps.mp h)
    simp only [checkedAdd64, Bind.bind, SolanaM.bind, require_eval, decide_eq_false no, Bool.false_eq_true, ↓reduceIte,
      fits]

theorem require_then {α : Type} (c : Bool) (e : UInt64) (f : Unit → SolanaM α) (s : SvmState) :
    (SolanaM.require c e >>= f) s = if c = true then f () s else .err e s := by
  cases c <;> rfl

theorem fail_then {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {e : UInt64} {s t : SvmState} (h : m s = .err e t) :
    (m >>= f) s = .err e t := by
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]

/-- One ask adds at most this to a value. -/
def most : Nat := 2 ^ 64 * MAX_PRICE.toNat

theorem product_le (qty mark : UInt64) (good : mark ≤ MAX_PRICE) : qty.toNat * mark.toNat ≤ most :=
  Nat.mul_le_mul (Nat.le_of_lt qty.toNat_lt) (UInt64.le_iff_toNat_le.mp good)

theorem value_le (ix : ByteArray) (maxFill : UInt64) (pick : UInt8 → Bool) (n : Nat)
    (marks : ∀ i < n, (itemAt ix i).mark ≤ MAX_PRICE) : value ix maxFill pick n ≤ n * most := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have before := ih fun i h => marks i (Nat.lt_succ_of_lt h)
    have product := product_le (capped (itemAt ix n).asked maxFill) _ (marks n (Nat.lt_succ_self n))
    rw [value, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- Eight asks, times the largest discount factor, still fit. -/
theorem room_128 : 9 * most * 5000 < 2 ^ 128 := by decide

section
variable {s : SvmState} {d ix : Ptr} {table data : ByteArray}

theorem sides_eval (q : Held s ix data) (maxFill count : UInt64) (side : UInt8) (few : count.toNat ≤ 8)
    (long : 16 + 48 * count.toNat ≤ data.size) :
    ∀ (left : Nat) (i : UInt64) (mine other : Notional), count.toNat - i.toNat = left → i.toNat ≤ count.toNat →
      (∀ k < i.toNat, (itemAt data k).mark ≤ MAX_PRICE) →
      mine.nat = value data maxFill (· == side) i.toNat →
      other.nat = value data maxFill (fun b => !(b == side)) i.toNat →
      if ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE then
        ∃ mine' other', sides ix maxFill i count side mine other s = .ok (mine', other') s ∧
          mine'.nat = value data maxFill (· == side) count.toNat ∧
          other'.nat = value data maxFill (fun b => !(b == side)) count.toNat
      else sides ix maxFill i count side mine other s = .err PErr.invalidParams s := by
  intro left
  induction left with
  | zero =>
    intro i mine other none_ le marks hm ho
    have same : i.toNat = count.toNat := by omega
    have done : ¬ i < count := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [ite_eq_left (same ▸ marks)]
    exact ⟨mine, other, by rw [sides, dite_eq_right done]; rfl, same ▸ hm, same ▸ ho⟩
  | succ left ih =>
    intro i mine other more le marks hm ho
    have below : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := StepLoop.next_toNat below
    have iNat : i.toNat < 8 := by omega
    have at_ : (16 + i * 48 : UInt64).toNat = 16 + 48 * i.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
      omega
    have item : ix + 16 + i * 48 = ix + (16 + i * 48) := by rw [UInt64.add_assoc]
    have field : ∀ k : UInt64, k.toNat ≤ 40 → ((16 + i * 48) + k).toNat = 16 + 48 * i.toNat + k.toNat := by
      intro k h
      rw [u64_add_toNat_noWrap (by omega), at_]
    have side_ := q.load8 (16 + i * 48) 0 (by rw [field 0 (by decide)]; simp; omega)
    have asked := q.load64 (16 + i * 48) 16 (by rw [field 16 (by decide)]; simp; omega)
    have mark := q.load64 (16 + i * 48) 24 (by rw [field 24 (by decide)]; simp; omega)
    rw [field 0 (by decide), UInt64.toNat_zero, Nat.add_zero] at side_
    rw [field 16 (by decide)] at asked
    rw [field 24 (by decide)] at mark
    simp only [UInt64.reduceToNat] at asked mark
    have isMark : byteArrayReadU64 data (16 + 48 * i.toNat + 24) = (itemAt data i.toNat).mark := rfl
    have isAsked : byteArrayReadU64 data (16 + 48 * i.toNat + 16) = (itemAt data i.toNat).asked := rfl
    have isSide : byteArrayRead data (16 + 48 * i.toNat) = (itemAt data i.toNat).takerBuys := rfl
    rw [isMark] at mark
    rw [isAsked] at asked
    rw [isSide] at side_
    by_cases good : (itemAt data i.toNat).mark ≤ MAX_PRICE
    case neg =>
      have bad : ¬ ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE := fun all =>
        good (all _ (UInt64.lt_iff_toNat_lt.mp below))
      rw [ite_eq_right bad]
      rw [sides, dite_eq_left below]
      simp only [item, Bind.bind, SolanaM.bind, side_, asked, mark, require_eval, decide_eq_false good,
        Bool.false_eq_true, ↓reduceIte]
    have marks' : ∀ k < (i + 1).toNat, (itemAt data k).mark ≤ MAX_PRICE := by
      intro k h
      rcases Nat.lt_succ_iff_lt_or_eq.mp (next ▸ h) with h | h
      · exact marks k h
      · exact h ▸ good
    have room : ∀ (pick : UInt8 → Bool) (n : Notional), n.nat = value data maxFill pick i.toNat →
        n.nat + (capped (itemAt data i.toNat).asked maxFill).toNat * (itemAt data i.toNat).mark.toNat < 2 ^ 128 := by
      intro pick n h
      have old := value_le data maxFill pick i.toNat marks
      have product := product_le (capped (itemAt data i.toNat).asked maxFill) _ good
      have : i.toNat * most ≤ 7 * most := Nat.mul_le_mul_right _ (by omega)
      have := room_128
      omega
    have run : sides ix maxFill i count side mine other s =
        (if (itemAt data i.toNat).takerBuys == side then
          sides ix maxFill (i + 1) count side
            (mine.addProduct (capped (itemAt data i.toNat).asked maxFill) (itemAt data i.toNat).mark) other
        else sides ix maxFill (i + 1) count side mine
          (other.addProduct (capped (itemAt data i.toNat).asked maxFill) (itemAt data i.toNat).mark)) s := by
      conv => lhs; rw [sides, dite_eq_left below]
      simp only [item, Bind.bind, SolanaM.bind, side_, asked, mark, require_eval, decide_eq_true good, ↓reduceIte,
        capped]
    rw [run]
    by_cases pick : (itemAt data i.toNat).takerBuys == side
    · rw [ite_eq_left pick]
      exact ih (i + 1) _ other (by omega) (by omega) marks'
        (by rw [addProduct_nat _ _ _ (room _ _ hm), next, value, ite_eq_left pick, hm])
        (by rw [next, value, ite_eq_right (by simp [pick]), Nat.add_zero, ho])
    · rw [ite_eq_right pick]
      exact ih (i + 1) mine _ (by omega) (by omega) marks'
        (by rw [next, value, ite_eq_right pick, Nat.add_zero, hm])
        (by rw [addProduct_nat _ _ _ (room _ _ ho), next, value, ite_eq_left (by simp [pick]), ho])

theorem listed_eval (m : Held s d table) (size : table.size = 272) (market count : UInt64) (few : count.toNat ≤ 8) :
    ∀ (left : Nat) (i : UInt64), count.toNat - i.toNat = left →
      listed d market i count s =
        if (List.range' i.toNat (count.toNat - i.toNat)).any (fun k => byteArrayReadU64 table (208 + 8 * k) == market)
        then .ok () s else .err marketNotAllowed s := by
  intro left
  induction left with
  | zero =>
    intro i none_
    have done : ¬ i < count := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [listed, dite_eq_right done, none_]
    rfl
  | succ left ih =>
    intro i more
    have below : i < count := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have next := StepLoop.next_toNat below
    have iNat : i.toNat < 8 := by omega
    have at_ : (208 + i * 8 : UInt64).toNat = 208 + 8 * i.toNat := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
      omega
    have word := m.load64 0 (208 + i * 8) (by rw [UInt64.zero_add, at_]; omega)
    rw [UInt64.zero_add, UInt64.add_zero, at_] at word
    have rest := ih (i + 1) (by omega)
    rw [next] at rest
    rw [listed, dite_eq_left below, StepLoop.list_from _ _ (UInt64.lt_iff_toNat_lt.mp below), List.any_cons]
    simp only [Bind.bind, SolanaM.bind, word]
    by_cases hit : byteArrayReadU64 table (208 + 8 * i.toNat) == market
    · simp only [hit, ↓reduceIte, Bool.true_or]
      rfl
    · simp only [hit, Bool.false_eq_true, ↓reduceIte, Bool.false_or, rest]

theorem halfOf_eval (q : Held s ix data) (maxFill count halfSpread : UInt64) (side : UInt8) (few : count.toNat ≤ 8)
    (long : 16 + 48 * count.toNat ≤ data.size) (spread : halfSpread.toNat ≤ 10000) :
    halfOf ix maxFill count halfSpread side s =
      if ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE then
        .ok (UInt64.ofNat (halfAfter halfSpread.toNat (value data maxFill (· == side) count.toNat)
          (value data maxFill (fun b => !(b == side)) count.toNat))) s
      else .err PErr.invalidParams s := by
  have run := sides_eval q maxFill count side few long count.toNat 0 ⟨0, 0⟩ ⟨0, 0⟩ rfl (Nat.zero_le _)
    (fun k h => absurd h (Nat.not_lt_zero k)) rfl rfl
  unfold halfOf
  by_cases good : ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE
  · rw [ite_eq_left good] at run ⊢
    obtain ⟨mine, other, ran, hm, ho⟩ := run
    have small : ∀ (pick : UInt8 → Bool), value data maxFill pick count.toNat * 5000 < 2 ^ 128 := by
      intro pick
      have le : value data maxFill pick count.toNat ≤ 9 * most :=
        Nat.le_trans (value_le data maxFill pick _ good) (Nat.mul_le_mul_right _ (by omega))
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) room_128
    have nat := discounted_nat halfSpread mine other spread (hm ▸ small _) (ho ▸ small _)
    have word : discounted halfSpread mine other = UInt64.ofNat (halfAfter halfSpread.toNat
        (value data maxFill (· == side) count.toNat) (value data maxFill (fun b => !(b == side)) count.toNat)) := by
      rw [← UInt64.ofNat_toNat (x := discounted halfSpread mine other), nat, hm, ho]
      rfl
    simp only [Bind.bind, SolanaM.bind, ran, Pure.pure, SolanaM.pure, word]
  · rw [ite_eq_right good] at run ⊢
    simp only [Bind.bind, SolanaM.bind, run]

theorem priceAt_eval (mark distance : UInt64) (takerBuys : UInt8) (s : SvmState) :
    priceAt mark distance takerBuys s =
      let delta := mark.toNat * distance.toNat / BPS_DEN.toNat
      if ¬ delta < 2 ^ 64 then .err Err.arithmeticOverflow s
      else if takerBuys ≠ 0 ∧ ¬ mark.toNat + delta < 2 ^ 64 then .err Err.arithmeticOverflow s
      else .ok (UInt64.ofNat (if takerBuys ≠ 0 then mark.toNat + delta else max 1 (mark.toNat - delta))) s := by
  have nonzero : BPS_DEN ≠ 0 := by decide
  unfold priceAt
  dsimp only
  generalize product : mark.toNat * distance.toNat / BPS_DEN.toNat = delta
  by_cases fits : delta < 2 ^ 64
  case neg =>
    rw [ite_eq_left fits]
    simp only [Bind.bind, SolanaM.bind, mulDiv64_eval, product, fits, and_false, ↓reduceIte]
  have word : (UInt64.ofNat delta).toNat = delta := UInt64.toNat_ofNat_of_lt' fits
  rw [ite_eq_right (not_not_intro fits)]
  simp only [Bind.bind, SolanaM.bind, mulDiv64_eval, product, ne_eq, nonzero, not_false_eq_true, fits, and_self,
    ↓reduceIte]
  by_cases buys : takerBuys = 0
  · simp only [buys, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, not_true_eq_false, false_and, Pure.pure,
      SolanaM.pure]
    congr 1
    apply UInt64.toNat_inj.mp
    have less : max 1 (mark.toNat - delta) < 2 ^ 64 := by
      have := mark.toNat_lt
      omega
    rw [UInt64.toNat_ofNat_of_lt' less]
    by_cases above : UInt64.ofNat delta < mark
    · have lt := UInt64.lt_iff_toNat_lt.mp above
      rw [word] at lt
      rw [ite_eq_left above, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), word]
      omega
    · have ge : ¬ delta < mark.toNat := fun h => above (UInt64.lt_iff_toNat_lt.mpr (by rwa [word]))
      rw [ite_eq_right above, UInt64.toNat_one]
      omega
  · have on : (takerBuys != 0) = true := by simpa using buys
    simp only [on, ↓reduceIte, checkedAdd_eval, word, buys, not_false_eq_true, true_and]
    by_cases room : mark.toNat + delta < 2 ^ 64
    · simp only [room, ↓reduceIte, not_true_eq_false]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, word, Nat.mod_eq_of_lt room, UInt64.toNat_ofNat_of_lt' room]
    · simp only [room, ↓reduceIte, not_false_eq_true]

/-- The tail of a step: price, check, store. -/
theorem answer_eval (d : Ptr) (s : SvmState) (j : UInt64) (jNat : j.toNat < 8) (room : d.toNat + 272 < 2 ^ 64)
    (takerBuys : UInt8) (mark band qty impact : UInt64) (h : Nat) (hSmall : h ≤ 10000) :
    match answerE takerBuys mark band qty impact h with
    | .ok r => answer d j takerBuys mark band qty impact (UInt64.ofNat h) s =
        .ok () (Contract.writeWords d s (quoteWords j r))
    | .error e => answer d j takerBuys mark band qty impact (UInt64.ofNat h) s = .err e s := by
  have hWord : (UInt64.ofNat h).toNat = h := UInt64.toNat_ofNat_of_lt' (show h < 2 ^ 64 by omega)
  have scale : POS_SCALE ≠ 0 := by decide
  unfold answerE answer
  dsimp only
  simp only [Bind.bind, SolanaM.bind, require_eval]
  generalize moveIs : qty.toNat * (impact).toNat / POS_SCALE.toNat = move
  by_cases sum : h + move < 2 ^ 64
  case neg =>
    rw [ite_eq_left sum]
    by_cases fits : move < 2 ^ 64
    · have moveWord : (UInt64.ofNat move).toNat = move := UInt64.toNat_ofNat_of_lt' fits
      simp only [mulDiv64_eval, moveIs, ne_eq, scale, not_false_eq_true, fits, and_self, ↓reduceIte, checkedAdd_eval,
        hWord, moveWord, sum]
    · simp only [mulDiv64_eval, moveIs, fits, and_false, ↓reduceIte]
  have fits : move < 2 ^ 64 := by omega
  have moveWord : (UInt64.ofNat move).toNat = move := UInt64.toNat_ofNat_of_lt' fits
  rw [ite_eq_right (not_not_intro sum)]
  simp only [mulDiv64_eval, moveIs, ne_eq, scale, not_false_eq_true, fits, and_self, ↓reduceIte, checkedAdd_eval,
    hWord, moveWord, sum]
  have distance : (if UInt64.ofNat h + UInt64.ofNat move ≤ band then UInt64.ofNat h + UInt64.ofNat move
      else band).toNat = min (h + move) band.toNat := by
    have added : (UInt64.ofNat h + UInt64.ofNat move).toNat = h + move := by
      rw [UInt64.toNat_add, hWord, moveWord, Nat.mod_eq_of_lt sum]
    split
    · next le =>
      have := UInt64.le_iff_toNat_le.mp le
      rw [added] at this ⊢
      omega
    · next gt =>
      have : ¬ h + move ≤ band.toNat := fun x => gt (UInt64.le_iff_toNat_le.mpr (by rwa [added]))
      omega
  simp only [priceAt_eval, distance]
  generalize deltaIs : mark.toNat * min (h + move) band.toNat / BPS_DEN.toNat = delta
  by_cases deltaFits : delta < 2 ^ 64
  case neg => simp only [deltaFits, not_false_eq_true, ↓reduceIte]
  by_cases addFits : takerBuys ≠ 0 ∧ ¬ mark.toNat + delta < 2 ^ 64
  · have buys := addFits.1
    have over := addFits.2
    simp only [deltaFits, not_true_eq_false, ↓reduceIte, ne_eq, buys, over, not_false_eq_true, and_self]
  simp only [deltaFits, not_true_eq_false, ↓reduceIte, addFits]
  generalize priceIs : (if takerBuys ≠ 0 then mark.toNat + delta else max 1 (mark.toNat - delta)) = price
  have priceFits : price < 2 ^ 64 := by
    rw [← priceIs]
    have := mark.toNat_lt
    split
    · next buys => exact Classical.not_not.mp fun no => addFits ⟨buys, no⟩
    · omega
  have priceWord : (UInt64.ofNat price).toNat = price := UInt64.toNat_ofNat_of_lt' priceFits
  have test : decide (UInt64.ofNat price ≤ MAX_PRICE) = decide (price ≤ MAX_PRICE.toNat) := by
    rw [decide_eq_decide, UInt64.le_iff_toNat_le, priceWord]
  simp only [test, decide_eq_true_eq]
  by_cases within : price ≤ MAX_PRICE.toNat
  case neg => simp only [within, ↓reduceIte, not_false_eq_true]
  simp only [within, ↓reduceIte, not_true_eq_false]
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
theorem quoteOne_eval (m : Held s d table) (q : Held s ix data) (size : table.size = 272)
    (room : d.toNat + 272 < 2 ^ 64) (count j : UInt64) (below : j.toNat < count.toNat) (few : count.toNat ≤ 8)
    (long : 16 + 48 * count.toNat ≤ data.size) :
    match quoteE data table count j.toNat with
    | .ok r => quoteOne d ix count j s = .ok () (Contract.writeWords d s (quoteWords j r))
    | .error e => quoteOne d ix count j s = .err e s := by
  have jNat : j.toNat < 8 := by omega
  have at_ : (16 + j * 48 : UInt64).toNat = 16 + 48 * j.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
    omega
  have item : ix + 16 + j * 48 = ix + (16 + j * 48) := by rw [UInt64.add_assoc]
  have field : ∀ k : UInt64, k.toNat ≤ 40 → ((16 + j * 48) + k).toNat = 16 + 48 * j.toNat + k.toNat := by
    intro k h
    rw [u64_add_toNat_noWrap (by omega), at_]
  have b0 := q.load8 (16 + j * 48) 0 (by rw [field 0 (by decide)]; simp; omega)
  have b1 := q.load8 (16 + j * 48) 1 (by rw [field 1 (by decide)]; simp; omega)
  have w8 := q.load64 (16 + j * 48) 8 (by rw [field 8 (by decide)]; simp; omega)
  have w16 := q.load64 (16 + j * 48) 16 (by rw [field 16 (by decide)]; simp; omega)
  have w24 := q.load64 (16 + j * 48) 24 (by rw [field 24 (by decide)]; simp; omega)
  have w32 := q.load64 (16 + j * 48) 32 (by rw [field 32 (by decide)]; simp; omega)
  rw [field 0 (by decide), UInt64.toNat_zero, Nat.add_zero] at b0
  rw [field 1 (by decide), UInt64.toNat_one] at b1
  rw [field 8 (by decide)] at w8
  rw [field 16 (by decide)] at w16
  rw [field 24 (by decide)] at w24
  rw [field 32 (by decide)] at w32
  simp only [UInt64.reduceToNat] at w8 w16 w24 w32
  have c1 := m.load8 0 201 (by rw [UInt64.zero_add]; simp; omega)
  have h1 := m.load64 0 176 (by rw [UInt64.zero_add]; simp; omega)
  have h2 := m.load64 0 184 (by rw [UInt64.zero_add]; simp; omega)
  have h3 := m.load64 0 192 (by rw [UInt64.zero_add]; simp; omega)
  simp only [UInt64.zero_add, UInt64.add_zero, UInt64.reduceToNat] at c1 h1 h2 h3
  have e0 : byteArrayRead data (16 + 48 * j.toNat) = (itemAt data j.toNat).takerBuys := rfl
  have e1 : byteArrayRead data (16 + 48 * j.toNat + 1) = (itemAt data j.toNat).old := rfl
  have e8 : byteArrayReadU64 data (16 + 48 * j.toNat + 8) = (itemAt data j.toNat).market := rfl
  have e16 : byteArrayReadU64 data (16 + 48 * j.toNat + 16) = (itemAt data j.toNat).asked := rfl
  have e24 : byteArrayReadU64 data (16 + 48 * j.toNat + 24) = (itemAt data j.toNat).mark := rfl
  have e32 : byteArrayReadU64 data (16 + 48 * j.toNat + 32) = (itemAt data j.toNat).band := rfl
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
  rw [item, load_then b0, load_then b1, load_then w8, load_then w16, load_then w24, load_then w32, require_then]
  by_cases old : a.old = 0
  case neg =>
    rw [ite_eq_left old]
    simp only [beq_iff_eq, old, ↓reduceIte]
  rw [ite_eq_right (not_not_intro old)]
  simp only [old, beq_self_eq_true, ↓reduceIte]
  rw [require_then]
  by_cases params : a.takerBuys ≤ 1 ∧ 0 < a.asked ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.band ≤ BPS_DEN
  case neg =>
    have no : (decide (a.takerBuys ≤ 1) && decide (a.asked > 0) && decide (a.mark > 0) &&
        decide (a.mark ≤ MAX_PRICE) && decide (a.band ≤ BPS_DEN)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact params ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    rw [ite_eq_left params]
    simp only [no, Bool.false_eq_true, ↓reduceIte]
  have yes : (decide (a.takerBuys ≤ 1) && decide (a.asked > 0) && decide (a.mark > 0) &&
      decide (a.mark ≤ MAX_PRICE) && decide (a.band ≤ BPS_DEN)) = true := by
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
  have list := listed_eval m size a.market (byteArrayRead table 201).toUInt64 (by omega)
    (byteArrayRead table 201).toNat 0 (by rw [allowed]; rfl)
  rw [UInt64.toNat_zero, Nat.sub_zero, ← List.range_eq_range', allowed] at list
  change listed d a.market 0 (byteArrayRead table 201).toUInt64 s =
    if isListed table a.market = true then .ok () s else .err marketNotAllowed s at list
  cases isIn : isListed table a.market
  · rw [isIn] at list
    rw [fail_then list]
    simp only [↓reduceIte]
  rw [isIn] at list
  have spreadTest : (byteArrayReadU64 table 176 ≤ BPS_DEN) = ((byteArrayReadU64 table 176).toNat ≤ 10000) :=
    propext UInt64.le_iff_toNat_le
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [load_then list, load_then h1, require_then]
  simp only [decide_eq_true_eq, spreadTest]
  by_cases spread : (byteArrayReadU64 table 176).toNat ≤ 10000
  case neg => simp only [spread, ↓reduceIte, not_false_eq_true]
  simp only [spread, ↓reduceIte, not_true_eq_false]
  rw [load_then h2, load_then h3]
  have half := halfOf_eval q (byteArrayReadU64 table 192) count (byteArrayReadU64 table 176) a.takerBuys few long spread
  by_cases marks : ∀ k < count.toNat, (itemAt data k).mark ≤ MAX_PRICE
  case neg =>
    rw [ite_eq_right marks] at half
    rw [ite_eq_left marks]
    rw [fail_then half]
  rw [ite_eq_left marks] at half
  rw [ite_eq_right (not_not_intro marks), load_then half]
  generalize halfIs : halfAfter (byteArrayReadU64 table 176).toNat
    (value data (byteArrayReadU64 table 192) (· == a.takerBuys) count.toNat)
    (value data (byteArrayReadU64 table 192) (fun b => !(b == a.takerBuys)) count.toNat) = h
  have hSmall : h ≤ 10000 := by
    rw [← halfIs]
    unfold halfAfter
    split <;> omega
  exact answer_eval d s j jNat room a.takerBuys a.mark a.band (capped a.asked (byteArrayReadU64 table 192))
    (byteArrayReadU64 table 184) h hSmall

end

theorem refines {n : Nat} {α : Type} (context : Fin n) (count : α → UInt64) : (quoteLoop context count).Refines := by
  intro a x p j valid below table s ready
  obtain ⟨sized, few, long⟩ := valid
  have size : table.size = 272 := by
    have whole : table.size < 2 ^ 64 := by have := ready.room; omega
    have low := congrArg UInt64.toNat sized
    rw [← show table.size = (x.acct context).data.size from ready.size, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt whole] at low
    exact low
  have jc : j.toNat < (count a).toNat := UInt64.lt_iff_toNat_lt.mp below
  let d := AccountView.dataPtr (p.slot context)
  have m : Held s d table := ⟨ready.holds, Nat.le_of_lt ready.room⟩
  have q : Held s p.ix.ptr x.ix := ⟨ready.ix, ready.ixRoom⟩
  have room : d.toNat + 272 < 2 ^ 64 := size ▸ ready.room
  have run := quoteOne_eval m q size room (count a) j jc few long
  change StepLoop.Runs _ (quoteOne d p.ix.ptr (count a) j) s (((quoteE x.ix table (count a) j.toNat).map _).map _)
  unfold StepLoop.Runs
  cases result : quoteE x.ix table (count a) j.toNat with
  | error e =>
    rw [result] at run
    exact ⟨s, run⟩
  | ok r =>
    rw [result] at run
    dsimp only [Except.map]
    rw [UInt64.ofNat_toNat]
    refine ⟨_, run, stored m (size ▸ room) _ ?_⟩
    intro w member
    simp only [quoteWords, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow] <;> omega

end Percolator.PropAmm
