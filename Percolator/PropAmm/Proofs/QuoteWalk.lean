import Percolator.PropAmm.Proofs.Discount
import Percolator.LimitBook.Proofs.FillStore

/-!
# The loops of a quote: the search for the market and the values of the two sides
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
    have product := product_le (capped (itemAt ix n).qty maxFill) _ (marks n (Nat.lt_succ_self n))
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
    have isAsked : byteArrayReadU64 data (16 + 48 * i.toNat + 16) = (itemAt data i.toNat).qty := rfl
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
        n.nat + (capped (itemAt data i.toNat).qty maxFill).toNat * (itemAt data i.toNat).mark.toNat < 2 ^ 128 := by
      intro pick n h
      have old := value_le data maxFill pick i.toNat marks
      have product := product_le (capped (itemAt data i.toNat).qty maxFill) _ good
      have : i.toNat * most ≤ 7 * most := Nat.mul_le_mul_right _ (by omega)
      have := room_128
      omega
    have run : sides ix maxFill i count side mine other s =
        (if (itemAt data i.toNat).takerBuys == side then
          sides ix maxFill (i + 1) count side
            (mine.addProduct (capped (itemAt data i.toNat).qty maxFill) (itemAt data i.toNat).mark) other
        else sides ix maxFill (i + 1) count side mine
          (other.addProduct (capped (itemAt data i.toNat).qty maxFill) (itemAt data i.toNat).mark)) s := by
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

theorem listed_eval (m : Held s d table) (size : table.size = 776) (market count : UInt64) (few : count.toNat ≤ 8) :
    ∀ (left : Nat) (i : UInt64), count.toNat - i.toNat = left →
      listed d market i count s =
        match (List.range' i.toNat left).find? (fun k => byteArrayReadU64 table (208 + 8 * k) == market) with
        | some k => .ok (UInt64.ofNat k) s
        | none => .err marketNotAllowed s := by
  intro left
  induction left with
  | zero =>
    intro i none_
    have done : ¬ i < count := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    rw [listed, dite_eq_right done]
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
    rw [listed, dite_eq_left below, List.range'_succ, List.find?_cons]
    simp only [Bind.bind, SolanaM.bind, word]
    by_cases hit : byteArrayReadU64 table (208 + 8 * i.toNat) == market
    · simp only [hit, ↓reduceIte, UInt64.ofNat_toNat]
      rfl
    · simp only [hit, Bool.false_eq_true, ↓reduceIte, rest]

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

end

end Percolator.PropAmm
