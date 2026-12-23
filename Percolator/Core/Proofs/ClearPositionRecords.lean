import Percolator.Core.Audit.Positions
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.MarketWrites
import Percolator.Core.Proofs.Words

/-! # ClearDeadLeg: the market and the portfolio after the words are written -/
namespace Percolator.Core.Proofs.ClearPosition
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslSubWordAndSize
open Percolator.Core.Audit (positionIn)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Impl.ClearPosition Percolator.Core.Proofs.Words

theorem clear_of {ws : Contract.Words} {offs : List Nat} (h : ws.map (·.1.toNat) = offs) {o n : Nat}
    (c : ∀ a ∈ offs, o + n ≤ a ∨ a + 8 ≤ o) : Clear ws o n :=
  fun w hw => c _ (h ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)

theorem apart_of {ws : Contract.Words} {offs : List Nat} (h : ws.map (·.1.toNat) = offs) {o : Nat}
    (c : ∀ a ∈ offs, a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) : ∀ w ∈ ws, w.1.toNat = o ∨ o + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ o :=
  fun w hw => c _ (h ▸ List.mem_map.mpr ⟨w, hw, rfl⟩)

/-- The market after a long position was closed. -/
theorem market_long {d : ByteArray} (size : d.size = Rec.Market.size.toNat) (n : Numbers) :
    Rec.Market.readBytes (put d (marketWords 0 n)) = { Rec.Market.readBytes d with
      oiLong := n.contracts, rawBasisLong := n.units, activeLegs := n.openPositions } :=
  set_market size [.activeLegs n.openPositions, .rawBasisLong n.units, .oiLong n.contracts] rfl

/-- The market after a short position was closed. -/
theorem market_short {d : ByteArray} (size : d.size = Rec.Market.size.toNat) (n : Numbers) :
    Rec.Market.readBytes (put d (marketWords 8 n)) = { Rec.Market.readBytes d with
      oiShort := n.contracts, rawBasisShort := n.units, activeLegs := n.openPositions } :=
  set_market size [.activeLegs n.openPositions, .rawBasisShort n.units, .oiShort n.contracts] rfl

/-- Where the portfolio's words stand: the four sums, or inside the position. -/
theorem places {p : Place} {w : UInt64} {n : Numbers} (h : p.leg.toNat + 96 < 2 ^ 64) :
    ∀ x ∈ portfolioWords p w n, x.1.toNat ∈ [128, 120, 112, 104] ∨
      p.leg.toNat ≤ x.1.toNat ∧ x.1.toNat + 8 ≤ p.leg.toNat + 96 := by
  have at_ (o : UInt64) (ho : o.toNat ≤ 88) : p.leg.toNat ≤ (p.leg + o).toNat ∧
      (p.leg + o).toNat + 8 ≤ p.leg.toNat + 96 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · split at hx
    · simp only [freeWords, List.mem_cons, List.not_mem_nil, or_false, UInt64.add_assoc] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inr (at_ _ (by decide)) | exact .inr ⟨Nat.le_refl _, by dsimp only; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact .inr ⟨Nat.le_refl _, by dsimp only; omega⟩
  · simp only [sumWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inr (at_ _ (by decide)) | exact .inl (by simp only []; decide)

/-- No word touches the marker of the portfolio. -/
theorem portfolio_low {p : Place} {w : UInt64} {n : Numbers} (lo : 136 ≤ p.leg.toNat) (h : p.leg.toNat + 96 < 2 ^ 64) :
    Clear (portfolioWords p w n) 0 4 := fun x hx =>
  (places h x hx).elim (fun m => .inl ((show ∀ a ∈ [128, 120, 112, 104], 0 + 4 ≤ a by decide) _ m)) fun e => .inl
    (by omega)

/-- The portfolio's own numbers after the call. -/
theorem header_after {d : ByteArray} (size : d.size = 904) {p : Place} (lo : 136 ≤ p.leg.toNat)
    (hi : p.leg.toNat + 96 ≤ 904) (w : UInt64) (n : Numbers) :
    Rec.Portfolio.readBytes (put d (portfolioWords p w n)) = { Rec.Portfolio.readBytes d with
      capital := n.free, totalLockedMm := n.locked, totalMm := n.mm, totalIm := n.im } := by
  have where_ := places (p := p) (w := w) (n := n) (by omega)
  have c {o k : Nat} (h : o + k ≤ 136) (s : ∀ a ∈ [128, 120, 112, 104], o + k ≤ a ∨ a + 8 ≤ o) :
      Clear (portfolioWords p w n) o k := fun x hx => (where_ x hx).elim (s _) fun e => .inl (by omega)
  have a {o : Nat} (h : o + 8 ≤ 136) (s : ∀ a ∈ [128, 120, 112, 104], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) :
      ∀ x ∈ portfolioWords p w n, x.1.toNat = o ∨ o + 8 ≤ x.1.toNat ∨ x.1.toNat + 8 ≤ o :=
    fun x hx => (where_ x hx).elim (s _) fun e => .inr (.inl (by omega))
  have at_ (o : UInt64) (ho : o.toNat ≤ 88) {k : Nat} (hk : k ≤ 128) : (p.leg + o).toNat ≠ k := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have sums (k : Nat) (hk : k ≤ 128) (old : UInt64) :
      last (portfolioWords p w n) k old = last ((sumWords p.leg n).drop 4) k old := by
    have skip {ws : Contract.Words} (h : ∀ x ∈ ws, x.1.toNat ≠ k) (old : UInt64) : last ws k old = old := by
      induction ws generalizing old with
      | nil => rfl
      | cons y ws ih =>
        refine (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _).trans ?_
        exact ite_eq_right (h y List.mem_cons_self)
    have split_ : portfolioWords p w n = ((if p.empty then freeWords p.leg else
        [(p.leg, w &&& ~~~((0xFF : UInt64) <<< 8))]) ++ (sumWords p.leg n).take 4) ++ (sumWords p.leg n).drop 4 := by
      rw [List.append_assoc, List.take_append_drop]
      rfl
    rw [split_]
    unfold last
    rw [List.foldl_append]
    refine congrArg (List.foldl _ · _) (skip (fun x hx => ?_) old)
    rcases List.mem_append.mp hx with hx | hx
    · split at hx
      · simp only [freeWords, List.mem_cons, List.not_mem_nil, or_false, UInt64.add_assoc] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact at_ _ (by decide) hk | (dsimp only; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        dsimp only
        omega
    · simp only [sumWords, List.take, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals exact at_ _ (by decide) hk
  have v (o : Nat) (h : o ≤ 128 ∧ ∀ a ∈ [128, 120, 112, 104], a = o ∨ o + 8 ≤ a ∨ a + 8 ≤ o) :=
    (u64_put (d := d) (a (by omega) h.2) (by omega)).trans (sums o (by omega) _)
  svm_struct_congr
    [u32_other (c (o := 4) (by decide) (by decide)) d, key_other (c (o := 8) (by decide) (by decide)) d,
      key_other (c (o := 40) (by decide) (by decide)) d, key_other (c (o := 72) (by decide) (by decide)) d,
      v 104 (by decide), v 112 (by decide), v 120 (by decide), v 128 (by decide)]

/-- Every other place of the portfolio is as before. -/
theorem others_after {p : Place} {i j : Nat} (at_ : p.leg.toNat = 136 + i * 96) (hi : i < 8) (ne : j ≠ i)
    (w : UInt64) (n : Numbers) (d : ByteArray) : positionIn (put d (portfolioWords p w n)) j = positionIn d j := by
  rw [positionIn_eq, positionIn_eq]
  refine leg_other (fun x hx => ?_) d
  rcases places (by omega) x hx with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

theorem put_append (d : ByteArray) (a b : Contract.Words) : put d (a ++ b) = put (put d a) b := List.foldl_append

theorem put_cons (d : ByteArray) (w : UInt64 × UInt64) (ws : Contract.Words) :
    put d (w :: ws) = put (patch d w.1.toNat (u64ToLeBytes w.2)) ws := rfl

/-- With an unpaid gain the position stays, flat and without margin. -/
theorem kept_after {d : ByteArray} (size : d.size = 904) {p : Place} (hi : p.leg.toNat + 96 ≤ 904)
    (lo : 136 ≤ p.leg.toNat) (stays : p.empty = false) (n : Numbers) :
    legFrom (put d (portfolioWords p (byteArrayReadU64 d p.leg.toNat) n)) p.leg.toNat = { legFrom d p.leg.toNat with
      side := SIDE_FLAT, rawBasis := 0, lockedMm := 0, cachedMm := 0, cachedIm := 0 } := by
  generalize ho : p.leg.toNat = o at *
  have at_ (a : UInt64) (h : a.toNat ≤ 88) : (p.leg + a).toNat = o + a.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), ho]
  have offs : (portfolioWords p (byteArrayReadU64 d o) n).map (·.1.toNat) =
      [o, o + 88, o + 80, o + 72, o + 48, 128, 120, 112, 104] := by
    simp only [portfolioWords, stays, Bool.false_eq_true, ↓reduceIte, sumWords, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, ho, at_ Rec.Leg.lockedMmOff (by decide), at_ Rec.Leg.cachedImOff (by decide),
      at_ Rec.Leg.cachedMmOff (by decide), at_ Rec.Leg.rawBasisOff (by decide)]
    rfl
  have sums : (sumWords p.leg n).map (·.1.toNat) = [o + 88, o + 80, o + 72, o + 48, 128, 120, 112, 104] := by
    simp only [portfolioWords, stays, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.map_cons, List.cons.injEq] at offs
    exact offs.2
  have word : (byteArrayReadU64 d o) &&& ~~~((0xFF : UInt64) <<< 8) =
      patchWordU8 (byteArrayReadU64 d o) (UInt64.ofNat 1) 0 := by
    change _ = ((byteArrayReadU64 d o) &&& ~~~((0xFF : UInt64) <<< 8)) ||| 0
    rw [UInt64.or_zero]
  have b (k : Nat) (h : k < 8) : byteArrayRead (put d (portfolioWords p (byteArrayReadU64 d o) n)) (o + k) =
      if k = 1 then 0 else byteArrayRead d (o + k) := by
    simp only [portfolioWords, stays, Bool.false_eq_true, ↓reduceIte, put_append]
    refine (byte_other (clear_of sums fun a ha => ?_) _).trans ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    change byteArrayRead (patch d p.leg.toNat _) _ = _
    rw [ho, word, patchU8_byte d o 1 0 (by omega) (by decide)]
    simp only [Nat.add_left_cancel_iff]
  have u (k : Nat) (h : k = 8 ∨ k = 56 ∨ k = 64) :
      byteArrayReadU64 (put d (portfolioWords p (byteArrayReadU64 d o) n)) (o + k) = byteArrayReadU64 d (o + k) :=
    u64_other (clear_of offs fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega) d
  have w2 : byteArrayReadU16 (put d (portfolioWords p (byteArrayReadU64 d o) n)) (o + 2) = byteArrayReadU16 d (o +
    2) := by
    simp only [byteArrayReadU16, Nat.add_assoc]
    rw [b 2 (by decide), b 3 (by decide)]
    rfl
  have w4 : byteArrayReadU32 (put d (portfolioWords p (byteArrayReadU64 d o) n)) (o + 4) = byteArrayReadU32 d (o +
    4) := by
    simp only [byteArrayReadU32, Nat.add_assoc]
    rw [b 4 (by decide), b 5 (by decide), b 6 (by decide), b 7 (by decide)]
    rfl
  have z (k : Nat) (h : k = 48 ∨ k = 72 ∨ k = 80 ∨ k = 88) :
      byteArrayReadU64 (put d (portfolioWords p (byteArrayReadU64 d o) n)) (o + k) = 0 := by
    refine (u64_put (apart_of offs fun a ha => ?_) (by omega)).trans ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    simp only [last, portfolioWords, stays, Bool.false_eq_true, ↓reduceIte, sumWords, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil, ho, at_ Rec.Leg.lockedMmOff (by decide),
      at_ Rec.Leg.cachedImOff (by decide), at_ Rec.Leg.cachedMmOff (by decide), at_ Rec.Leg.rawBasisOff (by decide)]
    have e1 : Rec.Portfolio.totalImOff.toNat = 128 := rfl
    have e2 : Rec.Portfolio.totalMmOff.toNat = 120 := rfl
    have e3 : Rec.Portfolio.totalLockedMmOff.toNat = 112 := rfl
    have e4 : Rec.Portfolio.capitalOff.toNat = 104 := rfl
    have e6 : Rec.Leg.cachedImOff.toNat = 80 := rfl
    have e7 : Rec.Leg.cachedMmOff.toNat = 72 := rfl
    have e8 : Rec.Leg.rawBasisOff.toNat = 48 := rfl
    have e9 : Rec.Leg.lockedMmOff.toNat = 88 := rfl
    simp only [e1, e2, e3, e4, e6, e7, e8, e9]
    rw [ite_eq_right (show ¬ 104 = o + k by omega),
      ite_eq_right (show ¬ 112 = o + k by omega), ite_eq_right (show ¬ 120 = o + k by omega),
      ite_eq_right (show ¬ 128 = o + k by omega)]
    rcases h with rfl | rfl | rfl | rfl
    all_goals simp
  svm_struct_congr
    [b 0 (by decide), b 1 (by decide), w2, w4, u 8 (by decide),
      key_other (clear_of offs fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega) d,
      z 48 (by decide), u 56 (by decide), u 64 (by decide), z 72 (by decide), z 80 (by decide),
      z 88 (by decide)]

/-- Without an unpaid gain the first word of its place is zero. -/
theorem gone_after {d : ByteArray} (size : d.size = 904) {p : Place} (hi : p.leg.toNat + 96 ≤ 904)
    (lo : 136 ≤ p.leg.toNat) (gone : p.empty = true) (w : UInt64) (n : Numbers) (k : Nat) (hk : k < 8) :
    byteArrayRead (put d (portfolioWords p w n)) (p.leg.toNat + k) = 0 := by
  have e : portfolioWords p w n = (freeWords p.leg).take 6 ++ (((p.leg, 0) : UInt64 × UInt64) :: sumWords p.leg n) := by
    simp only [portfolioWords, gone, ↓reduceIte, freeWords, List.take, List.cons_append, List.nil_append]
  have at_ (a : UInt64) (h : a.toNat ≤ 88) : (p.leg + a).toNat = p.leg.toNat + a.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have sums : Clear (sumWords p.leg n) (p.leg.toNat + k) 1 := by
    intro x hx
    have a88 := at_ Rec.Leg.lockedMmOff (by decide)
    have a80 := at_ Rec.Leg.cachedImOff (by decide)
    have a72 := at_ Rec.Leg.cachedMmOff (by decide)
    have a48 := at_ Rec.Leg.rawBasisOff (by decide)
    have e6 : Rec.Leg.cachedImOff.toNat = 80 := rfl
    have e7 : Rec.Leg.cachedMmOff.toNat = 72 := rfl
    have e8 : Rec.Leg.rawBasisOff.toNat = 48 := rfl
    have e9 : Rec.Leg.lockedMmOff.toNat = 88 := rfl
    have e1 : Rec.Portfolio.totalImOff.toNat = 128 := rfl
    have e2 : Rec.Portfolio.totalMmOff.toNat = 120 := rfl
    have e3 : Rec.Portfolio.totalLockedMmOff.toNat = 112 := rfl
    have e4 : Rec.Portfolio.capitalOff.toNat = 104 := rfl
    simp only [sumWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      omega
  have first (d' : ByteArray) (h : d'.size = 904) :
      byteArrayRead (put d' (((p.leg, 0) : UInt64 × UInt64) :: sumWords p.leg n)) (p.leg.toNat + k) = 0 := by
    rw [put_cons, byte_other sums, patch_byte (by omega), ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have zero : ∀ k, k < 8 → (u64ToLeBytes 0)[k]? = some 0 := by decide
    rw [zero k hk]
    rfl
  have h := first (put d ((freeWords p.leg).take 6)) (by rw [put_size, size])
  rw [← put_append, ← e] at h
  exact h

/-- A place where only zeros are written reads zero. -/
theorem last_zero {ws : Contract.Words} {o : Nat} (zero : ∀ x ∈ ws, x.1.toNat = o → x.2 = 0) (old : UInt64)
    (some_ : old = 0 ∨ ∃ x ∈ ws, x.1.toNat = o) : last ws o old = 0 := by
  induction ws generalizing old with
  | nil => exact some_.resolve_right fun ⟨_, h, _⟩ => nomatch h
  | cons w ws ih =>
    refine ih (fun x hx => zero x (List.mem_cons_of_mem _ hx)) _ ?_
    by_cases e : w.1.toNat = o
    · exact .inl ((ite_eq_left e).trans (zero w List.mem_cons_self e))
    · dsimp only
      rw [ite_eq_right e]
      rcases some_ with h | ⟨x, hx, h⟩
      · exact .inl h
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd h e
        · exact .inr ⟨x, hx, h⟩

/-- Without an unpaid gain nothing is left of the position. -/
theorem gone_place {d : ByteArray} (size : d.size = 904) {p : Place} (hi : p.leg.toNat + 96 ≤ 904)
    (lo : 136 ≤ p.leg.toNat) (gone : p.empty = true) (w : UInt64) (n : Numbers)
    (paid : byteArrayReadU64 d (p.leg.toNat + 64) = 0) :
    legFrom (put d (portfolioWords p w n)) p.leg.toNat = Audit.noPosition := by
  have at_ (a : UInt64) (h : a.toNat ≤ 88) : (p.leg + a).toNat = p.leg.toNat + a.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have e : portfolioWords p w n = freeWords p.leg ++ sumWords p.leg n := by
    simp only [portfolioWords, gone, ↓reduceIte]
  have each {x : UInt64 × UInt64} (hx : x ∈ portfolioWords p w n) : (x.1.toNat < 136) ∨ (x.2 = 0 ∧
      ∃ a : UInt64, a.toNat ∈ [0, 8, 16, 24, 32, 40, 56, 48, 72, 80, 88] ∧ x.1.toNat = p.leg.toNat + a.toNat) := by
    rw [e] at hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [freeWords, List.mem_cons, List.not_mem_nil, or_false, UInt64.add_assoc] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact .inr ⟨rfl, _, by decide, at_ _ (by decide)⟩
        | exact .inr ⟨rfl, 0, by decide, rfl⟩
    · simp only [sumWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact .inr ⟨rfl, _, by decide, at_ _ (by decide)⟩
        | exact .inl (by simp only []; decide)
  have zero (o : UInt64) (ho : o.toNat ∈ [8, 16, 24, 32, 40, 48, 56, 72, 80, 88])
      (there : (p.leg + o, (0 : UInt64)) ∈ freeWords p.leg ++ sumWords p.leg n) :
      byteArrayReadU64 (put d (portfolioWords p w n)) (p.leg.toNat + o.toNat) = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have same := at_ o (by omega)
    refine (u64_put (fun x hx => ?_) (by omega)).trans
      (last_zero (fun x hx h => ?_) _ (.inr ⟨(p.leg + o, 0), ?_, same⟩))
    · rcases each hx with h | ⟨-, a, ha, h⟩
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega
    · rcases each hx with h' | ⟨h', -⟩
      · omega
      · exact h'
    · rw [e]
      exact there
  have zero (o : UInt64) (ho : o.toNat ∈ [8, 16, 24, 32, 40, 48, 56, 72, 80, 88])
      (there : o ∈ [Rec.Leg.marketIdOff, Rec.Leg.marketOff, Rec.Leg.marketOff + 8, Rec.Leg.marketOff + 16,
        Rec.Leg.marketOff + 24,
        Rec.Leg.rawBasisOff, Rec.Leg.entryKOff, Rec.Leg.cachedMmOff, Rec.Leg.cachedImOff, Rec.Leg.lockedMmOff]) :
      byteArrayReadU64 (put d (portfolioWords p w n)) (p.leg.toNat + o.toNat) = 0 := by
    refine zero o ho ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at there
    simp only [freeWords, sumWords, UInt64.add_assoc]
    rcases there with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  have gain : byteArrayReadU64 (put d (portfolioWords p w n)) (p.leg.toNat + 64) = 0 := by
    refine (u64_other (fun x hx => ?_) d).trans paid
    rcases each hx with h | ⟨-, a, ha, h⟩
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
  have first := gone_after size hi lo gone w n
  have owner : byteArrayReadPubkey (put d (portfolioWords p w n)) (p.leg.toNat + 16) = Pubkey.zero := by
    unfold byteArrayReadPubkey
    svm_struct_congr [zero 16 (by decide) (by decide), zero 24 (by decide) (by decide),
      zero 32 (by decide) (by decide), zero 40 (by decide) (by decide)]
  have rest : byteArrayReadU32 (put d (portfolioWords p w n)) (p.leg.toNat + 4) = 0 := by
    unfold byteArrayReadU32
    simp only [Nat.add_assoc, first 4 (by decide), first 5 (by decide), first 6 (by decide), first 7 (by decide)]
    rfl
  have pad : byteArrayReadU16 (put d (portfolioWords p w n)) (p.leg.toNat + 2) = 0 := by
    unfold byteArrayReadU16
    simp only [Nat.add_assoc, first 2 (by decide), first 3 (by decide)]
    rfl
  unfold Audit.noPosition
  svm_struct_congr
    [first 0 (by decide), first 1 (by decide), pad, rest,
      zero 8 (by decide) (by decide), owner, zero 48 (by decide) (by decide), zero 56 (by decide) (by decide), gain,
      zero 72 (by decide) (by decide), zero 80 (by decide) (by decide),
      zero 88 (by decide) (by decide)]

end Percolator.Core.Proofs.ClearPosition
