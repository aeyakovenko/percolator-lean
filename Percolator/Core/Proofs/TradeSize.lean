import Percolator.Core.Proofs.TradeEffects

/-! # The size of a position after a fill, also in a market that a liquidation has cut

In a cut market a side has more units than contracts, and what a trader adds or takes off is rounded. `move_runs`: the
side moves all the same. `fill_margins`: the margins of the new positions are at most those of the agreed size with a
small cushion (`askedMargin`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeSize

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl.TradeFill
open Percolator.Core.Audit.Positions (ShareKept UNITS_PER_CONTRACT)
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split Split.charged Split.takenOff)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks
open Percolator.Core.Proofs.TradeEffects (heldOf position Sound)

/-! ## The sides -/

/-- **A side moves**, cut or not: if no more is added than taken off, or if it still has its share of contracts. -/
theorem move_runs {s : Side} {had held removes adds : UInt64} (hC : s.contracts.toNat ≤ s.units.toNat)
    (raw : s.units ≤ MAX_RAW) (hHad : had.toNat ≤ s.units.toNat)
    (hHeld : held.toNat = TradeSides.worth s.units.toNat s.contracts.toNat had.toNat) (hr : removes ≤ held)
    (small : s.contracts.toNat - removes.toNat + adds.toNat ≤ 10 ^ 13)
    (room : adds.toNat ≤ removes.toNat ∨
      ((s.contracts = 0 → s.units = 0) ∧ ShareKept s.contracts.toNat s.units.toNat)) :
    ∃ s' taken added, (move s had held removes adds).eval = .ok (s', taken, added) := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have top : MAX_RAW.toNat = 10 ^ 16 := rfl
  -- taking off alone works: that gives the units taken
  obtain ⟨_, taken, h⟩ := move_works hC raw hHad hHeld hr
  have few := move_few hC hHad hHeld
  have mv := TradeSides.move_ok (UInt64.le_iff_toNat_le.mpr hC) (UInt64.le_iff_toNat_le.mpr hHad) hHeld hr h
  have enough := mv.enough
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at h
  obtain ⟨-, -, taken', h2, -, -, -, -, -, -, -, rfl, -⟩ := h
  rw [UInt64.le_iff_toNat_le] at raw hr
  have most : removes.toNat * s.units.toNat ≤ taken'.toNat * s.contracts.toNat := by
    rw [Scalar.eval_ite] at h2
    split at h2 <;> rename_i c <;> rw [decide_eq_true_eq] at c
    · obtain rfl := Except.ok.inj h2
      rw [c, hHeld]
      by_cases u : s.units.toNat = 0
      · rw [u, Nat.mul_zero]
        exact Nat.zero_le _
      · rw [TradeSides.worth_eq hC (by omega)]
        exact Nat.div_mul_le_self _ _
    · exact (mulDivCeil_exact h2).2.2.2.1
  have s1 := sub_toNat (a := s.contracts) (b := removes) (by omega)
  have s2 := sub_toNat (a := s.units) (b := taken') (by omega)
  -- the units added
  obtain ⟨added, h1, le⟩ : ∃ added, (Scalar.ite (adds = 0 ∨ s.units = s.contracts) (Scalar.pure adds)
      (mulDivFloor adds s.units s.contracts)).eval = .ok added ∧
        s.units.toNat - taken'.toNat + added.toNat ≤ 10 ^ 16 := by
    -- a side without contracts adds nothing, or is empty
    by_cases none_ : s.contracts.toNat = 0
    · have r0 : removes.toNat = 0 := by omega
      by_cases a0 : adds = 0
      · refine ⟨adds, by rw [Scalar.eval_ite, decide_eq_true (.inl a0)]; rfl, ?_⟩
        rw [a0, z]
        omega
      · have a1 : adds.toNat ≠ 0 := fun h => a0 (UInt64.toNat_inj.mp h)
        have u0 : s.units = 0 := (room.resolve_left (by omega)).1 (UInt64.toNat_inj.mp none_)
        have same : s.units = s.contracts := by
          rw [u0]
          exact (UInt64.toNat_inj.mp none_).symm
        refine ⟨adds, by rw [Scalar.eval_ite, decide_eq_true (.inr same)]; rfl, ?_⟩
        rw [u0, z]
        omega
    · have pos : 0 < s.contracts.toNat := Nat.pos_of_ne_zero none_
      -- what any such number of units leaves
      have fits (x : Nat) (hx : x * s.contracts.toNat ≤ adds.toNat * s.units.toNat) :
          s.units.toNat - taken'.toNat + x ≤ 10 ^ 16 := by
        have left : (s.units.toNat - taken'.toNat) * s.contracts.toNat + taken'.toNat * s.contracts.toNat =
            s.units.toNat * s.contracts.toNat := by
          rw [← Nat.add_mul]
          congr 1
          omega
        rcases room with r | ⟨-, r⟩
        · have := Nat.mul_le_mul_right s.units.toNat r
          have : x ≤ taken'.toNat := Nat.le_of_mul_le_mul_right (by omega) pos
          omega
        · have r := r.resolve_left none_
          rw [UNITS_PER_CONTRACT] at r
          have all : (s.contracts.toNat - removes.toNat + adds.toNat) * s.units.toNat + removes.toNat * s.units.toNat =
              s.contracts.toNat * s.units.toNat + adds.toNat * s.units.toNat := by
            rw [← Nat.add_mul, ← Nat.add_mul]
            congr 1
            omega
          have up := Nat.mul_le_mul small r
          have e : 10 ^ 13 * (1000 * s.contracts.toNat) = 10 ^ 16 * s.contracts.toNat := by omega
          rw [Nat.mul_comm s.contracts.toNat s.units.toNat] at all
          refine Nat.le_of_mul_le_mul_right ?_ pos
          rw [Nat.add_mul]
          omega
      by_cases c : adds = 0 ∨ s.units = s.contracts
      · exact ⟨adds, by rw [Scalar.eval_ite, decide_eq_true c]; rfl, fits _ (Nat.mul_le_mul_left _ hC)⟩
      · have q := fits (adds.toNat * s.units.toNat / s.contracts.toNat) (Nat.div_mul_le_self _ _)
        obtain ⟨added, h⟩ := floor_works (a := adds) (b := s.units) (d := s.contracts) pos (by omega)
        refine ⟨added, by rw [Scalar.eval_ite, decide_eq_false c]; exact h, ?_⟩
        rw [(mulDivFloor_exact h).2.2.1]
        exact q
  have b1 := s.contracts.toNat_lt
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  refine ⟨_, taken', added, added, h1, taken', h2, _, add_works (by omega) _, _, add_works (by omega) _, (), ?_, rfl⟩
  rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, add_toNat (by omega)]
  omega

/-! ## The margins -/

/-- The cushion of the promises (`TradeText.cushion`). -/
def cushionOf (t : Terms) (m : Book) (size : Nat) (bps : UInt64) : Nat :=
  if m.long.contracts = m.long.units ∧ m.short.contracts = m.short.units then 0 else
    ceilDiv (ceilDiv (2 * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat + ceilDiv (size + 2) 2000000

/-- The margin that is asked before the trade for a position of `size` contracts (`TradeText.marginOf`). -/
def askedMargin (t : Terms) (m : Book) (size : Nat) (bps : UInt64) : Nat :=
  if size = 0 then 0 else
    max (ceilDiv (ceilDiv (size * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat) t.minMargin.toNat +
      cushionOf t m size bps

theorem ceil_add (a b d : Nat) : ceilDiv (a + b) d ≤ ceilDiv a d + ceilDiv b d := by
  simp only [Proofs.Settle.ceilDiv_eq]
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · simp
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
  have h1 := Nat.lt_div_mul_add (a := a + d - 1) pos
  have h2 := Nat.lt_div_mul_add (a := b + d - 1) pos
  rw [Nat.succ_mul, Nat.add_mul]
  omega

theorem ceil_mono {a b : Nat} (d : Nat) (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  simp only [Proofs.Settle.ceilDiv_eq]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

/-- Units stand for at most one contract more, rounded up, than rounded down. -/
theorem up_down (s : Side) (u : UInt64) : contractsNat s u ≤ heldOf s u + 1 ∧
    (s.contracts = s.units → contractsNat s u = heldOf s u) := by
  unfold contractsNat heldOf TradeSides.worth
  simp only [UInt64.le_iff_toNat_le]
  split
  · exact ⟨Nat.le_succ _, fun _ => rfl⟩
  · rename_i c
    refine ⟨?_, fun e => absurd (Nat.le_of_eq (congrArg UInt64.toNat e.symm)) c⟩
    have pos : 0 < s.units.toNat := by omega
    simp only [Proofs.Settle.ceilDiv_eq]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
    have := Nat.lt_div_mul_add (a := u.toNat * s.contracts.toNat) pos
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- At most two contracts more than agreed: the cushion covers it. In an uncut market there is nothing to cover. -/
theorem margin_asked {t : Terms} {m : Book} {s : Side} {u : UInt64} {size : Nat} (bps : UInt64)
    (none_ : size = 0 → u = 0) (near : contractsNat s u ≤ size + 2)
    (exact_ : m.long.contracts = m.long.units ∧ m.short.contracts = m.short.units →
      s.units ≤ s.contracts ∧ contractsNat s u = size) :
    marginNat t.toTerms s u bps ≤ askedMargin t m size bps := by
  unfold marginNat askedMargin cushionOf
  dsimp only
  by_cases gone : u = 0
  · rw [ite_eq_left gone]
    exact Nat.zero_le _
  rw [ite_eq_right gone, ite_eq_right fun e => gone (none_ e)]
  by_cases uncut : m.long.contracts = m.long.units ∧ m.short.contracts = m.short.units
  · obtain ⟨whole, e⟩ := exact_ uncut
    rw [ite_eq_left uncut, ite_eq_left whole, e, Nat.max_comm]
    exact Nat.le_refl _
  rw [ite_eq_right uncut]
  have value : ceilDiv (ceilDiv (contractsNat s u * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat ≤
      ceilDiv (ceilDiv (size * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
        ceilDiv (ceilDiv (2 * t.mark.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat := by
    have one : ceilDiv (contractsNat s u * t.mark.toNat) POS_SCALE.toNat ≤
        ceilDiv (size * t.mark.toNat) POS_SCALE.toNat + ceilDiv (2 * t.mark.toNat) POS_SCALE.toNat := by
      refine Nat.le_trans (ceil_mono _ (Nat.mul_le_mul_right _ near)) ?_
      rw [Nat.add_mul]
      exact ceil_add _ _ _
    refine Nat.le_trans (ceil_mono _ (Nat.mul_le_mul_right _ one)) ?_
    rw [Nat.add_mul]
    exact ceil_add _ _ _
  have extra : (if s.units ≤ s.contracts then 0 else ceilDiv (contractsNat s u) 2000000) ≤
      ceilDiv (size + 2) 2000000 := by
    split
    · exact Nat.zero_le _
    · exact ceil_mono _ near
  omega

/-- The size of a position in contracts, on the side where it stands. -/
theorem size_of {m : Book} {long short : UInt64} (one : long = 0 ∨ short = 0) :
    heldOf (Proofs.TradeFill.sideOf m long short) (long + short) =
      ((heldOf m.long long : Int) - heldOf m.short short).natAbs := by
  have zeroL := Proofs.TradeEffects.heldOf_zero m.long
  have zeroS := Proofs.TradeEffects.heldOf_zero m.short
  by_cases l : long = 0
  · subst l
    have e : heldOf (Proofs.TradeFill.sideOf m 0 short) (0 + short) = heldOf m.short short := by
      by_cases s : short = 0
      · subst s
        rw [zeroS]
        exact Proofs.TradeEffects.heldOf_zero _
      · rw [UInt64.zero_add]
        rfl
    rw [e, zeroL]
    omega
  · obtain rfl := one.resolve_left l
    have e : heldOf (Proofs.TradeFill.sideOf m long 0) (long + 0) = heldOf m.long long := by
      rw [UInt64.add_zero]
      simp only [heldOf, Proofs.TradeFill.sideOf, Proofs.TradeFill.pick_eq, ite_eq_right l]
    rw [e, zeroS]
    omega

/-- Nothing is left of a position whose whole size was taken off. -/
theorem all_gone {t : Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (position m a + o.qty.toNat = 0 → a'.long = 0 ∧ a'.short = 0) ∧
    (position m b - o.qty.toNat = 0 → b'.long = 0 ∧ b'.short = 0) := by
  obtain ⟨heldShort, heldLong, x, y, z, sold, bought, covered, shorted, hs, hl, some, -, -, -, -, mvL, mvS, -, -, -, -,
    pa, pb, -⟩ := (Proofs.TradeFill.fill_ok h).parts
  have q := UInt64.lt_iff_toNat_lt.mp some
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have bt := Proofs.TradeEffects.split_parts o.qty heldShort heldLong true
  have bf := Proofs.TradeEffects.split_parts o.qty heldShort heldLong false
  dsimp only at bt bf
  simp only [ite_true, Bool.false_eq_true, ite_false] at bt bf
  have movedL := TradeSides.move_ok sound.cut.1
    (UInt64.le_iff_toNat_le.mpr (by have := sound.within.1; omega)) hl (UInt64.le_iff_toNat_le.mpr bf.2.1) mvL
  have movedS := TradeSides.move_ok sound.cut.2
    (UInt64.le_iff_toNat_le.mpr (by have := sound.within.2; omega)) hs (UInt64.le_iff_toNat_le.mpr bt.2.1) mvS
  have hs' : heldOf m.short a.short = heldShort.toNat := hs.symm
  have hl' : heldOf m.long b.long = heldLong.toNat := hl.symm
  have zeroL := Proofs.TradeEffects.heldOf_zero m.long
  have zeroS := Proofs.TradeEffects.heldOf_zero m.short
  constructor <;> intro e <;> unfold position at e
  · have l0 : a.long = 0 := by
      rcases sound.oneSide.1 with l | s
      · exact l
      · rw [s, zeroS] at e
        omega
    rw [l0, zeroL] at e
    have none_ : (split o.qty heldShort heldLong).charged true = 0 := UInt64.toNat_inj.mp (by omega)
    rw [none_] at mvL
    have added := Proofs.TradeEffects.adds_nothing mvL
    have gone := movedS.all (by rw [← hs]; omega)
    rw [pa.units.1, pa.units.2, l0, added, gone]
    exact ⟨rfl, UInt64.sub_self _⟩
  · have s0 : b.short = 0 := by
      rcases sound.oneSide.2 with l | s
      · rw [l, zeroL] at e
        omega
      · exact s
    rw [s0, zeroS] at e
    have none_ : (split o.qty heldShort heldLong).charged false = 0 := UInt64.toNat_inj.mp (by omega)
    rw [none_] at mvS
    have added := Proofs.TradeEffects.adds_nothing mvS
    have gone := movedL.all (by rw [← hl]; omega)
    rw [pb.units.1, pb.units.2, s0, added, gone]
    exact ⟨UInt64.sub_self _, rfl⟩

/-- **What the margins are at most after a fill, told before it**: those of the agreed size with the cushion. -/
theorem fill_margins {t : Terms} {o : Order} {slot : UInt64} {m m' : Book} {a b a' b' : Position} {ta tb : Tally}
    (h : (fill t o slot m a b).eval = .ok (m', (a', ta), (b', tb))) (sound : Sound m a b) :
    (a'.mm.toNat ≤ askedMargin t m (position m a + o.qty.toNat).natAbs t.mmBps ∧
      a'.im.toNat ≤ askedMargin t m (position m a + o.qty.toNat).natAbs t.imBps) ∧
    (b'.mm.toNat ≤ askedMargin t m (position m b - o.qty.toNat).natAbs t.mmBps ∧
      b'.im.toNat ≤ askedMargin t m (position m b - o.qty.toNat).natAbs t.imBps) := by
  have gone := all_gone h sound
  have one := Proofs.TradeEffects.one_side_after h sound
  have placed := Proofs.TradeEffects.fill_placed h
  obtain ⟨-, -, -, -, -, -, -, e, g, pA, pB, e1, e2, g1, g2, whole⟩ := Proofs.TradeEffects.moves h sound
  obtain ⟨⟨_, _, _, _, longs⟩, _, _, _, _, shorts⟩ := Proofs.TradeEffects.sides_moved h sound
  have trader (y : Position) (size slack : Int) (is : position m' y = size + slack) (s1 : -1 ≤ slack) (s2 : slack ≤ 1)
      (exact_ : Proofs.TradeEffects.Uncut m → slack = 0) (one : y.long = 0 ∨ y.short = 0)
      (none_ : size = 0 → y.long = 0 ∧ y.short = 0) (bps : UInt64) :
      marginNat t.toTerms (Proofs.TradeFill.sideOf m' y.long y.short) (y.long + y.short) bps ≤
        askedMargin t m size.natAbs bps := by
    have size_ := size_of (m := m') one
    have round := up_down (Proofs.TradeFill.sideOf m' y.long y.short) (y.long + y.short)
    unfold position at is
    rw [size_, is] at round
    refine margin_asked bps (fun z => ?_) (by omega) fun u => ?_
    · obtain ⟨l, s⟩ := none_ (by omega)
      rw [l, s]
      rfl
    · have cutL := (longs.uncut u.1).1
      have cutS := (shorts.uncut u.2).1
      have same : (Proofs.TradeFill.sideOf m' y.long y.short).contracts =
          (Proofs.TradeFill.sideOf m' y.long y.short).units := by
        unfold Proofs.TradeFill.sideOf
        rw [cutL, cutS]
      refine ⟨by rw [same]; exact UInt64.le_refl _, ?_⟩
      rw [round.2 same, exact_ u, Int.add_zero]
  obtain ⟨-, mA, iA⟩ := placed a' List.mem_cons_self
  obtain ⟨-, mB, iB⟩ := placed b' (List.mem_cons_of_mem _ List.mem_cons_self)
  have tA := trader a' _ _ pA e1 e2 (fun u => (whole u).1) one.1 gone.1
  have tB := trader b' _ _ pB g1 g2 (fun u => (whole u).2) one.2 gone.2
  rw [mA, iA, mB, iB]
  exact ⟨⟨tA _, tA _⟩, tB _, tB _⟩

end Percolator.Core.Proofs.TradeSize
