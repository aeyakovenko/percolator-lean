import Percolator.Core.Proofs.LateKeeperMeasure
import Percolator.Core.Proofs.FactorTop

/-! # What one price update adds to what the positions owe

One side's index does not fall. A position of the other side owes at most its exact size times one step more, and on a
side that was cut 2000 index units more for each contract of that size. The market counts at least the exact sizes of
its positions, so all portfolios together owe at most that much more for the contracts of the larger side. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)

open Percolator.Core.Audit.Cranks in
theorem g2_price_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) : marketAt b k = marketAt a k ∨
      ∃ d : Price, d.ok ∧ d.c = a ∧ d.pid = dep.progId ∧ d.mkt.key = k ∧ marketAt b k = d.mkt.after := by
  cases e with
  | other _ => simp [UpdatesPrice] at price
  | ours metas sg data calls =>
    simp only [UpdatesPrice, decide_eq_true_eq] at price
    refine Proofs.Never.of_handler (op := IxOp.updateOracle) Percolator.Core.itself
      (Q := fun x y => x = a → marketAt y k = marketAt x k ∨
        ∃ d : Price, d.ok ∧ d.c = x ∧ d.pid = dep.progId ∧ d.mkt.key = k ∧ marketAt y k = d.mkt.after)
      s.reached price.1 s.step (fun d ok pid same _ => ?_) rfl
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have sane : Sane call.c call.pid dex := by
      change Sane d.c d.pid dex
      rw [same, pid]
      exact (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
    have sane' := price_sane call done dex sane
    have lim := call_limits dep s.reached call same pid done
    obtain ⟨-, -, is, only⟩ := price_effect call lim done
    have rich : ∀ x ∈ [call.mkt.key], (d.after.acctOrEmpty x).lamports ≠ 0 := by
      intro x m
      obtain rfl := List.mem_singleton.mp m
      change (call.after.acctOrEmpty call.mkt.key).lamports ≠ 0
      have eq : call.after.acctOrEmpty call.mkt.key = call.mkt.new := rfl
      have old : Audit.MarketAt call.mkt.old call.pid := by
        have allowed := (price_works call lim).mp done
        exact allowed.2.2.2.2.2.1
      have was : (call.c.acctOrEmpty call.mkt.key).lamports ≠ 0 := by
        have := old.1
        exact this
      have keeps : call.mkt.OnlyDataChanges := (price_effect call lim done).2.1
      rw [eq, keeps.2.1]
      exact was
    have after : d.committed.acctOrEmpty k = d.after.acctOrEmpty k :=
      Proofs.Never.committed_after d ok only rich k
    have at_ : marketAt d.committed k = marketAt d.after k := by
      unfold marketAt
      rw [after]
    by_cases mine : call.mkt.key = k
    · refine .inr ⟨call, done, rfl, pid, mine, ?_⟩
      rw [at_, ← mine]
      rfl
    · refine .inl ?_
      exact congrArg (fun x => Rec.Market.readBytes x.data) (only k (by simpa using Ne.symm mine))

/-- The factor of one side. -/
def factorOf (m : Rec.Market) (side : UInt8) : UInt64 := if side = SIDE_LONG then m.factorLong else m.factorShort

theorem sideFactor_eq (l : Rec.Leg) (m : Rec.Market) : sideFactor l m = factorOf m l.side := by
  unfold sideFactor factorOf
  simp only [beq_iff_eq]

/-- The extra of one update, in index units for each contract. -/
def bonus (m : Rec.Market) : Nat := if Uncut m then 0 else 2000

/-- The most that one update takes from a contract of the market, in index units. -/
def fullStep (m : Rec.Market) : Nat := m.markPrice.toNat * m.maxMoveBps.toNat / 10000 * K_SCALE.toNat

open Percolator.Core.Audit.Cranks in
/-- A price update of a market with positions moves the price within its budget. -/
theorem g2_step (d : Price) (lim : Positions.Limits d.mkt.before) (ok : d.ok) (full : ¬ d.empty) :
    d.step ≤ fullStep d.mkt.before := by
  unfold fullStep
  have allowed := (price_works d lim).mp ok
  unfold Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, moves, -⟩ := allowed
  obtain ⟨-, within, -⟩ := moves.resolve_left full
  have budget : d.budget ≤ d.mkt.before.markPrice.toNat * d.mkt.before.maxMoveBps.toNat / 10000 := by
    unfold Price.budget
    refine Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)
    split <;> omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ budget)
  have fund : d.funding ≤ (d.budget - d.diff) * K_SCALE.toNat := by
    unfold Price.funding
    rw [ite_eq_right full]
    exact Nat.min_le_right _ _
  have signed : (d.owed.sign * d.funding).natAbs ≤ d.funding := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_eq (Nat.one_mul _))
    rcases Int.lt_trichotomy d.owed 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      decide
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h]
      decide
  have scale : K_SCALE.toNat = 10000 := rfl
  unfold Price.step Price.gain
  unfold Price.diff at within fund
  rw [scale] at fund ⊢
  omega

open Percolator.Core.Audit.Cranks in
/-- One side's new index: it is not lower if that side wins, and else it falls by its factor's share of the step,
rounded up at most. -/
theorem side_index (d : Price) (wins : Bool) (factor k rem : UInt64) (small : rem.toNat < Audit.FACTOR_ONE)
    (nonneg : 0 ≤ d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)) :
    (wins = true → (k.toNat : Int) ≤ d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)) ∧
    (Audit.FACTOR_ONE : Int) * ((k.toNat : Int) - d.exact wins factor k rem / (Audit.FACTOR_ONE : Int)) ≤
      ((factor.toNat * d.step : Nat) : Int) + (Audit.FACTOR_ONE : Int) - 1 := by
  have one : Audit.FACTOR_ONE = 1000000000000000000 := by decide +kernel
  unfold Price.exact at nonneg ⊢
  generalize factor.toNat * d.step = loss at nonneg ⊢
  rw [one] at small nonneg ⊢
  cases wins
  · simp only [Bool.false_eq_true, ↓reduceIte, false_implies, true_and] at nonneg ⊢
    omega
  · simp only [↓reduceIte, forall_const] at nonneg ⊢
    omega

/-- A price moves the two sides against each other: one side's index does not fall, and the other's falls at most by
its factor's share of the step, rounded up. -/
theorem price_sides (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (held_ : (marketAt a k).holdersLong ≠ 0 ∨ (marketAt a k).holdersShort ≠ 0) :
    ∃ down : UInt8, (down = SIDE_LONG ∨ down = SIDE_SHORT) ∧ ∀ side, side = SIDE_LONG ∨ side = SIDE_SHORT →
      (side ≠ down → (index (marketAt a k) side).toNat ≤ (index (marketAt b k) side).toNat) ∧
      (Audit.FACTOR_ONE : Int) * ((index (marketAt a k) side).toNat - (index (marketAt b k) side).toNat) ≤
        (((factorOf (marketAt a k) side).toNat * fullStep (marketAt a k) : Nat) : Int) +
          (Audit.FACTOR_ONE : Int) - 1 := by
  have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
  have pos : (1 : Int) ≤ (Audit.FACTOR_ONE : Int) := by decide
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, pid, key, now⟩
  · refine ⟨SIDE_LONG, .inl rfl, fun side _ => ?_⟩
    rw [same, Int.sub_self, Int.mul_zero]
    exact ⟨fun _ => Nat.le_refl _, by omega⟩
  have before : d.mkt.before = marketAt a k := by
    rw [← at_, ← key]
    rfl
  rw [← before] at held_ ⊢
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have limits := (sane.2.2.1 k s.before).1
  rw [← before] at limits
  have full : ¬ d.empty := fun h => held_.elim (fun x => x h.2.2.1) (fun x => x h.2.2.2)
  have bound := g2_step d limits ok full
  have allowed := (Audit.Cranks.price_works d limits).mp ok
  unfold Audit.Cranks.Price.Allowed at allowed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := allowed
  have long := side_index d (decide (0 ≤ d.gain)) d.mkt.before.factorLong d.mkt.before.kLong d.mkt.before.remLong
    limits.2.2.2.2.2.1 nonneg
  have short_ := side_index d (decide (d.gain < 0)) d.mkt.before.factorShort d.mkt.before.kShort
    d.mkt.before.remShort limits.2.2.2.2.2.2.1 nonnegS
  have newL : (index (marketAt b k) SIDE_LONG).toNat = d.kLong.toNat := by
    have : index (marketAt b k) SIDE_LONG = UInt64.ofNat d.kLong.toNat := by
      rw [now, (Audit.Cranks.price_effect d limits ok).1]
      rfl
    rw [this, UInt64.toNat_ofNat_of_lt' fitsL]
  have newS : (index (marketAt b k) SIDE_SHORT).toNat = d.kShort.toNat := by
    have : index (marketAt b k) SIDE_SHORT = UInt64.ofNat d.kShort.toNat := by
      rw [now, (Audit.Cranks.price_effect d limits ok).1]
      rfl
    rw [this, UInt64.toNat_ofNat_of_lt' fitsS]
  have oldL : index d.mkt.before SIDE_LONG = d.mkt.before.kLong := rfl
  have oldS : index d.mkt.before SIDE_SHORT = d.mkt.before.kShort := by
    unfold index
    rw [ite_eq_right ne]
  have castL : (d.kLong.toNat : Int) = d.kLong := Int.toNat_of_nonneg nonneg
  have castS : (d.kShort.toNat : Int) = d.kShort := Int.toNat_of_nonneg nonnegS
  change (_ → _ ≤ d.kLong) ∧ _ ≤ _ at long
  change (_ → _ ≤ d.kShort) ∧ _ ≤ _ at short_
  have le (f : Nat) : ((f * d.step : Nat) : Int) ≤ ((f * fullStep d.mkt.before : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_left _ bound)
  refine ⟨if 0 ≤ d.gain then SIDE_SHORT else SIDE_LONG,
    by
      split
      · exact .inr rfl
      · exact .inl rfl,
    fun side which => ?_⟩
  rcases which with rfl | rfl
  · rw [oldL, newL, castL, show factorOf d.mkt.before SIDE_LONG = d.mkt.before.factorLong from rfl]
    refine ⟨fun other => ?_, Int.le_trans long.2 (by have := le d.mkt.before.factorLong.toNat; omega)⟩
    have up : 0 ≤ d.gain := by
      by_cases h : 0 ≤ d.gain
      · exact h
      · rw [ite_eq_right h] at other
        exact absurd rfl other
    have := long.1 (decide_eq_true up)
    omega
  · rw [oldS, newS, castS, show factorOf d.mkt.before SIDE_SHORT = d.mkt.before.factorShort from by
      unfold factorOf
      rw [ite_eq_right ne]]
    refine ⟨fun other => ?_, Int.le_trans short_.2 (by have := le d.mkt.before.factorShort.toNat; omega)⟩
    have down : d.gain < 0 := by
      by_cases h : 0 ≤ d.gain
      · rw [ite_eq_left h] at other
        exact absurd rfl other
      · omega
    have := short_.1 (decide_eq_true down)
    omega

/-! ## One position -/

/-- What the position loses for one written contract more: the change of `ahead`, rounded. -/
theorem loss_more (old new e : Int) (F lf : Nat) (pos : 0 < lf) :
    ((old - e) * F / lf - (new - e) * F / lf) * (lf : Int) ≤ (F : Int) * (old - new) + lf - 1 := by
  have one := Int.ediv_mul_le ((old - e) * F) (b := (lf : Int)) (by omega)
  have two := Int.lt_ediv_add_one_mul_self ((new - e) * F) (b := (lf : Int)) (by omega)
  have split : (F : Int) * (old - new) = (old - e) * F - (new - e) * F := by
    rw [← Int.sub_mul, Int.mul_comm]
    congr 1
    omega
  rw [Int.sub_mul, split]
  rw [Int.add_mul, Int.one_mul] at two
  omega

/-- The written contracts of a position lose at most its exact size times the step and the extra. -/
theorem written_loss {qty f lf step B : Nat} {old new e : Int} (pos : 0 < lf) (le : f ≤ lf)
    (top : lf ≤ Audit.FACTOR_ONE) (kept : f = 0 ∨ Audit.FACTOR_ONE ≤ 1000 * f)
    (fall : (Audit.FACTOR_ONE : Int) * (old - new) ≤ ((f * step : Nat) : Int) + (Audit.FACTOR_ONE : Int) - 1)
    (uncut : B = 0 ∧ f = Audit.FACTOR_ONE ∨ B = 2000) :
    (qty : Int) * ((old - e) * (Audit.FACTOR_ONE : Nat) / lf - (new - e) * (Audit.FACTOR_ONE : Nat) / lf) *
      (lf : Int) ≤ (qty : Int) * ((f * (step + B) : Nat) : Int) ∨ new ≥ old := by
  have one : Audit.FACTOR_ONE = 1000000000000000000 := by decide +kernel
  have more := loss_more old new e Audit.FACTOR_ONE lf pos
  rcases kept with zero | floor
  · right
    rw [zero, Nat.zero_mul, one] at fall
    omega
  left
  rw [Int.mul_assoc]
  refine Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  rcases uncut with ⟨none_, whole⟩ | cut
  · have full : lf = Audit.FACTOR_ONE := by omega
    have exact_ (x : Int) : x * (Audit.FACTOR_ONE : Nat) / (lf : Int) = x := by
      rw [full, Int.mul_ediv_cancel]
      rw [one]
      decide
    have drop : old - new ≤ (step : Int) := by
      rw [whole, Int.natCast_mul, one] at fall
      omega
    rw [exact_, exact_, none_, Nat.add_zero, whole, ← full, Int.natCast_mul, Int.mul_comm (lf : Int)]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  · refine Int.le_trans more ?_
    rw [cut, Nat.mul_add, Int.natCast_add]
    have : Audit.FACTOR_ONE + lf ≤ f * 2000 := by omega
    have := Int.ofNat_le.mpr this
    rw [Int.natCast_add, Int.natCast_mul] at this
    rw [Int.natCast_mul f 2000]
    omega

/-- The exact size of a position on a side, as a fraction, is not negative. -/
theorem exactOn_nonneg (side : UInt8) (m : Rec.Market) (l : Rec.Leg) : 0 ≤ exactOn side m l := by
  unfold exactOn
  split
  · rw [Rat.div_def, ← Rat.natCast_mul]
    refine Rat.mul_nonneg Rat.natCast_nonneg ?_
    by_cases zero : l.factor.toNat * Audit.PARTS = 0
    · rw [zero, Rat.natCast_ofNat, Rat.inv_zero]
      exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero zero)))
  · exact Rat.le_refl

/-- A loss of at most `exact size * C` is what the position owes more, at most. -/
theorem owes_more (m n : Rec.Market) (l : Rec.Leg) (bound : Rat) (nonneg : 0 ≤ bound)
    (lost : ((ahead m l - ahead n l : Int) : Rat) ≤ bound) : ((owes n l - owes m l : Int) : Rat) ≤ bound := by
  rcases Int.le_total (ahead m l - ahead n l) 0 with none_ | some
  · have : owes n l - owes m l ≤ 0 := by
      unfold owes
      omega
    exact Rat.le_trans (Rat.intCast_le_intCast.mpr this) nonneg
  · have : owes n l - owes m l ≤ ahead m l - ahead n l := by
      unfold owes
      omega
    exact Rat.le_trans (Rat.intCast_le_intCast.mpr this) lost

/-- One price update, for one position: it owes at most its exact size times `PARTS * C` more. `down` is the side whose
index may fall. -/
theorem position_step (m n : Rec.Market) (l : Rec.Leg) (down : UInt8) (pos : 0 < l.factor.toNat)
    (le : (factorOf m l.side).toNat ≤ l.factor.toNat) (top : l.factor.toNat ≤ Audit.FACTOR_ONE)
    (kept : (factorOf m l.side).toNat = 0 ∨ Audit.FACTOR_ONE ≤ 1000 * (factorOf m l.side).toNat)
    (up : l.side ≠ down → (index m l.side).toNat ≤ (index n l.side).toNat)
    (fall : (Audit.FACTOR_ONE : Int) * ((index m l.side).toNat - (index n l.side).toNat) ≤
      (((factorOf m l.side).toNat * fullStep m : Nat) : Int) + (Audit.FACTOR_ONE : Int) - 1)
    (uncut : bonus m = 0 ∧ (factorOf m l.side).toNat = Audit.FACTOR_ONE ∨ bonus m = 2000) :
    ((owes n l - owes m l : Int) : Rat) ≤ exactOn down m l * (Audit.PARTS * (fullStep m + bonus m) : Nat) := by
  have nonneg : 0 ≤ exactOn down m l * (Audit.PARTS * (fullStep m + bonus m) : Nat) :=
    Rat.mul_nonneg (exactOn_nonneg _ _ _) Rat.natCast_nonneg
  -- the index did not fall: nothing more is owed
  have still : (index m l.side).toNat ≤ (index n l.side).toNat →
      ((owes n l - owes m l : Int) : Rat) ≤ exactOn down m l * (Audit.PARTS * (fullStep m + bonus m) : Nat) := by
    intro rises
    refine owes_more m n l _ nonneg (Rat.le_trans (show (_ : Rat) ≤ ((0 : Int) : Rat) from Rat.intCast_le_intCast.mpr ?_) nonneg)
    unfold ahead
    have more : (((index m l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) ≤
        (((index n l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) :=
      Int.ediv_le_ediv (by omega) (Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _))
    have := Int.mul_le_mul_of_nonneg_left more (Int.natCast_nonneg l.qty.toNat)
    omega
  by_cases falls : l.side = down
  rotate_left
  · exact still (up falls)
  rcases written_loss (qty := l.qty.toNat) (e := l.entryK.toNat) pos le top kept fall uncut with more | rises
  rotate_left
  · exact still (by omega)
  refine owes_more m n l _ nonneg ?_
  have change : ahead m l - ahead n l = (l.qty.toNat : Int) *
      ((((index m l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) -
        (((index n l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int)) := by
    unfold ahead
    rw [Int.mul_sub]
  rw [change]
  generalize (l.qty.toNat : Int) *
    ((((index m l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int) -
      (((index n l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int)) = x
    at more ⊢
  have size : exactOn down m l = (l.qty.toNat * (factorOf m l.side).toNat : Rat) /
      (l.factor.toNat * Audit.PARTS : Nat) := by
    unfold exactOn
    rw [ite_eq_left falls, sideFactor_eq]
  have parts : (0 : Rat) < (Audit.PARTS : Rat) := Rat.natCast_pos.mpr (by decide)
  have factor : (0 : Rat) < (l.factor.toNat : Rat) := Rat.natCast_pos.mpr pos
  have cast := Rat.intCast_le_intCast.mpr more
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul] at cast
  refine Rat.le_of_mul_le_mul_right (c := (l.factor.toNat : Rat)) (Rat.le_trans cast ?_) factor
  rw [size]
  simp only [Rat.natCast_mul, Rat.div_def]
  have inv : ((l.factor.toNat : Rat) * (Audit.PARTS : Rat))⁻¹ * ((l.factor.toNat : Rat) * (Audit.PARTS : Rat)) = 1 :=
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.mul_pos factor parts))
  generalize ((l.factor.toNat : Rat) * (Audit.PARTS : Rat))⁻¹ = i at inv ⊢
  have same (q g P N f : Rat) : q * g * i * (P * N) * f = q * (g * N) * (i * (f * P)) := by
    grind
  rw [same, inv, Rat.mul_one]
  exact Rat.le_refl

/-! ## All portfolios -/

theorem g2_sublist_sum {L M : List Rat} (h : L.Sublist M) (nonneg : ∀ x ∈ M, 0 ≤ x) : L.sum ≤ M.sum := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons x _ ih =>
    rw [List.sum_cons]
    have := ih fun y m => nonneg y (List.mem_cons_of_mem _ m)
    have := nonneg x List.mem_cons_self
    grind
  | cons_cons x _ ih =>
    rw [List.sum_cons, List.sum_cons]
    have := ih fun y m => nonneg y (List.mem_cons_of_mem _ m)
    grind

theorem held_part (c : Chain) (p k : Pubkey) (f : Rec.Leg → Rat) (nonneg : ∀ l, 0 ≤ f l) :
    ((held c p k).map f).sum ≤ (((positions c p).filter (·.market = k)).map f).sum := by
  unfold held sided
  generalize positions c p = P
  refine g2_sublist_sum ((List.filter_sublist.filter _).map _) fun x m => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp m
  exact nonneg l

theorem g2_map_le (f g : Pubkey → Rat) (le : ∀ p, f p ≤ g p) : ∀ ps : List Pubkey, (ps.map f).sum ≤ (ps.map g).sum
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.sum_cons]
    have := g2_map_le f g le ps
    have := le p
    grind

/-- The exact sizes of the positions that these portfolios hold on a side are at most what the market counts there. -/
theorem held_sizes {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (market : MarketOf c pid dex k)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf c pid dex p) (side : UInt8)
    (which : side = SIDE_LONG ∨ side = SIDE_SHORT) :
    (ps.map fun p => ((held c p k).map (exactOn side (marketAt c k))).sum).sum ≤
      (max (marketAt c k).oiLong.toNat (marketAt c k).oiShort.toNat : Nat) := by
  have sums := sane.1 ps once all k market
  have ne : SIDE_SHORT ≠ SIDE_LONG := by decide
  have count : (ps.map fun p => (((positions c p).filter (·.market = k)).map (exactOn side (marketAt c k))).sum).sum ≤
      ((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Rat) := by
    have free : 0 ≤ withoutHolder c ps k side := by
      rcases which with rfl | rfl
      · exact sums.2.2.1
      · exact sums.2.2.2.1
    unfold withoutHolder at free
    simp only at free
    grind
  have most : ((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Rat) ≤
      (max (marketAt c k).oiLong.toNat (marketAt c k).oiShort.toNat : Nat) := by
    refine Rat.natCast_le_natCast.mpr ?_
    split <;> omega
  exact Rat.le_trans (Rat.le_trans (g2_map_le _ _ (fun p =>
    held_part c p k (exactOn side (marketAt c k)) (fun l => exactOn_nonneg _ _ _)) ps) count) most

theorem g2_all (c : Chain) (k : Pubkey) (m n : Rec.Market) (size : Rec.Leg → Rat) (C : Nat) : ∀ ps : List Pubkey,
    (∀ p ∈ ps, ∀ l ∈ held c p k, ((owes n l - owes m l : Int) : Rat) ≤ size l * C) →
    (((ps.map fun p => ((held c p k).map (owes n)).sum).sum -
        (ps.map fun p => ((held c p k).map (owes m)).sum).sum : Int) : Rat) ≤
      (ps.map fun p => ((held c p k).map size).sum).sum * C := by
  have one : ∀ L : List Rec.Leg, (∀ l ∈ L, ((owes n l - owes m l : Int) : Rat) ≤ size l * C) →
      ((((L.map (owes n)).sum - (L.map (owes m)).sum : Int)) : Rat) ≤ (L.map size).sum * C := by
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, Int.sub_self, Rat.zero_mul]
      exact Rat.le_refl
    | cons l L ih =>
      intro each
      have head := each l List.mem_cons_self
      have rest := ih fun x h => each x (List.mem_cons_of_mem _ h)
      simp only [List.map_cons, List.sum_cons, Rat.intCast_sub, Rat.intCast_add] at head rest ⊢
      grind
  intro ps
  induction ps with
  | nil =>
    intro _
    simp only [List.map_nil, List.sum_nil, Int.sub_self, Rat.zero_mul]
    exact Rat.le_refl
  | cons p ps ih =>
    intro each
    have head := one _ (each p List.mem_cons_self)
    have rest := ih fun x h => each x (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons, Rat.intCast_sub, Rat.intCast_add] at head rest ⊢
    grind

/-- Where the index of a side stands in a position's favour or against it: the facts about a position that a price
update needs. -/
theorem position_facts (dep : Deployment) (dex k p : Pubkey) (a : Chain)
    (reached : Reached Percolator.Core.program dep a) (is : PortfolioOf a dep.progId dex p) (l : Rec.Leg)
    (mem : l ∈ held a p k) : (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧ 0 < l.factor.toNat ∧
      (factorOf (marketAt a k) l.side).toNat ≤ l.factor.toNat ∧ l.factor.toNat ≤ Audit.FACTOR_ONE ∧
      ((marketAt a k).holdersLong ≠ 0 ∨ (marketAt a k).holdersShort ≠ 0) := by
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 dex
  obtain ⟨inSided, atK⟩ := List.mem_filter.mp mem
  have atK : l.market = k := of_decide_eq_true atK
  obtain ⟨inside, notFlat⟩ := List.mem_filter.mp inSided
  have notFlat : l.side ≠ SIDE_FLAT := of_decide_eq_true notFlat
  have leg := (sane.2.1 p is).2.2.2 l inside
  have isSide : l.side = SIDE_LONG ∨ l.side = SIDE_SHORT := leg.2.2.2.1.resolve_left notFlat
  have written := leg.2.2.2.2.2.1 notFlat
  rw [atK, sideFactor_eq] at written
  obtain ⟨market, -⟩ := leg
  rw [atK] at market
  have holders := sane.1 [p] (by simp) (by simpa using is) k market
  have one : ∀ side, l.side = side → 1 ≤ heldIn a [p] k (holds side) := fun side eq => by
    have here : l ∈ (positions a p).filter (·.market = k) := List.mem_filter.mpr ⟨inside, decide_eq_true atK⟩
    have le := Proofs.SaneStep.le_sum (holds side) here
    unfold heldIn
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rwa [show holds side l = 1 from ite_eq_left eq] at le
  refine ⟨isSide, UInt64.lt_iff_toNat_lt.mp written.1, UInt64.le_iff_toNat_le.mp written.2,
    FactorTop.reached_top dep a reached dex p is l inside notFlat, ?_⟩
  rcases isSide with long | short_
  · refine .inl fun zero => ?_
    have h := Nat.le_trans (one _ long) holders.1
    rw [zero, UInt64.toNat_zero] at h
    omega
  · refine .inr fun zero => ?_
    have h := Nat.le_trans (one _ short_) holders.2.1
    rw [zero, UInt64.toNat_zero] at h
    omega

/-- One price update: all portfolios together owe at most a full step and the extra more, for each contract of the
larger side. -/
theorem sides_sum (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (ps : List Pubkey) (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf a dep.progId dex p) :
    (ps.map fun p => ((held a p k).map (owes (marketAt b k))).sum).sum ≤ (ps.map (short a k)).sum +
      (max (marketAt a k).oiLong.toNat (marketAt a k).oiShort.toNat *
        (Audit.PARTS * (fullStep (marketAt a k) + bonus (marketAt a k))) : Nat) := by
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  by_cases nobody : (marketAt a k).holdersLong = 0 ∧ (marketAt a k).holdersShort = 0
  · have none_ : ∀ p ∈ ps, held a p k = [] := fun p here => by
      refine List.eq_nil_iff_forall_not_mem.mpr fun l mem => ?_
      have := (position_facts dep dex k p a s.reached (all p here) l mem).2.2.2.2
      exact this.elim (fun h => h nobody.1) (fun h => h nobody.2)
    have eq : (ps.map fun p => ((held a p k).map (owes (marketAt b k))).sum) = ps.map (short a k) :=
      List.map_congr_left fun p here => by
        unfold short
        rw [none_ p here]
        rfl
    rw [eq]
    omega
  have some_ : (marketAt a k).holdersLong ≠ 0 ∨ (marketAt a k).holdersShort ≠ 0 := by
    by_cases long : (marketAt a k).holdersLong = 0
    · exact .inr fun short_ => nobody ⟨long, short_⟩
    · exact .inl long
  obtain ⟨down, -, sides⟩ := price_sides dep dex k a b e s price some_
  rcases g2_price_call dep dex k a b e s price with same | ⟨d, ok, at_, -, key, -⟩
  · have eq : (ps.map fun p => ((held a p k).map (owes (marketAt b k))).sum) = ps.map (short a k) := by
      rw [same]
      rfl
    rw [eq]
    omega
  have active : (marketAt a k).status = STATUS_ACTIVE := by
    have before : d.mkt.before = marketAt a k := by
      rw [← at_, ← key]
      rfl
    have lim := (sane.2.2.1 k s.before).1
    rw [← before] at lim ⊢
    have allowed := (Audit.Cranks.price_works d lim).mp ok
    exact allowed.2.2.2.2.2.2.1
  have limits := (sane.2.2.1 k s.before).1
  have kept := limits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 active
  have each : ∀ p ∈ ps, ∀ l ∈ held a p k, ((owes (marketAt b k) l - owes (marketAt a k) l : Int) : Rat) ≤
      exactOn down (marketAt a k) l * (Audit.PARTS * (fullStep (marketAt a k) + bonus (marketAt a k)) : Nat) := by
    intro p here l mem
    obtain ⟨isSide, pos, le, top, -⟩ := position_facts dep dex k p a s.reached (all p here) l mem
    have floor : (factorOf (marketAt a k) l.side).toNat = 0 ∨
        Audit.FACTOR_ONE ≤ 1000 * (factorOf (marketAt a k) l.side).toNat := by
      unfold factorOf
      split
      · exact kept.1
      · exact kept.2
    have uncut : bonus (marketAt a k) = 0 ∧ (factorOf (marketAt a k) l.side).toNat = Audit.FACTOR_ONE ∨
        bonus (marketAt a k) = 2000 := by
      unfold bonus
      by_cases u : Uncut (marketAt a k)
      · refine .inl ⟨ite_eq_left u, ?_⟩
        unfold factorOf
        split
        · exact u.1
        · exact u.2
      · exact .inr (ite_eq_right u)
    exact position_step _ _ l down pos le top floor (sides _ isSide).1 (sides _ isSide).2 uncut
  have which : down = SIDE_LONG ∨ down = SIDE_SHORT ∨
      (down ≠ SIDE_LONG ∧ down ≠ SIDE_SHORT) := by
    by_cases long : down = SIDE_LONG
    · exact .inl long
    by_cases short_ : down = SIDE_SHORT
    · exact .inr (.inl short_)
    exact .inr (.inr ⟨long, short_⟩)
  have sizes : (ps.map fun p => ((held a p k).map (exactOn down (marketAt a k))).sum).sum ≤
      (max (marketAt a k).oiLong.toNat (marketAt a k).oiShort.toNat : Nat) := by
    rcases which with h | h | h
    · exact held_sizes sane s.before ps once all down (.inl h)
    · exact held_sizes sane s.before ps once all down (.inr h)
    · rw [Proofs.Lent.sum_zero _ _ fun p here => ?_]
      · exact Rat.natCast_nonneg
      refine Proofs.Lent.sum_zero _ _ fun l mem => ?_
      have isSide := (position_facts dep dex k p a s.reached (all p here) l mem).1
      unfold exactOn
      refine ite_eq_right fun eq => ?_
      rcases isSide with x | x
      · exact h.1 (eq.symm.trans x)
      · exact h.2 (eq.symm.trans x)
  have total := g2_all a k (marketAt a k) (marketAt b k) (exactOn down (marketAt a k))
    (Audit.PARTS * (fullStep (marketAt a k) + bonus (marketAt a k))) ps each
  have both := Rat.le_trans total (Rat.mul_le_mul_of_nonneg_right sizes Rat.natCast_nonneg)
  rw [← Rat.natCast_mul, ← Rat.intCast_natCast, Rat.intCast_le_intCast] at both
  change _ - (ps.map (short a k)).sum ≤ _ at both
  omega

/-- The full step of a whole side and the extra are within the allowance for one update. -/
theorem step_fits (oi price move value : Nat) (side : oi * price / 1000000 + 1 ≤ value) :
    oi * (1000000 * (price * move / 10000 * 10000)) ≤ (value * move / 10000 + 1) * 10000000000000000 := by
  have half : oi * price < value * 1000000 := by omega
  have left : oi * (price * move / 10000 * 10000) ≤ value * move * 1000000 := by
    refine Nat.le_trans (Nat.mul_le_mul_left oi (Nat.div_mul_le_self _ _)) ?_
    rw [← Nat.mul_assoc, Nat.mul_right_comm value]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt half)
  have more := Nat.mul_le_mul_left 1000000 left
  rw [Nat.mul_left_comm]
  omega

/-- The extra of an update is within `cutRounding`. -/
theorem bonus_fits (m : Rec.Market) : max m.oiLong.toNat m.oiShort.toNat * (1000000 * bonus m) ≤
    cutRounding m * 10000000000000000 := by
  unfold bonus cutRounding
  split
  · simp
  unfold Audit.divUp
  split <;> omega

end Percolator.Core.Proofs.LateKeeper
