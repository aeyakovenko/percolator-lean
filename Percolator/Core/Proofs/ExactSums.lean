import Percolator.Core.Proofs.SaneStep

/-!
# Sums of exact sizes

`Sane` says that on each side of a market the exact sizes of the positions, over all portfolios, are at most what the
market counts (`Audit.Positions.withoutHolder`). Here: what a call that changes one portfolio does to such a sum.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.ExactSums
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.SaneStep

/-- The sum over the positions of `p` in market `k`. -/
def own (c : Chain) (p k : Pubkey) (f : Rec.Leg → Rat) : Rat := (((positions c p).filter (·.market = k)).map f).sum

/-- The sum over the positions that these portfolios hold in market `k`. -/
def held (c : Chain) (ps : List Pubkey) (k : Pubkey) (f : Rec.Leg → Rat) : Rat := (ps.map fun p => own c p k f).sum

theorem withoutHolder_eq (c : Chain) (ps : List Pubkey) (k : Pubkey) (side : UInt8) :
    withoutHolder c ps k side =
      ((if side = SIDE_LONG then (marketAt c k).oiLong else (marketAt c k).oiShort).toNat : Rat) -
        held c ps k (exactOn side (marketAt c k)) := rfl

theorem exact_other {side : UInt8} {m : Rec.Market} {l : Rec.Leg} (h : l.side ≠ side) : exactOn side m l = 0 :=
  ite_eq_right h

theorem exact_nonneg (side : UInt8) (m : Rec.Market) (l : Rec.Leg) : 0 ≤ exactOn side m l := by
  unfold exactOn
  split
  · rw [← Rat.natCast_mul, Rat.div_def]
    refine Rat.mul_nonneg Rat.natCast_nonneg ?_
    rcases Nat.eq_zero_or_pos (l.factor.toNat * Audit.PARTS) with zero | pos
    · rw [zero]
      decide +kernel
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
  · exact Rat.le_refl

/-- The whole contracts of a position are at most its exact size. -/
theorem contracts_le_exact {m : Rec.Market} {l : Rec.Leg} (written : 0 < l.factor.toNat) :
    (Positions.contracts l m : Rat) ≤ exactOn l.side m l := by
  have parts : 0 < l.factor.toNat * Audit.PARTS := Nat.mul_pos written (by decide)
  unfold exactOn Positions.contracts
  rw [ite_eq_left rfl, ← Rat.natCast_mul]
  have whole : ((l.qty.toNat * (sideFactor l m).toNat / (l.factor.toNat * Audit.PARTS) : Nat) : Rat) *
      (l.factor.toNat * Audit.PARTS : Nat) ≤ (l.qty.toNat * (sideFactor l m).toNat : Nat) := by
    rw [← Rat.natCast_mul, Rat.natCast_le_natCast]
    exact Nat.div_mul_le_self _ _
  exact Rat.not_lt.mp fun above => Rat.not_lt.mpr whole ((Rat.div_lt_iff (Rat.natCast_pos.mpr parts)).mp above)

theorem sum_nonneg {α : Type} (f : α → Rat) (h : ∀ x, 0 ≤ f x) (xs : List α) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    have := h x
    grind

theorem rat_le_sum {α : Type} (f : α → Rat) (h : ∀ x, 0 ≤ f x) {x : α} {xs : List α} (mem : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    have := sum_nonneg f h ys
    have := h y
    rcases List.mem_cons.mp mem with rfl | mem
    · grind
    · have := ih mem
      grind

theorem own_nonneg (c : Chain) (p k : Pubkey) (side : UInt8) (m : Rec.Market) : 0 ≤ own c p k (exactOn side m) :=
  sum_nonneg _ (exact_nonneg side m) _

theorem sum_erase {α : Type} [BEq α] [LawfulBEq α] (f : α → Rat) (p : α) (ps : List α) (h : p ∈ ps) :
    (ps.map f).sum = f p + ((ps.erase p).map f).sum := by
  induction ps with
  | nil => cases h
  | cons x xs ih =>
    rw [List.erase_cons]
    by_cases e : x = p
    · subst e
      simp
    · have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      rw [ite_eq_right (by simp [e]), List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, this]
      grind

/-- A side on which nobody holds a position has no exact sizes. -/
theorem held_none {c : Chain} {ps : List Pubkey} {k : Pubkey} {side : UInt8} {m : Rec.Market}
    (none_ : heldIn c ps k (holds side) = 0) : held c ps k (exactOn side m) = 0 := by
  have zero (xs : List Rat) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.sum_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      exact Rat.add_zero 0
  unfold held own
  refine zero _ fun a ha => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  refine zero _ fun b hb => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
  refine exact_other fun same => ?_
  have mine : holds side l ≤ ((((positions c p).filter (·.market = k)).map (holds side)).sum : Nat) :=
    le_sum (holds side) hl
  have all : (((positions c p).filter (·.market = k)).map (holds side)).sum ≤ heldIn c ps k (holds side) := by
    rw [heldIn_eq]
    exact le_sum (fun p => SaneStep.own c p k (holds side)) hp
  have one := Nat.le_trans mine all
  rw [show holds side l = 1 from ite_eq_left same, none_] at one
  exact Nat.not_succ_le_zero 0 one

/-- What place `j` adds to a sum over the positions in a market. -/
def part (d : ByteArray) (k : Pubkey) (f : Rec.Leg → Rat) (j : Nat) : Rat :=
  if (positionIn d j).active ≠ 0 ∧ (positionIn d j).market = k then f (positionIn d j) else 0

theorem sum_filter {α β : Type} (g : α → β) (p : β → Bool) (f : β → Rat) (xs : List α) :
    (((xs.map g).filter p).map f).sum = (xs.map fun x => if p (g x) then f (g x) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    · rw [ih, List.sum_cons]
      exact (Rat.zero_add _).symm

theorem own_eq (c : Chain) (p k : Pubkey) (f : Rec.Leg → Rat) :
    own c p k f = ((List.range 8).map (part (c.acctOrEmpty p).data k f)).sum := by
  unfold own positions
  rw [List.filter_filter, sum_filter]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  unfold part
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- `SaneStep.sum_change` for exact sizes. -/
theorem sum_change {a b : Nat → Rat} {i n : Nat} (hi : i < n) (rest : ∀ j < n, j ≠ i → b j = a j) :
    ((List.range n).map b).sum + a i = ((List.range n).map a).sum + b i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    by_cases e : i = n
    · subst e
      have : (List.range i).map b = (List.range i).map a := List.map_congr_left fun j hj =>
        rest j (Nat.lt_succ_of_lt (List.mem_range.mp hj)) (Nat.ne_of_lt (List.mem_range.mp hj))
      rw [this]
      grind
    · have := ih (by omega) fun j hj => rest j (Nat.lt_succ_of_lt hj)
      have := rest n (Nat.lt_succ_self n) (Ne.symm e)
      grind

/-- One portfolio's positions in a market lose at least `d`; nothing else changes. Then so does every sum. -/
theorem held_le {c c' : Chain} {P : Pubkey → Prop} {p k : Pubkey} {f : Rec.Leg → Rat} {T d : Rat} (isP : P p)
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ q ∈ ps, P q) → held c ps k f ≤ T)
    (rest : ∀ q, q ≠ p → P q → positions c' q = positions c q)
    (kept : 0 ≤ own c' p k f) (less : own c' p k f + d ≤ own c p k f)
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ q ∈ ps, P q) : held c' ps k f ≤ T - d := by
  have same (qs : List Pubkey) (no : p ∉ qs) (sub : ∀ q ∈ qs, P q) : held c' qs k f = held c qs k f := by
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have ne : q ≠ p := fun e => no (e ▸ hq)
    simp only [own, rest q ne (sub q hq)]
  by_cases mine : p ∈ ps
  · have old := before ps once all
    have others : held c' (ps.erase p) k f = held c (ps.erase p) k f :=
      same _ once.not_mem_erase fun q hq => all q (List.mem_of_mem_erase hq)
    unfold held at old others ⊢
    rw [sum_erase _ p ps mine] at old ⊢
    grind
  · have old := before (p :: ps) (List.nodup_cons.mpr ⟨mine, once⟩) fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact isP
      · exact all q hq
    rw [same ps mine all]
    unfold held at old ⊢
    rw [List.map_cons, List.sum_cons] at old
    grind

end Percolator.Core.Proofs.ExactSums
