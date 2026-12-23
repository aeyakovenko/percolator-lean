import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.Withdraw

/-! # When one portfolio changes: what the sums over all portfolios do -/
namespace Percolator.Core.Proofs.SaneStep
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Audit.Positions

/-- What one portfolio holds in a market. -/
def own (c : Chain) (p k : Pubkey) (f : Leg → Nat) : Nat := (((positions c p).filter (·.market = k)).map f).sum

theorem heldIn_eq (c : Chain) (ps : List Pubkey) (k : Pubkey) (f : Leg → Nat) :
    heldIn c ps k f = (ps.map (own c · k f)).sum := rfl

theorem sum_erase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) (p : α) (ps : List α) :
    (ps.map f).sum ≤ f p + ((ps.erase p).map f).sum := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons q ps ih =>
    by_cases e : q = p
    · subst e
      simp
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A bound on what portfolios hold together stays true if only portfolio `p` changed, and what it holds grew by no
    more than the bound did. -/
theorem held_le {c c' : Chain} {P : Pubkey → Prop} {p k : Pubkey} {f : Leg → Nat} {T T' : Nat} (isP : P p)
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ q ∈ ps, P q) → heldIn c ps k f ≤ T)
    (rest : ∀ q, q ≠ p → P q → positions c' q = positions c q) (change : own c' p k f + T ≤ own c p k f + T')
    (ps : List Pubkey) (once : ps.Nodup) (all : ∀ q ∈ ps, P q) : heldIn c' ps k f ≤ T' := by
  have old := before (p :: ps.erase p) (List.nodup_cons.mpr ⟨once.not_mem_erase, once.erase p⟩) fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact isP
    · exact all q (List.mem_of_mem_erase hq)
  have same : (ps.erase p).map (own c' · k f) = (ps.erase p).map (own c · k f) :=
    List.map_congr_left fun q hq => by
      have ne : q ≠ p := fun e => once.not_mem_erase (e ▸ hq)
      simp only [own, rest q ne (all q (List.mem_of_mem_erase hq))]
  have split_ := sum_erase (own c' · k f) p ps
  rw [heldIn_eq, List.map_cons, List.sum_cons] at old
  rw [heldIn_eq]
  rw [same] at split_
  omega

theorem sum_filter {α β : Type} (g : α → β) (p : β → Bool) (f : β → Nat) (xs : List α) :
    (((xs.map g).filter p).map f).sum = (xs.map fun x => if p (g x) then f (g x) else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons, ih]
    · simp only [ih, Nat.zero_add]

/-- What place `j` adds to a sum over the positions in a market. -/
def part (d : ByteArray) (k : Pubkey) (f : Leg → Nat) (j : Nat) : Nat :=
  if (legAt d j).active ≠ 0 ∧ (legAt d j).market = k then f (legAt d j) else 0

theorem own_eq (c : Chain) (p k : Pubkey) (f : Leg → Nat) :
    own c p k f = ((List.range 8).map (part (c.acctOrEmpty p).data k f)).sum := by
  unfold own positions
  rw [List.filter_filter, sum_filter]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  unfold part
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- What place `j` adds to a sum in the portfolio's header. -/
def active (d : ByteArray) (f : Leg → UInt64) (j : Nat) : Nat :=
  if (legAt d j).active = 0 then 0 else (f (legAt d j)).toNat

theorem header_sum (f : Leg → UInt64) (d : ByteArray) :
    sumActiveLegField f d = ((List.range 8).map (active d f)).sum := by
  have h (xs : List Nat) (a : Nat) : xs.foldl (fun acc j =>
      let l := legAt d j
      if l.active = 0 then acc else acc + (f l).toNat) a = a + (xs.map (active d f)).sum := by
    induction xs generalizing a with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      unfold active
      split
      · omega
      · omega
  have eight : MAX_LEGS.toNat = 8 := by decide
  unfold sumActiveLegField
  rw [eight]
  exact (h _ 0).trans (Nat.zero_add _)

/-- If only place `i` changed, the sum changed by what this place adds. -/
theorem sum_change {a b : Nat → Nat} {i n : Nat} (hi : i < n) (rest : ∀ j, j ≠ i → b j = a j) :
    ((List.range n).map b).sum + a i = ((List.range n).map a).sum + b i := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    by_cases e : i = n
    · subst e
      have : (List.range i).map b = (List.range i).map a :=
        List.map_congr_left fun j hj => rest j (Nat.ne_of_lt (List.mem_range.mp hj))
      rw [this]
      omega
    · have := ih (by omega)
      have := rest n (Ne.symm e)
      omega

theorem le_sum {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- **A market where somebody has a position has a price.** -/
theorem priced {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : IsPortfolio c pid dex p) {l : Leg}
    (mine : l ∈ positions c p) : (marketRec c l.market).markPrice ≠ 0 := fun none_ => by
  obtain ⟨isM, -, some, sides, flat, -⟩ := (sane.2.1 p isP).2.2.2 l mine
  obtain ⟨long, short, gains, -⟩ := sane.1 [p] (by simp) (by simpa using isP) l.market isM
  obtain ⟨-, -, rawL, rawS, -, owed⟩ := (sane.2.2.1 l.market isM).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 none_
  have least (f : Leg → Nat) : f l ≤ heldIn c [p] l.market f := by
    rw [heldIn_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact le_sum f (List.mem_filter.mpr ⟨mine, by simp⟩)
  rw [rawL] at long
  rw [rawS] at short
  rw [owed] at gains
  have a := least (units SIDE_LONG)
  have b := least (units SIDE_SHORT)
  have g := least (·.posPnl.toNat)
  have zero : (0 : UInt64).toNat = 0 := rfl
  have empty : l.rawBasis = 0 := by
    apply UInt64.toNat_inj.mp
    rcases sides with s | s | s
    · rw [flat.mp s]
    · rw [units, ite_eq_left s] at a
      omega
    · rw [units, ite_eq_left s] at b
      omega
  rcases some with open_ | gain
  · exact open_ (flat.mpr empty)
  · have := UInt64.lt_iff_toNat_lt.mp gain
    omega

/-- An account that is as before is the same market, portfolio, and holds the same. -/
theorem same_account {c c' : Chain} {pid dex q : Pubkey} (h : c'.accts q = c.accts q) :
    c'.acctOrEmpty q = c.acctOrEmpty q ∧ positions c' q = positions c q ∧ marketRec c' q = marketRec c q ∧
    (IsMarket c' pid dex q ↔ IsMarket c pid dex q) ∧ (IsPortfolio c' pid dex q ↔ IsPortfolio c pid dex q) := by
  have e : c'.acctOrEmpty q = c.acctOrEmpty q := by simp only [Chain.acctOrEmpty, h]
  simp only [positions, marketRec, IsMarket, IsPortfolio, portfolioRec, e, and_self]

/-- A side that loses a position's units and the contracts they stand for, rounded down, keeps at least as many units
    as contracts. -/
theorem side_after {units contracts mine : Nat} (h : contracts ≤ units) (hm : mine ≤ units) :
    contracts - mine * contracts / units ≤ units - mine := by
  rcases Nat.eq_zero_or_pos units with z | pos
  · rw [show contracts = 0 by omega, Nat.zero_sub]
    exact Nat.zero_le _
  have : mine * contracts / units * units + units > mine * contracts := by
    rw [Nat.mul_comm (_ / _)]
    exact Nat.lt_mul_div_succ _ pos
  apply Nat.le_of_not_lt
  intro bad
  have : (contracts - mine * contracts / units) ≥ units - mine + 1 := bad
  generalize hq : mine * contracts / units = q at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hm
  -- mine - q ≥ a + 1, so mine * contracts ≥ (q + 1) * units
  have e : mine ≥ q + a + 1 := by omega
  have x : (q + 1) * (contracts + a) ≤ mine * contracts := by
    have m1 : (q + a + 1) * contracts ≤ mine * contracts := Nat.mul_le_mul_right _ e
    have m2 : (q + 1) * a ≤ a * contracts := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have : (q + a + 1) * contracts = (q + 1) * contracts + a * contracts := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [Nat.mul_add]
    omega
  rw [Nat.add_mul] at x
  omega

end Percolator.Core.Proofs.SaneStep
