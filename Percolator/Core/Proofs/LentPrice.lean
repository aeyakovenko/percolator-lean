import Percolator.Core.Proofs.LentRows
import Percolator.Core.Proofs.LentArith
import Percolator.Core.Proofs.Price

/-!
# A price step keeps the balance of `LentInsuranceComesBack`

The long side holds exactly `rawBasisLong` units and the short side `rawBasisShort`, both sides have the same number
of open contracts, so the step raises what the positions have not booked by at most 0.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Cranks

/-- A new index on each side adds, to what some positions have not booked, their units times the change. -/
private theorem open_shift (m m' : Rec.Market) : ∀ L : List Rec.Leg,
    (∀ l ∈ L, l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) →
    (((L.filter (·.side ≠ SIDE_FLAT)).map (open_ m')).sum) =
      ((L.filter (·.side ≠ SIDE_FLAT)).map (open_ m)).sum +
      ((L.map (units SIDE_LONG)).sum : Nat) * ((m'.kLong.toNat : Int) - m.kLong.toNat) +
      ((L.map (units SIDE_SHORT)).sum : Nat) * ((m'.kShort.toNat : Int) - m.kShort.toNat)
  | [], _ => by simp
  | l :: L, sides => by
    have rest := open_shift m m' L fun x h => sides x (List.mem_cons_of_mem _ h)
    have long : SIDE_LONG ≠ SIDE_FLAT := by decide
    have short : SIDE_SHORT ≠ SIDE_FLAT := by decide
    have two : SIDE_SHORT ≠ SIDE_LONG := by decide
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases sides l List.mem_cons_self with side | side | side
    · rw [List.filter_cons_of_neg (by simp [side])]
      have none : units SIDE_LONG l = 0 ∧ units SIDE_SHORT l = 0 := by
        simp [units, side, long.symm, short.symm]
      rw [none.1, none.2, Nat.zero_add, Nat.zero_add]
      exact rest
    all_goals
      rw [List.filter_cons_of_pos (by simp [side, long, short]), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, rest]
    · have one : units SIDE_LONG l = l.rawBasis.toNat ∧ units SIDE_SHORT l = 0 := by
        simp [units, side, two.symm]
      rw [one.1, one.2, Nat.zero_add]
      unfold open_ index
      rw [ite_eq_left side, ite_eq_left side]
      push_cast
      simp only [Int.mul_sub, Int.add_mul]
      omega
    · have one : units SIDE_LONG l = 0 ∧ units SIDE_SHORT l = l.rawBasis.toNat := by
        simp [units, side, two]
      have not : l.side ≠ SIDE_LONG := side ▸ two
      rw [one.1, one.2, Nat.zero_add]
      unfold open_ index
      rw [ite_eq_right not, ite_eq_right not]
      push_cast
      simp only [Int.mul_sub, Int.add_mul]
      omega

/-- The same over all portfolios of a list. -/
private theorem dues_shift {c c' : Chain} {k : Pubkey} : ∀ qs : List Pubkey,
    (∀ p ∈ qs, positions c' p = positions c p) →
    (∀ p ∈ qs, ∀ l ∈ positions c p, l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) →
    dues c' qs k = dues c qs k +
      (heldIn c qs k (units SIDE_LONG) : Int) * (((marketAt c' k).kLong.toNat : Int) - (marketAt c k).kLong.toNat) +
      (heldIn c qs k (units SIDE_SHORT) : Int) * (((marketAt c' k).kShort.toNat : Int) - (marketAt c k).kShort.toNat)
  | [], _, _ => by simp [dues, heldIn]
  | p :: qs, same, sides => by
    have rest := dues_shift (c := c) (c' := c') (k := k) qs (fun x h => same x (List.mem_cons_of_mem _ h))
      fun x h => sides x (List.mem_cons_of_mem _ h)
    have one : due c' p k = due c p k +
        (((((positions c p).filter (·.market = k)).map (units SIDE_LONG)).sum : Nat) : Int) *
          (((marketAt c' k).kLong.toNat : Int) - (marketAt c k).kLong.toNat) +
        (((((positions c p).filter (·.market = k)).map (units SIDE_SHORT)).sum : Nat) : Int) *
          (((marketAt c' k).kShort.toNat : Int) - (marketAt c k).kShort.toNat) := by
      have swap : ∀ L : List Rec.Leg, (L.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k) =
          (L.filter (·.market = k)).filter (·.side ≠ SIDE_FLAT) := fun L => by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun _ _ => Bool.and_comm _ _
      unfold due held sided
      rw [same p List.mem_cons_self, swap]
      exact open_shift _ _ _ fun l h => sides p List.mem_cons_self l (List.mem_filter.mp h).1
    have cons : dues c' (p :: qs) k = due c' p k + dues c' qs k := by simp [dues]
    have cons0 : dues c (p :: qs) k = due c p k + dues c qs k := by simp [dues]
    have held0 : ∀ f, heldIn c (p :: qs) k f =
        (((positions c p).filter (·.market = k)).map f).sum + heldIn c qs k f := fun f => by simp [heldIn]
    rw [cons, cons0, held0, held0, one, rest]
    push_cast
    simp only [Int.add_mul]
    omega

/-- The units of both sides times the change of their index sum to at most 0. -/
private theorem step_down (d : Price) (oi rawLong rawShort : UInt64) (long : oi ≤ rawLong) (short : oi ≤ rawShort) :
    (rawLong.toNat : Int) * (if 0 ≤ d.gain then (d.up oi rawLong : Int) else -(d.down oi rawLong : Int)) +
      (rawShort.toNat : Int) * (if 0 ≤ d.gain then -(d.down oi rawShort : Int) else (d.up oi rawShort : Int)) ≤ 0 := by
  have up : ∀ raw : UInt64, d.up oi raw =
      if raw.toNat = 0 ∨ raw.toNat ≤ oi.toNat then d.step else oi.toNat * d.step / raw.toNat := fun raw => by
    unfold Price.up
    simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.toNat_zero]
  have down : ∀ raw : UInt64, d.down oi raw =
      if raw.toNat = 0 then d.step else Proofs.Settle.ceilDiv (oi.toNat * d.step) raw.toNat := fun raw => by
    unfold Price.down
    simp only [Proofs.Settle.ceilDiv_eq]
    simp only [← UInt64.toNat_inj, UInt64.toNat_zero]
  have l := UInt64.le_iff_toNat_le.mp long
  have s := UInt64.le_iff_toNat_le.mp short
  rw [up, up, down, down]
  split
  · have := Int.ofNat_le.mpr (price_step oi.toNat d.step rawLong.toNat rawShort.toNat l s)
    rw [Int.natCast_mul, Int.natCast_mul] at this
    rw [Int.mul_neg]
    omega
  · have := Int.ofNat_le.mpr (price_step oi.toNat d.step rawShort.toNat rawLong.toNat s l)
    rw [Int.natCast_mul, Int.natCast_mul] at this
    rw [Int.mul_neg]
    omega

theorem price_owes (d : Price) (ok : d.ok) (dex k : Pubkey) (sane : Sane d.c d.pid dex)
    (exact_ : ExactCounts d.c d.pid dex) (owes : Owes d.c d.pid dex k) : Owes d.after d.pid dex k := by
  have allowed := (price_works d).mp ok
  have old : Cranks.MarketAt d.mkt.old d.pid := allowed.2.2.2.2.2.1
  have live : d.mkt.before.status = STATUS_ACTIVE := allowed.2.2.2.2.2.2.1
  have fits := allowed
  unfold Price.Allowed at fits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, nonneg, nonnegS, fitsL, fitsS⟩ := fits
  obtain ⟨now, -, is, only⟩ := price_effect d ok
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  by_cases here : k = d.mkt.key
  rotate_left
  · refine of_accounts owes [d.mkt.key] rest (.out (rest k (by simp [here]))) fun _ a m => ?_
    obtain rfl := List.mem_singleton.mp m
    exact .market old.2.2.1 is.2.2.1
  subst here
  intro after _
  have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
  have before : marketAt d.c d.mkt.key = d.mkt.before := rfl
  have was : MarketOf d.c d.pid dex d.mkt.key := by
    refine ⟨old.2.1, old.2.2.1, old.2.2.2, ?_⟩
    have dex' := after.2.2.2
    rw [eq, now] at dex'
    exact dex'
  obtain ⟨ps, nodup, all, complete, le⟩ := owes was (before ▸ live)
  obtain ⟨⟨qs, once, are, has, counted⟩, -⟩ := exact_
  have pos : ∀ p, PortfolioOf d.c d.pid dex p → positions d.after p = positions d.c p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (old.2.2.1.symm.trans size)
    unfold positions
    rw [rest p (by simp [ne])]
  have records : ∀ p, PortfolioOf d.after d.pid dex p → PortfolioOf d.c d.pid dex p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.after.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (is.2.2.1.symm.trans size)
    unfold PortfolioOf portfolioAt at is_ ⊢
    rwa [rest p (by simp [ne])] at is_
  have records' : ∀ p, PortfolioOf d.c d.pid dex p → PortfolioOf d.after d.pid dex p := fun p is_ => by
    have ne : p ≠ d.mkt.key := fun e => by
      have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
      have size : (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
        rw [← e]
        exact is_.2.1
      exact apart (old.2.2.1.symm.trans size)
    unfold PortfolioOf portfolioAt at is_ ⊢
    rwa [rest p (by simp [ne])]
  have full : ∀ (c : Chain) p, due c p d.mkt.key ≠ 0 → positions c p ≠ [] := fun c p some none => by
    refine some ?_
    unfold due held sided
    rw [none]
    rfl
  have listed : ∀ p, PortfolioOf d.c d.pid dex p → due d.c p d.mkt.key ≠ 0 → p ∈ qs :=
    fun p is_ some => has p is_ (full _ _ some)
  have shift := dues_shift (c := d.c) (c' := d.after) (k := d.mkt.key) qs (fun p m => pos p (are p m))
    fun p m l h => (((sane.2.1 p (are p m)).2.2.2 l h).2.2.2.1)
  have same : dues d.c ps d.mkt.key = dues d.c qs d.mkt.key :=
    sums_agree nodup once (fun p m some => listed p (all p m) some) fun p m some => complete p (are p m) some
  obtain ⟨long, short, -⟩ := counted d.mkt.key was
  have limits := sane.2.2.1 d.mkt.key was
  rw [before] at limits long short shift
  have sides : d.mkt.before.oiLong = d.mkt.before.oiShort := limits.1 live
  have within := limits.2.2.2.1
  have withinS := limits.2.2.2.2.1
  rw [← sides] at withinS
  have kLong : ((marketAt d.after d.mkt.key).kLong.toNat : Int) = d.kLong := by
    rw [eq, now]
    change ((UInt64.ofNat d.kLong.toNat).toNat : Int) = d.kLong
    rw [UInt64.toNat_ofNat_of_lt' fitsL, Int.toNat_of_nonneg nonneg]
  have kShort : ((marketAt d.after d.mkt.key).kShort.toNat : Int) = d.kShort := by
    rw [eq, now]
    change ((UInt64.ofNat d.kShort.toNat).toNat : Int) = d.kShort
    rw [UInt64.toNat_ofNat_of_lt' fitsS, Int.toNat_of_nonneg nonnegS]
  have dL : d.kLong - (d.mkt.before.kLong.toNat : Int) = if 0 ≤ d.gain then
      (d.up d.mkt.before.oiLong d.mkt.before.rawBasisLong : Int)
      else -(d.down d.mkt.before.oiLong d.mkt.before.rawBasisLong : Int) := by
    unfold Price.kLong
    dsimp only
    split <;> omega
  have dS : d.kShort - (d.mkt.before.kShort.toNat : Int) = if 0 ≤ d.gain then
      -(d.down d.mkt.before.oiLong d.mkt.before.rawBasisShort : Int)
      else (d.up d.mkt.before.oiLong d.mkt.before.rawBasisShort : Int) := by
    unfold Price.kShort
    dsimp only
    rw [← sides]
    split <;> omega
  have step := step_down d _ _ _ within withinS
  rw [← dL, ← dS] at step
  rw [kLong, kShort, long, short] at shift
  have money : room (marketAt d.after d.mkt.key) = room (marketAt d.c d.mkt.key) := by
    unfold room
    rw [eq, before, now]
  refine ⟨qs, once, fun p m => records' p (are p m), fun p is_ some => ?_, ?_⟩
  · have was_ := records p is_
    exact has p was_ (pos p was_ ▸ full _ _ some)
  · rw [money]
    omega

end Percolator.Core.Proofs.Lent
