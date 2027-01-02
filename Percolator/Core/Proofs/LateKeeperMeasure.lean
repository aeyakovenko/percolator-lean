import Percolator.Core.Proofs.LateKeeperStays

/-! # The measure of the promises about a late keeper

What the positions of a market owe beyond their own unpaid gain and locked money (`short`), and what a price update may
add to it. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)

/-! ## The measure -/

/-- Amounts are counted in `scale` parts of the smallest unit, so that the results are whole numbers. -/
def scale : Int := (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS : Nat)

theorem scale_is : scale = 10000000000000000 := by decide

/-- What the price did to a position since it was settled: its written size times the change of the index for one written
contract, rounded against the trader (`moved`, without its limits). -/
def ahead (m : Rec.Market) (l : Rec.Leg) : Int :=
  (l.qty.toNat : Int) *
    ((((index m l.side).toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int))

/-- What one position owes beyond its own unpaid gain and locked money, scaled. As in `resultOf`, a loss counts up to
what one booking takes. -/
def owes (m : Rec.Market) (l : Rec.Leg) : Int :=
  max 0 (min (-(ahead m l)) ((Positions.most : Int) * scale) - (l.posPnl.toNat + l.lockedMm.toNat : Nat) * scale)

def short (c : Chain) (k p : Pubkey) : Int := ((held c p k).map (owes (marketAt c k))).sum

/-- **The invariant**: what all portfolios of the DEX are short, and what the bankruptcy buffer has paid since it held
`start`, is at most `allowed`. -/
def Within (c : Chain) (pid dex k : Pubkey) (start allowed : Nat) : Prop :=
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
    (ps.map (short c k)).sum + ((start : Int) - (marketAt c k).bankruptcyBuffer.toNat) * scale ≤ (allowed : Int) * scale

theorem owes_nonneg (m : Rec.Market) (l : Rec.Leg) : 0 ≤ owes m l := by
  unfold owes
  omega

theorem owes_index (m m' : Rec.Market) (l : Rec.Leg) (same : index m l.side = index m' l.side) :
    owes m l = owes m' l := by
  unfold owes ahead
  rw [same]

theorem ahead_settled (m : Rec.Market) (l : Rec.Leg) (settled : l.entryK = index m l.side) : ahead m l = 0 := by
  unfold ahead
  rw [settled, Int.sub_self, Int.zero_mul, Int.zero_ediv, Int.mul_zero]

/-- A position that is settled owes nothing. -/
theorem settled_owes_nothing (m : Rec.Market) (l : Rec.Leg) (settled : l.entryK = index m l.side) : owes m l = 0 := by
  unfold owes
  rw [ahead_settled m l settled, scale_is]
  omega

/-- A loss that fits one booking is computed with `moved` as it is: nothing is counted as everything. -/
theorem moved_fits (l : Rec.Leg) (i : UInt64) (some : l.qty ≠ 0)
    (fit : -(Impl.Settle.most.toNat : Int) ≤ (l.qty.toNat : Int) * moved l i /
      (POS_SCALE.toNat * K_SCALE.toNat * Audit.PARTS)) :
    moved l i = min (((i.toNat : Int) - l.entryK.toNat) * (Audit.FACTOR_ONE : Nat) / (l.factor.toNat : Int))
      (2 ^ 64 - 1) := by
  unfold moved
  dsimp only
  split
  · rename_i all
    exfalso
    have units : 1 ≤ (l.qty.toNat : Int) := by
      have : l.qty.toNat ≠ 0 := fun z => some (UInt64.toNat_inj.mp z)
      omega
    have below : moved l i = -(2 ^ 128) := by
      unfold moved
      exact ite_eq_left all
    rw [below] at fit
    have most : (Impl.Settle.most.toNat : Int) = 18446744073709551615 := by decide
    have unit : ((POS_SCALE.toNat : Int) * K_SCALE.toNat * (Audit.PARTS : Nat)) = 10000000000000000 := by decide
    rw [most, unit] at fit
    omega
  · rfl

end Percolator.Core.Proofs.LateKeeper
