import Percolator.Audit.Keepers
import Percolator.Core.Proofs.PortfolioSane
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Proofs.KeepersGreedy
import Percolator.Proofs.KeepersBytes

/-! # One refresh, seen from the chain where the run began -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioThen

/-! ### The places of a portfolio, and the sums over the chain where the run began -/

def slot (c : Chain) (p : Pubkey) (j : Nat) : Rec.Leg := positionIn (c.acctOrEmpty p).data j
/-- The unpaid gain in a place. -/
def unpaid (c : Chain) (p : Pubkey) (j : Nat) : Nat := (slot c p j).posPnl.toNat
/-- A place that is taken, by a position of the market `k`. -/
def inMarket (c : Chain) (p k : Pubkey) (j : Nat) : Bool := decide ((slot c p j).active ≠ 0 ∧ (slot c p j).market = k)
/-- `f` over the places that the portfolios `S` held in the market `k` when the run began. -/
def total (c : Chain) (k : Pubkey) (S : List Pubkey) (f : Pubkey → Nat → Nat) : Nat :=
  (S.map fun p => over (inMarket c p k) (f p) (List.range 8)).sum

def place (c : Chain) (p : Pubkey) (j : Nat) : Rec.Market := marketAt c (slot c p j).market
/-- The result that a refresh books for a place, in the chain `c`. -/
def result (c : Chain) (p : Pubkey) (j : Nat) : Int :=
  resultOf (place c p j) (place c p j).totalPosPnl.toNat (slot c p j)
def gain (c : Chain) (p : Pubkey) (j : Nat) : Nat := ((slot c p j).posPnl.toNat + result c p j).toNat
def loss (c : Chain) (p : Pubkey) (j : Nat) : Nat := (-((slot c p j).posPnl.toNat + result c p j)).toNat
def left (c : Chain) (p : Pubkey) (j : Nat) : Nat := (slot c p j).lockedMm.toNat - loss c p j
def kept (c : Chain) (p : Pubkey) (j : Nat) : Nat := min (left c p j) (mm (slot c p j) (place c p j))
def debt (c : Chain) (p : Pubkey) (j : Nat) : Nat := loss c p j - (slot c p j).lockedMm.toNat
def lacks (c : Chain) (p : Pubkey) (j : Nat) : Nat := mm (slot c p j) (place c p j) - kept c p j
/-- The key by which the places are filled: the market number. -/
def number (c : Chain) (p : Pubkey) (j : Nat) : Nat := (slot c p j).marketId.toNat
def taken (c : Chain) (p : Pubkey) (j : Nat) : Bool := decide ((slot c p j).active ≠ 0)
/-- `f` over the taken places. -/
def all (c : Chain) (p : Pubkey) (f : Nat → Nat) : Nat := over (taken c p) f (List.range 8)
def lacksBelow (c : Chain) (p : Pubkey) (bound : Nat) : Nat :=
  below (number c p) (fun i => if taken c p i then lacks c p i else 0) (List.range 8) bound
/-- What the place gets of the spare money `E`. -/
def filled (c : Chain) (p : Pubkey) (E j : Nat) : Nat := min (lacks c p j) (E - lacksBelow c p (number c p j))

/-- What a position has won since it was last settled, and not booked: units times the move of the index. -/
def rawGain (m : Rec.Market) (l : Rec.Leg) : Nat := if l.side = SIDE_FLAT then 0 else
  l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)

/-- The result of a place does not depend on what its market owes, as long as no gain is cut. -/
theorem result_indep {m : Rec.Market} {l : Rec.Leg} {o o' : Nat} (le : l.posPnl.toNat ≤ o) (le' : l.posPnl.toNat ≤ o')
    (room : o + rawGain m l ≤ Positions.most) (room' : o' + rawGain m l ≤ Positions.most) :
    resultOf m o l = resultOf m o' l ∧ resultOf m o l ≤ rawGain m l := by
  unfold resultOf rawGain at *
  by_cases flat : l.side = SIDE_FLAT
  · simp [flat]
  simp only [flat, ↓reduceIte] at room room' ⊢
  have scale : (POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int) = ((POS_SCALE.toNat * K_SCALE.toNat : Nat) : Int) := by
    norm_cast
  by_cases up : l.entryK.toNat ≤ (index m l.side).toNat
  · have x : (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) =
        ((l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) : Nat)
          : Int) := by
      rw [Int.natCast_ediv, Int.natCast_mul, Int.ofNat_sub up, scale]
    rw [x]
    generalize l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) = g
      at room room' ⊢
    unfold Positions.most at room room'
    unfold Positions.most
    omega
  · have x : (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) ≤ 0 := by
      refine Int.ediv_nonpos_of_nonpos_of_neg ?_ (by decide)
      exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat) = g at x ⊢
    have zero : (index m l.side).toNat - l.entryK.toNat = 0 := by omega
    simp only [zero, Nat.mul_zero, Nat.zero_div] at room room' ⊢
    unfold Positions.most at room room'
    unfold Positions.most
    omega

end Percolator.Proofs.Keepers
