import Percolator.Oracles.Audit.EwmaDrift
import Percolator.Core.Proofs.FundingOwedAt

/-!
# Percolator.Oracles.Proofs.EwmaDriftTime

Time in the drift: the sum since the last price grows by the premium of the slots that pass.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftTime
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.Core.Audit
open Percolator.Core.Audit.Funding Percolator.Core.Proofs.FundingArith
open Percolator.Oracles.Audit.EwmaDrift

/-- Each slot that passes adds its premium to the sum. -/
theorem stoodAt_passes (m : Rec.Market) {a b : Nat} (priced : m.lastOracleSlot.toNat ≤ a)
    (set_ : m.premiumSlot.toNat ≤ a) (le : a ≤ b) : stoodAt m b = stoodAt m a + passed m a b := by
  have cap : SLOTS_PER_8H.toNat * 10 = 720000 := by decide
  have signed : ∀ l : List Nat, (l.map (premiumAt m)).sum =
      (premium m).sign * (((l.map (fun s => size m (s - m.premiumSlot.toNat))).sum : Nat) : Int) := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add, Int.mul_add]
      rfl
  have shift : ∀ i n, (List.range' (m.premiumSlot.toNat + i) n).map (fun s => size m (s - m.premiumSlot.toNat)) =
      (List.range' i n).map (size m) := by
    intro i n
    rw [← List.map_add_range', List.map_map]
    exact List.map_congr_left fun j _ => by simp [Nat.add_sub_cancel_left]
  suffices added m b = added m a +
      ((List.range' a (min b (m.lastOracleSlot.toNat + 720000) - a)).map
        (fun s => size m (s - m.premiumSlot.toNat))).sum by
    unfold stoodAt passed
    rw [owedAt_added, owedAt_added, signed, cap, this, Int.natCast_add, Int.mul_add]
    omega
  unfold added counted
  dsimp only
  rw [cap, show max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat =
    max m.lastOracleSlot.toNat m.premiumSlot.toNat - m.premiumSlot.toNat from rfl]
  generalize m.premiumSlot.toNat = s at *
  generalize m.lastOracleSlot.toNat = p at *
  by_cases far : a ≤ p + 720000
  · obtain ⟨i, rfl⟩ : ∃ i, a = s + i := ⟨a - s, by omega⟩
    rw [shift, ← List.sum_append_nat, ← List.map_append]
    congr 2
    rw [show p + min (b - p) 720000 - s - (max p s - s) =
        (p + min (s + i - p) 720000 - s - (max p s - s)) + (min b (p + 720000) - (s + i)) by omega,
      ← List.range'_append_1]
    congr 2
    omega
  · rw [show min b (p + 720000) - a = 0 by omega,
      show p + min (b - p) 720000 - s - (max p s - s) = p + min (a - p) 720000 - s - (max p s - s) by omega]
    simp

/-- In the slot of a price update that started the sum again, nothing has stood. -/
theorem stoodAt_priced (m : Rec.Market) {slot : Nat} (now : m.lastOracleSlot.toNat = slot)
    (fresh : m.premiumStood = PREM_ZERO) : stoodAt m slot = 0 := by
  unfold stoodAt stood
  rw [Core.Proofs.FundingOwedAt.priced now, fresh]
  omega

/-- **Time adds the premium of the slots that passed,** at the mark that stands then. -/
theorem moved_time {c b : Chain} {mkt o : Pubkey} (slot : c.slot.toNat ≤ b.slot.toNat) (accts : b.accts = c.accts)
    (priced : (marketAt c mkt).lastOracleSlot.toNat ≤ c.slot.toNat)
    (set_ : (marketAt c mkt).premiumSlot.toNat ≤ c.slot.toNat) :
    Percolator.Oracles.Audit.EwmaDrift.moved b mkt o = Percolator.Oracles.Audit.EwmaDrift.moved c mkt o +
      (marketAt c mkt).markPrice.toNat * passed (marketAt c mkt) c.slot.toNat b.slot.toNat := by
  have same : ∀ k, b.acctOrEmpty k = c.acctOrEmpty k := fun k => by
    unfold Chain.acctOrEmpty
    rw [accts]
  have market : marketAt b mkt = marketAt c mkt := by
    unfold marketAt
    rw [same]
  have oracle : Percolator.Oracles.Audit.EwmaOracle.oracleAt b o =
      Percolator.Oracles.Audit.EwmaOracle.oracleAt c o := by
    unfold Percolator.Oracles.Audit.EwmaOracle.oracleAt
    rw [same]
  unfold Percolator.Oracles.Audit.EwmaDrift.moved
  dsimp only
  rw [market, oracle, stoodAt_passes _ priced set_ slot]
  rw [Int.mul_add]
  omega

end Percolator.Oracles.Proofs.EwmaDriftTime
