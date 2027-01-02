import Percolator.Oracles.Audit.EwmaDrift
import Percolator.Oracles.Proofs.EwmaCrankPlan
import Percolator.Oracles.Proofs.EwmaCrankHandler
import Percolator.Oracles.Proofs.EwmaDriftTime

/-!
# Percolator.Oracles.Proofs.EwmaDriftCrank

A crank in the drift: it moves what the sum says into the mark and the remainder, and Core's price update starts the
sum again.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.EwmaDriftCrank
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle Percolator.Core.Audit
open Percolator.Core.Audit.Funding
open Percolator.Oracles.Audit.EwmaCrank Percolator.Oracles.Audit.EwmaDrift
open Percolator.Oracles.Audit.EwmaOracle (oracleAt)

/-- **The crank's sum is the one of the page**, in a market that has room. -/
theorem sum_is (d : Crank) (q : Quote) (room : d.Room) :
    (d.facts q).sum = stoodAt d.market.before d.c.slot.toNat := by
  obtain ⟨premium, stood⟩ := room
  have h := EwmaCrankHandler.stoodAt_int d.market.before d.c.slot premium stood
  unfold Facts.sum Crank.facts
  dsimp only
  generalize Core.Impl.Funding.owedAt _ _ _ _ _ _ = w at h
  rw [show (PREM_ZERO.toNat : Int) + stoodAt d.market.before d.c.slot.toNat = (w.toNat : Int) by omega,
    Int.toNat_natCast, UInt64.ofNat_toNat]
  omega

/-- **A crank that cuts nothing** moves into the mark and the remainder exactly what stood, at the mark that stood
    then. -/
theorem crank_moves (d : Crank) (q : Quote) {o : CrankOut} (room : d.Room)
    (decided : (d.facts q).decides = .ok o) (down : ¬ (d.facts q).Good) (uncut : (d.facts q).Uncut) :
    ((d.facts q).parts : Int) * o.mark.toNat + o.rem.toNat =
      (d.facts q).parts * d.market.before.markPrice.toNat + d.oracle.before.driftRemainder.toNat +
        d.market.before.markPrice.toNat * stoodAt d.market.before d.c.slot.toNat := by
  have lost := (EwmaCrankPlan.nothingLost _ o decided down uncut).2
  rw [sum_is d q room, Int.mul_sub] at lost
  change ((d.facts q).parts : Int) * o.mark.toNat - (d.facts q).parts * d.market.before.markPrice.toNat +
    o.rem.toNat - d.oracle.before.driftRemainder.toNat =
    d.market.before.markPrice.toNat * stoodAt d.market.before d.c.slot.toNat at lost
  omega

/-- **A crank that cuts nothing leaves the total as it is**, given what Core's price update leaves of the market and
    what the oracle's record holds then. -/
theorem moved_crank (d : Crank) (q : Quote) {o : CrankOut} (room : d.Room)
    (decided : (d.facts q).decides = .ok o) (down : ¬ (d.facts q).Good) (uncut : (d.facts q).Uncut)
    (mark : (marketAt d.committed d.market.key).markPrice = o.mark)
    (priced : (marketAt d.committed d.market.key).lastOracleSlot = d.c.slot)
    (fresh : (marketAt d.committed d.market.key).premiumStood = PREM_ZERO)
    (slot : d.committed.slot = d.c.slot)
    (horizon : (oracleAt d.committed d.oracle.key).markHorizonSlots = d.oracle.before.markHorizonSlots)
    (rem : (oracleAt d.committed d.oracle.key).driftRemainder = o.rem) :
    Percolator.Oracles.Audit.EwmaDrift.moved d.committed d.market.key d.oracle.key = Percolator.Oracles.Audit.EwmaDrift.moved d.c d.market.key d.oracle.key := by
  have moves := crank_moves d q room decided down uncut
  have again : stoodAt (marketAt d.committed d.market.key) d.committed.slot.toNat = 0 :=
    EwmaDriftTime.stoodAt_priced _ (by rw [priced, slot]) fresh
  have market : marketAt d.c d.market.key = d.market.before := rfl
  have oracle : oracleAt d.c d.oracle.key = d.oracle.before := rfl
  unfold Percolator.Oracles.Audit.EwmaDrift.moved
  dsimp only
  rw [again, horizon, rem, mark, market, oracle, Int.mul_zero, Int.add_zero]
  exact moves

end Percolator.Oracles.Proofs.EwmaDriftCrank
