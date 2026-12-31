import Percolator.BufferPools.Audit.ShareValue
import Percolator.Oracles.Audit.EwmaOracle

/-!
# While the feed is down, the mark moves by the premium of exactly the slots in which it stood, each once

`TheDriftIsThePremium` is this as one equation over a history of the real Core and the EWMA oracle. Every time some
slots pass, the premium of each of them, as the last trade left it, counts once, at the mark that stands then. Who
trades, and who cranks and how often, changes nothing else.

What "exactly" leaves out:
* premiums of opposite signs cancel;
* a market that empties starts the sum again;
* what one crank cannot move in its largest step is dropped;
* what the band around the last good price, or the range from $0.01 to `MAX_PRICE`, cuts off is dropped;
* the mark moves in whole price units: less than one unit is kept for later;
* the oracle drifts only for `maxDrift` slots after the last good feed;
* slots more than 80 hours after the last price do not count.

This is bookkeeping: what the mark has moved, with what it still owes, is what stood. It holds even if no crank
succeeds. That the mark moves is `ThePrice` and `AlwaysWhenItCan` on `EwmaCrank`.

And the drift starts with the last price: a crank with a good feed sets the mark and starts the sum and the remainder
again.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaDrift
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle
open Percolator.Core.Audit Percolator.Oracles.Audit.EwmaOracle Percolator.Oracles.Audit.EwmaCrank
open Percolator.BufferPools.Audit.ShareValue (AnyStep)

/-- A step that leaves the market `mkt` and the oracle `o` there: the market keeps its number and somebody holds
    something in it before the step. -/
structure Keeps (core : Deployment) (dex mkt o : Pubkey) (ewma : Deployment) (c c' : Chain) : Prop where
  market : MarketOf c' core.progId dex mkt
  same   : (marketAt c' mkt).marketId = (marketAt c mkt).marketId
  held   : (marketAt c mkt).rawBasisLong ≠ 0 ∨ (marketAt c mkt).rawBasisShort ≠ 0
  oracle : IsOracle c' ewma.progId o

/-- A history in which the price of the market moves only by cranks of the oracle `o` with the feed down, none of which
    is cut. The last number is `total`: for every passing of time, the mark times the premium of the slots that passed
    (`passed` in `Core/Audit/Funding.lean`). -/
inductive Drifts (ewma core : Deployment) (dex mkt o : Pubkey) : Chain → List TxEntry → Chain → Int → Prop where
  | nil (c : Chain) : Drifts ewma core dex mkt o c [] c 0
  /-- A transaction that leaves the price, and the oracle's record, as they are. -/
  | quiet {c b c' e es total} (step : AnyStep ewma core c e b) (keeps : Keeps core dex mkt o ewma c b)
      (price : (marketAt b mkt).markPrice = (marketAt c mkt).markPrice ∧
        (marketAt b mkt).lastOracleSlot = (marketAt c mkt).lastOracleSlot)
      (record : oracleAt b o = oracleAt c o) (rest : Drifts ewma core dex mkt o b es c' total) :
      Drifts ewma core dex mkt o c (e :: es) c' total
  /-- A crank of `o` for this market while its feed is not good, in which nothing cuts what is due (`Uncut`). -/
  | crank {c c' es total} (d : Crank) (q : Quote) (ran : EwmaOracle.Ran d ewma c (.ours d.metas d.sg d.ix d.calls)
        d.committed)
      (core_ : Deployed d.core.key core.entrypoint d.cpi d.linked) (named : d.core.key = core.progId)
      (step : AnyStep ewma core c (.ours d.metas d.sg d.ix d.calls) d.committed)
      (ours : d.oracle.key = o ∧ d.market.key = mkt) (keeps : Keeps core dex mkt o ewma c d.committed)
      (down : d.Reads q ∧ ¬ (d.facts q).Good)
      (uncut : (d.facts q).Uncut)
      (rest : Drifts ewma core dex mkt o d.committed es c' total) :
      Drifts ewma core dex mkt o c (.ours d.metas d.sg d.ix d.calls :: es) c' total
  | reap {c c' es total} (rest : Drifts ewma core dex mkt o (reapZeroLamportAccounts c) es c' total) :
      Drifts ewma core dex mkt o c es c' total
  /-- Time passes. -/
  | time {c b c' es total} (slot : c.slot.toNat ≤ b.slot.toNat) (accts : b.accts = c.accts)
      (rest : Drifts ewma core dex mkt o b es c' total) :
      Drifts ewma core dex mkt o c es c'
        ((marketAt c mkt).markPrice.toNat * Funding.passed (marketAt c mkt) c.slot.toNat b.slot.toNat + total)

/-- The mark, the remainder and the sum, in one number: in parts of a price unit, what the drift has moved and still
    owes. -/
def moved (c : Chain) (mkt o : Pubkey) : Int :=
  let m := marketAt c mkt
  (PREM_FULL.toNat * (oracleAt c o).markHorizonSlots.toNat : Nat) * (m.markPrice.toNat : Int) +
    (oracleAt c o).driftRemainder.toNat + m.markPrice.toNat * Funding.stoodAt m c.slot.toNat

/-- **The drift is the premium that stood, each slot once.** From a state that the real Core reached, over any such
    history: what the mark has moved, with what is still owed, has grown by the premium of exactly the slots that
    passed, each at the mark that stood then. -/
def TheDriftIsThePremium : Prop := ∀ (ewma core : Deployment) (dex mkt o : Pubkey) (c c' : Chain) (es : List TxEntry)
  (total : Int), ewma.entrypoint = Percolator.EwmaOracle.dispatch → ewma.progId ≠ core.progId →
  Reached Percolator.Core.program core c → MarketOf c core.progId dex mkt → IsOracle c ewma.progId o →
  Drifts ewma core dex mkt o c es c' total → moved c' mkt o = moved c mkt o + total

def Promises : Prop := TheDriftIsThePremium
end Percolator.Oracles.Audit.EwmaDrift
