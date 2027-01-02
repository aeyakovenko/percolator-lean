import LeanSVM.Verify.ProgramSigns
import Percolator.BufferPools.Audit.ShareValue
import Percolator.Oracles.Audit.AdapterHistory

/-!
# A market with the oracle adapter gets its price from the feed only

A market whose price key is the address of an oracle adapter gets a new price only when that adapter is cranked, and the
new mark price is what the adapter decides from its feed. As long as the market is there and keeps its number, no
instruction of Core, of the adapter or of anybody else moves the price in any other way, and none of them ties the
market to another feed or changes the adapter's settings.

Once the feed stops (for a market with two feeds: either of them), its last price counts for at most the market's limit
plus the feed's own age limit, however often anyone sends it again: a price is given only while the publication of each
of the adapter's feeds is at most `maxFeedAge` old (`ThePrice` in `AdapterCrank`; `ThePriceIsTheFeeds` says it for the
base feed), and Core counts it for the market's `maxStaleness` after that. For a Pyth or Chainlink feed `maxFeedAge` is
in seconds, for a Switchboard or custom feed in slots. After a halt: see `AdapterRead`.

What this does not say:
* when anybody cranks: the price can be that old;
* that the feed is right: the adapter trusts what its feed account holds, within the limits set at `Init`;
* anything about funding.

ASSUMED: nobody but the adapter program signs for the adapter's address (`AdapterIsOurs`, which says what is assumed).

ASSUMED: no other adapter record has the same signing address (`OwnKey`; it would be a SHA-256 collision). It is asked
of the records before the step, and for `ItStaysFed` also of those after it, because a step can set up an adapter.

Proofs in `Proofs/PriceFromTheFeed.lean`. That the premises hold together, also for a step in which the price moves, is
shown in `Proofs/PriceFromTheFeedExample*.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.PriceFromTheFeed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.AdapterHistory Percolator.Oracles.Audit.AdapterCrank
open Percolator.Oracles.Audit.AdapterRead (Young)
open Percolator.BufferPools.Audit.ShareValue (Step)

/-- ASSUMED: no adapter record on the chain but `a` signs for the address `k` (that would be a SHA-256 collision). -/
def OwnKey (c : Chain) (pid k a : Pubkey) : Prop :=
  ∀ b bump, IsAdapter c pid b → IsProgramAddress (AdapterInit.seeds b) bump pid k → b = a

/-- ASSUMED: nobody but the adapter program signs for the address that it derives for the adapter at `a`, from the
adapter's seeds (`AdapterInit.seeds a`) and the bump that the record holds, and it is not the incinerator's address.
Solana derives such an address with SHA-256 and keeps it off the curve. So it has no private key, and another program
could get the same address only through a hash collision. That the market's price key is this address is `Fed.key`. -/
def AdapterIsOurs (ada : Deployment) (c : Chain) (a : Pubkey) : Prop :=
  DerivedIsTheProgramsOwn ada (AdapterInit.seeds a) (adapterAt c a).pdaBump

/-- The market `mkt` of the real Core gets its price from the adapter `a`: they name each other, and the market's price
key is the address that the adapter derives for itself. -/
structure Fed (ada core : Deployment) (c : Chain) (dex mkt a : Pubkey) : Prop where
  programs : Reached Percolator.Oracle.Adapter.dispatch ada c ∧ Reached Percolator.Core.program core c ∧
    ada.progId ≠ core.progId
  market : MarketOf c core.progId dex mkt
  adapter : IsAdapter c ada.progId a
  names : (adapterAt c a).percProg = core.progId ∧ (adapterAt c a).market = mkt ∧ (adapterAt c a).dex = dex ∧
    (adapterAt c a).marketId = (marketAt c mkt).marketId
  key : IsProgramAddress (AdapterInit.seeds a) (adapterAt c a).pdaBump ada.progId (marketAt c mkt).oracleAuth
  alone : AdapterIsOurs ada c a
  own : OwnKey c ada.progId (marketAt c mkt).oracleAuth a

/-- In any step, the market's price (mark, its slot, and the two indexes that it moves) stays, or the adapter was
cranked and the new mark is what it decided, at the current slot, from a publication that was looked at in this slot
and is at most `maxFeedAge` old. -/
def ThePriceIsTheFeeds : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  let m := marketAt c mkt; let m' := marketAt c' mkt
  (m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort) ∨
  ∃ (d : Crank) (u : UInt64), Ran d ada c e c' ∧ d.adapter.key = a ∧ d.market.key = mkt ∧
    d.facts.decides = .ok u ∧ m'.markPrice = u ∧ m'.lastOracleSlot = c.slot ∧
    (d.facts.side false).lookedAt = c.slot ∧
    Young (d.facts.inSeconds false) d.facts.now d.facts.limits.maxAge (d.facts.side false).time

/-- After any step the market still gets its price from the adapter. -/
def ItStaysFed : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  OwnKey c' ada.progId (marketAt c mkt).oracleAuth a → Fed ada core c' dex mkt a

end Percolator.Oracles.Audit.PriceFromTheFeed
