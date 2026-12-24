import Percolator.Oracles.Audit.EwmaCrank

/-!
# EWMA oracle Op 2 `TriggerSettle`

Fixes the last price of a terminal market, from its settle feed. After that, cranks move the mark to this price
(`EwmaCrank`), and nothing can change it (`EwmaOracle`).

Anybody can do it at any time after expiry, and the first one counts. Whoever is first can choose among all
publications that are from after expiry and still young enough. Only the age limits, which the market's creator chose,
bound that choice. Nothing is promised about how soon somebody does it.

Accounts: oracle (writable), market, settle feed, Percolator Core. Data: `[2, format of the settle feed]`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaSettle
open LeanSVM LeanSVM.Verify Percolator Percolator.Oracle Percolator.OracleAdapter Percolator.EwmaOracle
open Percolator.Oracles.Audit.AdapterRead (Young)

accounts SettleAccounts := oracle, market, feed, core

svm_call Settle accounts SettleAccounts entry Percolator.EwmaOracle.dispatch opcode 2
  records oracle : Percolator.EwmaOracle.Rec.Oracle, market : Percolator.Rec.Market

namespace Settle
variable (d : Settle)

/-- The second byte of the data: 0 custom, 1 Pyth, 2 Chainlink, 3 Switchboard. -/
def format : UInt8 := byteArrayRead d.ix 1

def now : Now := ⟨d.c.slot, d.c.unixTimestamp⟩

/-- The settle feed says `s` now (`EwmaCrank.reader`). It is the account that Init fixed, with the same owner and
    format. -/
def Reads (s : Seen) : Prop :=
  let o := d.oracle.before
  (o.settleFeedKind, o.settleFeed, o.settleFeedOwner) = (d.format, d.feed.key, d.feed.old.owner) ∧
  (EwmaCrank.reader d.format 2 (o.flags &&& FLAG_PIN_SETTLE_FID != 0) (.field 0 Rec.Oracle.settleFeedIdOff) d.now).eval
    d.inputs = .ok s

/-- The age limit for settling. If the live feed has the same format, its limit holds too. -/
def maxAge : UInt64 :=
  let o := d.oracle.before
  if d.format = o.feedKind then min o.settleMaxAge o.maxFeedAge else o.settleMaxAge

/-- `s` was published at or after expiry. A Pyth price is dated in seconds, not in slots. So the slot in which it was
    posted counts (the word at 125). But whoever posts it chooses that slot, so the price must also not be older than
    the time since expiry, with three slots counted as a second. (A slot takes longer than a third of a second, so
    this is the stricter side.) -/
def AfterExpiry (s : Seen) : Prop :=
  let expiry := d.oracle.before.expirySlot
  if d.format = FEED_PYTH_V2 then expiry ≤ byteArrayReadU64 d.feed.old.data 125 ∧
    d.now.time.toNat ≤ s.time.toNat + (d.now.slot.toNat - expiry.toNat) / 3
  else expiry ≤ s.time

/-- The publication `s` can settle: it is well formed, not from the future, young enough and from after expiry, its
    confidence is good enough, and its price is one that Init allowed. -/
def Settles (s : Seen) : Prop :=
  let o := d.oracle.before
  let widest := s.price.toNat * o.settleMaxConfBps.toNat / 10000
  s.formed = true ∧ s.dated = true ∧ Young (d.format == FEED_PYTH_V2) d.now d.maxAge s.time ∧ d.AfterExpiry s ∧
  (0 < s.price ∧ s.price ≤ MAX_PRICE) ∧ s.conf.toNat ≤ widest ∧ widest < 2 ^ 64 ∧
  o.minSettlePrice ≤ s.price ∧ s.price ≤ o.maxSettlePrice

/-- Four different accounts: a terminal oracle that is still live and has expired, and the market that it was set up
    for, which is active. And its settle feed says `s`, which can settle. -/
def Allowed (s : Seen) : Prop :=
  let o := d.oracle.before
  let m := d.market.before
  2 ≤ d.ix.size ∧ d.format < 4 ∧ [d.oracle.key, d.market.key, d.feed.key, d.core.key].Nodup ∧
  IsRecord d.oracle.old d.pid Rec.Oracle.size Rec.Oracle.marker ∧ d.oracle.writable ∧
  IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
  (o.percProg, o.market, o.dex, o.marketId) = (d.core.key, d.market.key, m.dex, m.marketId) ∧
  o.mode = MODE_TERMINAL ∧ o.state = STATE_LIVE ∧ o.expirySlot ≤ d.c.slot ∧ m.status = STATUS_ACTIVE ∧
  d.Reads s ∧ d.Settles s
end Settle

/-- 1. A settlement succeeds exactly when it is allowed. So nothing else that a feed or a market holds can stop it. -/
def WhoCan : Prop := Settle.AtLeastThisManyAccounts ∧ ∀ d : Settle, d.ok ↔ ∃ s, d.Allowed s

/-- 2. It stores the price of the feed. The oracle is settling from then on, or done if the market is at that price
    already. -/
def StoresThePrice : Prop := ∀ d : Settle, d.ok → ∃ s, d.Allowed s ∧ d.oracle.after = { d.oracle.before with
  settledPrice := s.price
  state := if s.price = d.market.before.markPrice then STATE_TERMINATED else STATE_SETTLING }

/-- 3. Nothing else changes, and no program is called. -/
def NothingElse : Prop := ∀ d : Settle, d.ok → d.OnlyChanges [d.oracle.key] ∧ d.oracle.OnlyDataChanges ∧
  IsRecord d.oracle.new d.pid Rec.Oracle.size Rec.Oracle.marker ∧ d.calls = []

/-- 4. There are examples that work: with a custom feed and with a Pyth feed. -/
def SomeCallSucceeds : Prop := ∀ format ∈ [FEED_CUSTOM, FEED_PYTH_V2], ∃ d : Settle, d.format = format ∧ d.ok

def Promises : Prop := WhoCan ∧ StoresThePrice ∧ NothingElse ∧ SomeCallSucceeds
end Percolator.Oracles.Audit.EwmaSettle
