import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.EwmaOracle

/-!
# Percolator.Oracles.Audit.EwmaSettle

What one successful `EwmaOracle` `TriggerSettle` did to the chain. The instruction is `[2, kind]`,
and anyone may send it. Accounts: `0: cfg`, `1: mkt`, `2: settleFeed`, `3: percProg`.

Kind 0 reads a Custom feed, kind 1 a Pyth feed, kind 2 a Chainlink feed, kind 3 a Switchboard feed.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaSettle

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.EwmaOracle

/-- A word of the config. -/
def cfgWord (x : Query.Inputs (Fin 4)) (off : UInt64) : UInt64 := byteArrayReadU64 (x.acct 0).data off.toNat

/-- The age limit of the settle feed: `settleMaxAge`, and also `maxFeedAge` when the live feed has
the same format, `kind`. -/
def ageLimit (x : Query.Inputs (Fin 4)) (kind : UInt8) : UInt64 :=
  if kind != byteArrayRead (x.acct 0).data EwoOff.feedKind.toNat ||
      cfgWord x EwoOff.settleMaxAge < cfgWord x EwoOff.maxFeedAge
  then cfgWord x EwoOff.settleMaxAge else cfgWord x EwoOff.maxFeedAge

/-- The settle feed is the account fixed at Init, held by the owner fixed at Init. -/
def Pinned (x : Query.Inputs (Fin 4)) (kind : UInt8) : Prop :=
  byteArrayRead (x.acct 0).data EwoOff.settleFeedKind.toNat = kind ∧
  x.key 2 = (Key.field 0 EwoOff.settleFeed).get x ∧
  (x.acct 2).owner = (Key.field 0 EwoOff.settleFeedOwner).get x

/-- A Custom quote within the age limit, published at or after expiry. -/
def CustomQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Percolator.Oracle.Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_CUSTOM ∧
  (Percolator.Oracle.customQuote (l := 2) (2 : Fin 4) now.slot
    (sinceExpiry (ageLimit x Percolator.OracleAdapter.FEED_CUSTOM) now.slot
      (cfgWord x EwoOff.expirySlot))).eval x = .ok q

/-- A Chainlink quote within the age limit, published at or after expiry. -/
def ChainlinkQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Percolator.Oracle.Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_CHAINLINK ∧
  (Percolator.Oracle.chainlinkQuote (l := 2) (2 : Fin 4) now.slot
    (sinceExpiry (ageLimit x Percolator.OracleAdapter.FEED_CHAINLINK) now.slot
      (cfgWord x EwoOff.expirySlot))).eval x = .ok q

/-- A Switchboard quote within the age limit, published at or after expiry. -/
def SwitchboardQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Percolator.Oracle.Quote) : Prop :=
  Pinned x Percolator.OracleAdapter.FEED_SWITCHBOARD ∧
  (Percolator.Oracle.switchboardQuote (l := 2) (2 : Fin 4) now.slot
    (sinceExpiry (ageLimit x Percolator.OracleAdapter.FEED_SWITCHBOARD) now.slot
      (cfgWord x EwoOff.expirySlot))).eval x = .ok q

/-- A Pyth quote within the age limit in seconds, posted at or after expiry. The post slot is chosen
by whoever posts, so the publish time must also be no older than the time since expiry, at three
slots to a second or fewer. -/
def PythQuoted (x : Query.Inputs (Fin 4)) (now : Handler.ClockNow)
    (q : Percolator.Oracle.Quote) : Prop :=
  let posted := byteArrayReadU64 (x.acct 2).data Percolator.OracleAdapter.PythOff.postedSlot.toNat
  let published := byteArrayReadU64 (x.acct 2).data Percolator.OracleAdapter.PythOff.publishTime.toNat
  let expiry := cfgWord x EwoOff.expirySlot
  Pinned x Percolator.OracleAdapter.FEED_PYTH_V2 ∧
  (Percolator.Oracle.pythQuote (l := 2) (2 : Fin 4)
    ((byteArrayRead (x.acct 0).data EwoOff.flags.toNat &&& FLAG_PIN_SETTLE_FID) != 0)
    (.field 0 EwoOff.settleFeedId) now.slot now.unixTime
    (ageLimit x Percolator.OracleAdapter.FEED_PYTH_V2)).eval x = .ok q ∧
  expiry ≤ posted ∧
  (now.unixTime < published ∨ now.unixTime - published ≤ (now.slot - expiry) / 3)

/-- **One settlement.** The oracle was a terminal one, still live, past its expiry, and the accounts
were the market and program that it names. The quote of its settle feed was fresh, its confidence
within `settleMaxConfBps` of the price, and the price between the lowest and highest settle price.
That price is stored, and the state becomes terminated if the market is already at it and settling
otherwise. No other account changed and no call was made.

Anybody can send this at any time after expiry, first come first served, with any quote that is from
after expiry and still fresh then. The choice among those is limited only by the age limit of the
config, which the market's creator sets. Nothing is promised about how soon somebody sends it. -/
def Settled (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Percolator.Oracle.Quote → Prop)
    (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall) : Prop :=
  ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix pid ∧
    let cfg := (x.acct 0).data
    let mkt := (x.acct 1).data
    (x.acct 0).owner = pid ∧ UInt64.ofNat cfg.size = EwoOff.size ∧
    byteArrayReadU32 cfg EwoOff.magic.toNat = MAGIC_EWMA_ORACLE ∧
    byteArrayRead cfg EwoOff.mode.toNat = MODE_TERMINAL ∧
    byteArrayRead cfg EwoOff.state.toNat = STATE_LIVE ∧
    x.key 3 = (Key.field 0 EwoOff.percProg).get x ∧
    x.key 1 = (Key.field 0 EwoOff.market).get x ∧
    (x.acct 1).owner = x.key 3 ∧ UInt64.ofNat mkt.size = MktOff.size ∧
    byteArrayReadU32 mkt MktOff.magic.toNat = MAGIC_MARKET ∧
    byteArrayRead mkt MktOff.status.toNat = STATUS_ACTIVE ∧
    cfgWord x EwoOff.expirySlot ≤ c.slot ∧
    ∃ q : Percolator.Oracle.Quote,
      quoted x ⟨c.slot, c.unixTimestamp⟩ q ∧ q.fresh = true ∧
      q.conf.toNat ≤ q.price.toNat * (cfgWord x EwoOff.settleMaxConfBps).toNat / 10000 ∧
      cfgWord x EwoOff.minSettlePrice ≤ q.price ∧ q.price ≤ cfgWord x EwoOff.maxSettlePrice ∧
      calls = [] ∧
      Wrote c c' pid
        [(x.key 0, (Writes.nil
          |>.put EwoOff.settledPrice q.price
          |>.put 0 (patchStateWord0 (byteArrayReadU64 cfg 0)
            (if q.price == byteArrayReadU64 mkt MktOff.markPrice.toNat then STATE_TERMINATED
             else STATE_SETTLING))).words)]

/-- Every successful `[2, kind]` of this `kind` is one settlement. -/
def SettleOfKind (kind : UInt8)
    (quoted : Query.Inputs (Fin 4) → Handler.ClockNow → Percolator.Oracle.Quote → Prop) : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls →
    byteArrayRead ix 0 = 2 → byteArrayRead ix 1 = kind →
    Settled quoted c c' ms sg ix pid calls

/-- **There is no other settlement.** A successful instruction with first byte 2 names one of the
four kinds; any other second byte, or none, is refused. -/
def OnlyKinds : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix →
    RanCalling dispatch c ms sg ix pid c' calls → byteArrayRead ix 0 = 2 →
    2 ≤ ix.size ∧ (byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_CUSTOM ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_PYTH_V2 ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_CHAINLINK ∨
      byteArrayRead ix 1 = Percolator.OracleAdapter.FEED_SWITCHBOARD)

structure SettlePromises : Prop where
  custom      : SettleOfKind Percolator.OracleAdapter.FEED_CUSTOM CustomQuoted
  pyth        : SettleOfKind Percolator.OracleAdapter.FEED_PYTH_V2 PythQuoted
  chainlink   : SettleOfKind Percolator.OracleAdapter.FEED_CHAINLINK ChainlinkQuoted
  switchboard : SettleOfKind Percolator.OracleAdapter.FEED_SWITCHBOARD SwitchboardQuoted
  onlyKinds   : OnlyKinds

end Percolator.Oracles.Audit.EwmaSettle
