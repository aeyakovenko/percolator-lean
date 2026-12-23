import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.PromiseWords
import Percolator.Core.Records
import Percolator.Oracle.Impl.AdapterNext

/-!
# Percolator.Oracles.Audit.AdapterInitCall

**The next adapter's Init (op 0), as sentences. Text for review: not proved in this form yet, and
not deployed.** (`Audit.AdapterInit` proves the same facts about the two handlers in terms of their
inputs.)

Anybody may make an adapter for any market and any feed: Init does not ask the market's consent,
and the market's `oracleAuth` need not be the new adapter's address. Such an adapter has no power.
Core takes a price from it only if the market names its `authority` as the oracle authority.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterInitCall

open LeanSVM LeanSVM.Verify Percolator Percolator.OracleAdapter

accounts InitAcc := adapter, authority, core, market, feed

svm_call Init accounts InitAcc entry Percolator.Oracle.Next.dispatch opcode 0
  records adapter : Percolator.Oracle.Rec.Adapter, market : Percolator.Core.Rec.Market

/-! ### The instruction data: 117 bytes -/

structure Args where
  /-- 0 or 1. With 1, account 5 is the quote feed: the price is feed over quote feed. -/
  hasQuote      : UInt8
  feedType      : UInt8
  quoteFeedType : UInt8
  maxFeedAge    : UInt64
  maxConfBps    : UInt64
  fundingBps    : UInt64
  /-- Zeros pin no id. -/
  feedId        : Pubkey
  quoteFeedId   : Pubkey
  /-- After-hours: the average is used when the feed has stopped. -/
  hybrid        : UInt8
  /-- Weight of a new publication in the average; 0 without `hybrid` keeps no average. -/
  alphaBps      : UInt64
  maxDevBps     : UInt64
  initAverage   : UInt64

def argsOf (ix : ByteArray) : Args :=
  ⟨byteArrayRead ix 1, byteArrayRead ix 2, byteArrayRead ix 3, byteArrayReadU64 ix 4,
   byteArrayReadU64 ix 12, byteArrayReadU64 ix 20, byteArrayReadPubkey ix 28,
   byteArrayReadPubkey ix 60, byteArrayRead ix 92, byteArrayReadU64 ix 93, byteArrayReadU64 ix 101,
   byteArrayReadU64 ix 109⟩

/-- The limits on the arguments. -/
structure Args.Allowed (a : Args) : Prop where
  quoteByte  : a.hasQuote ≤ 1
  feed       : a.feedType ≤ FEED_SWITCHBOARD
  quoteFeed  : if a.hasQuote = 1 then a.quoteFeedType ≤ FEED_SWITCHBOARD else a.quoteFeedType = 0
  age        : 1 ≤ a.maxFeedAge ∧ a.maxFeedAge ≤ MAX_ORACLE_STALENESS
  conf       : a.maxConfBps ≤ BPS_DEN
  funding    : a.fundingBps ≤ BPS_DEN
  hybridByte : a.hybrid ≤ 1
  alpha      : a.alphaBps ≤ BPS_DEN
  deviation  : a.maxDevBps ≤ BPS_DEN
  average    : a.initAverage ≤ MAX_PRICE
  /-- Without an average there is nothing to configure for one. -/
  noAverage  : a.alphaBps = 0 → a.hybrid = 0 → a.maxDevBps = 0 ∧ a.initAverage = 0

/-! ### The accounts -/

variable (d : Init)

def Init.args : Args := argsOf d.ix

/-- Account 5, when the instruction says there is a quote feed. -/
def Init.quote : Option (AttemptAccount ByteArray) :=
  if d.args.hasQuote = 1 then (Attempt.passed d id).head? else none

/-- `["orac", adapter]`: the seeds of the address that signs for a market. -/
def seeds (adapter : Pubkey) : List UInt8 := u32ToLeBytes TAG_ORAC_AUTH ++ pubkeyToBytes adapter

/-- What an Init asks. -/
structure Init.Allowed (d : Init) : Prop where
  length    : d.ix.size = 117
  args      : d.args.Allowed
  /-- The adapter signs, and is an account of this program of the record's size that was never
  written: its marker is 0. So an adapter is set up once. -/
  signed    : d.adapter.signed ∧ d.adapter.writable
  fresh     : IsRecord d.adapter.old d.pid 464 0
  /-- `authority` is the canonical program address of `["orac", adapter]`. -/
  authority : AtCanonical (seeds d.adapter.key) d.pid d.authority.key
  /-- `market` is a market of the program `core`: owned by it, of a market's size, with its marker,
  not tombstoned, naming some oracle authority, with a price step of at most 100%. -/
  market    : IsRecord d.market.old d.core.key Percolator.Core.Rec.Market.size
                Percolator.MAGIC_MARKET
  live      : d.market.before.status ≠ STATUS_TOMBSTONED
  named     : d.market.before.oracleAuth ≠ default
  step      : d.market.before.maxMoveBps ≤ BPS_DEN
  feed      : d.feed.old.lamports ≠ 0
  quote     : d.args.hasQuote = 1 → ∃ q, d.quote = some q ∧ q.old.lamports ≠ 0

/-! ### The new record -/

def flagsOf (a : Args) : UInt8 :=
  (if a.hasQuote = 1 then FLAG_HAS_QUOTE else 0) |||
  (if a.feedId ≠ default then FLAG_PIN_FID else 0) |||
  (if a.hasQuote = 1 ∧ a.quoteFeedId ≠ default then FLAG_PIN_QFID else 0) |||
  (if a.hybrid ≠ 0 then FLAG_HYBRID_AH else 0)

/-- The adapter's record after a successful Init, with the bump `bump`. Both sides are empty: no
publication seen, no price. -/
def Init.record (d : Init) (bump : UInt8) : Percolator.Oracle.Rec.Adapter :=
  let a := d.args
  { pdaBump := bump, feedType := a.feedType, quoteFeedType := a.quoteFeedType, flags := flagsOf a,
    percProg := d.core.key, market := d.market.key, feedAccount := d.feed.key,
    maxFeedAge := a.maxFeedAge, maxConfBps := a.maxConfBps, fundingBps := a.fundingBps,
    feedOwner := d.feed.old.owner, feedId := a.feedId,
    quoteFeed := (d.quote.map (·.key)).getD default,
    quoteFeedOwner := (d.quote.map (·.old.owner)).getD default,
    quoteFeedId := if a.hasQuote = 1 then a.quoteFeedId else default,
    ewmaAlphaBps := a.alphaBps, average := a.initAverage, ewmaMaxDevBps := a.maxDevBps,
    movedAt := 0,
    baseSeen := 0, baseLive := 0, baseId := 0, basePrice := 0, baseConf := 0, baseTime := 0,
    baseLookedAt := 0, quoteSeen := 0, quoteLive := 0, quoteId := 0, quotePrice := 0,
    quoteConf := 0, quoteTime := 0, quoteLookedAt := 0, authority := d.authority.key }

/-! ### The sentences -/

/-- Init succeeds only if it is allowed. -/
def OnlyIf : Prop := ∀ d : Init, d.ok → d.Allowed

/-- A successful Init writes the whole record, with the canonical bump of the authority. The
account keeps its owner, lamports and length, no other account changes and nothing is called. -/
def Effect : Prop := ∀ d : Init, d.ok →
  (∃ bump, CanonicalBump (seeds d.adapter.key) d.pid d.authority.key bump ∧
    d.adapter.after = d.record bump) ∧
  byteArrayReadU32 d.adapter.new.data 0 = Percolator.Oracle.Rec.Adapter.marker ∧
  d.adapter.OnlyDataChanges ∧ d.OnlyChanges [d.adapter.key] ∧ d.calls = []

/-- An allowed Init with the accounts in order, all different, succeeds. -/
def Works : Prop := ∀ d : Init, d.metas.length = 5 + (if d.args.hasQuote = 1 then 1 else 0) →
  d.Distinct → d.Allowed → d.ok

/-- A refused Init changes nothing. -/
def RefusalChangesNothing : Prop := ∀ d : Init, ¬ d.ok → d.after = d.c

structure Promises : Prop where
  onlyIf  : OnlyIf
  effect  : Effect
  works   : Works
  refusal : RefusalChangesNothing

end Percolator.Oracles.Audit.AdapterInitCall
