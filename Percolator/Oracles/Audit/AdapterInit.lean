import Percolator.Oracle.Impl.AdapterInitDsl

/-!
# Percolator.Oracles.Audit.AdapterInit

**What the next adapter's Init accepts and writes.** It is not deployed: nothing calls these two
entries yet.

A successful Init writes every word of the account (`Rec.Adapter.init`), from the checked values
of `AdapterSetup`. `authority` is account 1, which is the canonical program address of
`["orac", the adapter's key]`, and `pdaBump` is that address's bump.

Not here: that nothing changes the configuration afterwards. That is a statement about the whole
program and waits for its dispatch.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterInit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Oracle Percolator.OracleAdapter

/-- What an accepted Init has checked, and where each value comes from. `x.acct i` is account `i`
before the instruction, `x.key i` its key, `x.ix` the instruction data. -/
structure Checked {n : Nat} (x : Query.Inputs (Fin n)) (auth percProg mkt feed : Fin n)
    (hasQuote : Bool) (s : AdapterSetup) : Prop where
  length        : UInt64.ofNat x.ix.size = 117
  /-- The accounts that are named. -/
  authority     : s.authority = x.key auth
  percProg      : s.percProg = x.key percProg
  market        : s.market = x.key mkt
  feedAccount   : s.feedAccount = x.key feed
  feedOwner     : s.feedOwner = (x.acct feed).owner
  feedAlive     : (x.acct feed).lamports ≠ 0
  /-- The market is not tombstoned, has an oracle authority and a step limit of at most 100%. -/
  marketStatus  : byteArrayRead (x.acct mkt).data MktOff.status.toNat ≠ STATUS_TOMBSTONED
  marketOracle  : nonZero (byteArrayReadPubkey (x.acct mkt).data MktOff.oracleAuth.toNat) = true
  marketStep    : byteArrayReadU64 (x.acct mkt).data MktOff.maxMoveBps.toNat ≤ BPS_DEN
  /-- The formats. -/
  feedType      : s.feedType = byteArrayRead x.ix 2 ∧ s.feedType ≤ FEED_SWITCHBOARD
  quoteFeedType : s.quoteFeedType = byteArrayRead x.ix 3 ∧
                  (if hasQuote then s.quoteFeedType ≤ FEED_SWITCHBOARD else s.quoteFeedType = 0)
  /-- The limits. -/
  maxFeedAge    : s.maxFeedAge = byteArrayReadU64 x.ix 4 ∧ 1 ≤ s.maxFeedAge ∧
                  s.maxFeedAge ≤ MAX_ORACLE_STALENESS
  maxConfBps    : s.maxConfBps = byteArrayReadU64 x.ix 12 ∧ s.maxConfBps ≤ BPS_DEN
  fundingBps    : s.fundingBps = byteArrayReadU64 x.ix 20 ∧ s.fundingBps ≤ BPS_DEN
  feedId        : s.feedId = byteArrayReadPubkey x.ix 28
  /-- The average. `hybrid` is byte 92. -/
  hybrid        : byteArrayRead x.ix 92 ≤ 1
  alpha         : s.alpha = byteArrayReadU64 x.ix 93 ∧ s.alpha ≤ BPS_DEN
  maxDev        : s.maxDev = byteArrayReadU64 x.ix 101 ∧ s.maxDev ≤ BPS_DEN
  initEwma      : s.initEwma = byteArrayReadU64 x.ix 109 ∧ s.initEwma ≤ MAX_PRICE
  noAverage     : s.alpha = 0 → byteArrayRead x.ix 92 = 0 → s.maxDev = 0 ∧ s.initEwma = 0
  flags         : s.flags =
                    (if hasQuote then FLAG_HAS_QUOTE else 0) |||
                    (if nonZero s.feedId then FLAG_PIN_FID else 0) |||
                    (if nonZero s.quoteFeedId then FLAG_PIN_QFID else 0) |||
                    (if byteArrayRead x.ix 92 != 0 then FLAG_HYBRID_AH else 0)

/-- An accepted Init without a quote side: accounts `adapter, authority, percProg, market, feed`. -/
def PlainInit : Prop :=
  ∀ c c' ms sg ix pid calls, AgaveTxBounds c ms sg ix →
    RanCalling initAdapterPlain c ms sg ix pid c' calls →
    ∃ x : Query.Inputs (Fin 5), ∃ s, Saw x c ms sg ix pid ∧
      plainAuthority.matchesPda x = true ∧ Checked x 1 2 3 4 false s ∧
      s.quoteFeed = ⟨0, 0, 0, 0⟩ ∧ s.quoteFeedOwner = ⟨0, 0, 0, 0⟩ ∧ s.quoteFeedId = ⟨0, 0, 0, 0⟩ ∧
      calls = [] ∧
      Wrote c c' pid [(x.key 0, (Rec.Adapter.init (newAdapter s (plainAuthority.bump x))).words)]

/-- With a quote side: account 5 is the quote feed. -/
def QuoteInit : Prop :=
  ∀ c c' ms sg ix pid calls, AgaveTxBounds c ms sg ix →
    RanCalling initAdapterQuote c ms sg ix pid c' calls →
    ∃ x : Query.Inputs (Fin 6), ∃ s, Saw x c ms sg ix pid ∧
      quoteAuthority.matchesPda x = true ∧ Checked x 1 2 3 4 true s ∧
      s.quoteFeed = x.key 5 ∧ s.quoteFeedOwner = (x.acct 5).owner ∧ (x.acct 5).lamports ≠ 0 ∧
      s.quoteFeedId = byteArrayReadPubkey x.ix 60 ∧ calls = [] ∧
      Wrote c c' pid [(x.key 0, (Rec.Adapter.init (newAdapter s (quoteAuthority.bump x))).words)]

structure InitPromises : Prop where
  plain : PlainInit
  quote : QuoteInit

end Percolator.Oracles.Audit.AdapterInit
