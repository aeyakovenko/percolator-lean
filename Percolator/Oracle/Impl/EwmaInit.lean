import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.TypedRecordForm
import Percolator.Oracle.Records
import Percolator.Records
import Percolator.Oracle.Impl.AdapterInit
import Percolator.Oracle.Impl.EwmaInitPlan

/-!
# Percolator.Oracle.Impl.EwmaInit

`InitEwmaOracle`, one declared handler. Accounts: `0: oracle (S, W)`, `1: authority`, `2: core`,
`3: mkt`, `4: feed`. `authority` is the one address of `["ewma", oracle]`, which the market names as its
oracle authority.

Data, 74 bytes: `[0, feedKind, band@2, maxAge@10, maxConf@18, horizon@26, maxDrift@34, feedId@42]`. The numbers are
8 bytes each. `maxDrift` is how many slots the price may drift without a usable quote.
A feed id of zeros pins nothing, which a Pyth feed does not allow.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt
open Percolator Percolator.Oracle Percolator.OracleAdapter

/-- What `Init` reads. -/
structure Setup where
  args            : InitArgs
  mkt             : InitMkt
  core            : Pubkey
  market          : Pubkey
  dex             : Pubkey
  marketId        : UInt64
  liveFeed        : Pubkey
  liveFeedOwner   : Pubkey
  liveFeedId      : Pubkey

/-- The checks on everything but the address and the creator's numbers. -/
@[inline] def setup {ι : Type} (auth core mkt feed : ι) : Query ι 74 Setup := do
  Query.check ((← Query.ixLen) == 74) Err.invalidInstructionData
  Query.check ((← Query.lamports feed) != 0) Err.accountNotRentExempt
  Query.check (!(← Query.same (.account core) .program)) PErr.invalidParams
  Query.check ((← Percolator.Rec.Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
  -- the market takes its prices from this oracle; a market never changes its oracle authority
  Query.check (← Query.same (Percolator.Rec.Market.q.oracleAuth mkt) (.account auth)) PErr.unauthorized
  let band ← Query.arg 2
  Query.check (band <= BPS_DEN) PErr.invalidParams
  let args : InitArgs :=
    { feedKind := ← Query.argByteAt 1, band := band.toUInt16, maxAge := ← Query.arg 10,
      maxConf := ← Query.arg 18, horizon := ← Query.arg 26,
      maxDrift := ← Query.arg 34 }
  let m : InitMkt :=
    { mark := ← Percolator.Rec.Market.q.markPrice mkt, maxMove := ← Percolator.Rec.Market.q.maxMoveBps mkt,
      imBps := ← Percolator.Rec.Market.q.imBps mkt, mmBps := ← Percolator.Rec.Market.q.mmBps mkt,
      tradeFee := ← Percolator.Rec.Market.q.tradeFeeBps mkt, funding := ← Percolator.Rec.Market.q.fundingCfg mkt }
  let feedId ← argPubkey 42
  -- a Pyth price account can be rewritten to hold another feed: the id is what names the price
  Query.check (args.feedKind != FEED_PYTH_V2 || nonZero feedId) OErr.badFeedId
  return { args, mkt := m, core := ← readKey core, market := ← readKey mkt,
           dex := ← readDex mkt, marketId := ← Percolator.Rec.Market.q.marketId mkt,
           liveFeed := ← readKey feed, liveFeedOwner := ← readOwner feed, liveFeedId := feedId }

/-- The new oracle: its price the market's mark (0 for a market without a price yet), counted as quoted now. -/
@[inline] def newOracle (s : Setup) (bump : UInt8) (slot decay : UInt64) : Rec.Oracle :=
  { pdaBump := bump, feedKind := s.args.feedKind, percProg := s.core, market := s.market,
    liveFeed := s.liveFeed, liveFeedOwner := s.liveFeedOwner, liveFeedId := s.liveFeedId,
    maxFeedAge := s.args.maxAge, maxConfBps := s.args.maxConf, markHorizonSlots := s.args.horizon,
    maxDriftSlots := s.args.maxDrift,
    ahBandBps := s.args.band, lastLiveSlot := slot, decaySlots := decay,
    lastLivePrice := s.mkt.mark, dex := s.dex, marketId := s.marketId }

@[inline] def initHandler {n : Nat} (oracle core mkt : Fin n) (read : Query (Fin n) 74 Setup)
    (signer : PdaSigner (Fin n)) : LeanSVM.Verify.Handler 1 (Fin n) 74 Setup UInt64 where
  targets := fun _ => oracle
  specs :=
    [(oracle, { writable := true, signer := true, owner := .program, minSize := Rec.Oracle.size,
                exactSize := some Rec.Oracle.size, tag := some (0, 0) }),
     (mkt, Percolator.Rec.Market.account { owner := .account core })]
  errAlias := PErr.aliasedAccounts
  read := read
  compute := fun s _ => initPlan s.args s.mkt
  fields := fun _ s slot decay => Rec.Oracle.init (newOracle s signer.bump slot decay)
  event := fun s slot _ => ⟨0, s.args.maxAge, slot, s.mkt.mark, 0⟩

/-- The address that signs for the market: `["ewma", oracle]`, at account 1. -/
def authority : PdaCheck (Fin 5) where
  tag     := TAG_EWMA_AUTH
  seed1   := .account 0
  account := 1

@[inline] def init (signer : PdaSigner (Fin 5)) (_now : UInt64) :=
  initHandler 0 2 3 (setup (1 : Fin 5) 2 3 4) signer

def initOracle (input : Ptr) : SolanaM Unit :=
  CheckedDispatch.exactly 5 (fun input => do
    unroll_entry (Handler.entryPda authority init (input := input))) (input := input)

end Percolator.EwmaOracle
