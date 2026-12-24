import LeanSVM.Math
import LeanSVM.Svm.Decl
import LeanSVM.Verify.DslPostStage
import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.TransactionHandler
import Percolator.Records
import Percolator.Oracle.Impl.Feed
import Percolator.Layout
import Percolator.Oracle.Impl.Formats

/-!
# Percolator.Oracle.Impl.EwmaDsl

`ewma_oracle.so` layout, constants and the three opcode handlers on the `LeanSVM.Svm` declarative
DSL. Static account guards are `Query` programs. Every write to `EwmaOracleCfg` state is the
commit of a `VerifiedPostStage`, run after an imperative prefix (clock, feed parser, PDA hash,
CPI). `Percolator.Oracles.Proofs.EwmaDslEq` proves each handler equal to its direct-store form.
-/

set_option autoImplicit false

namespace Percolator.EwmaOracle

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Svm.Decl
open LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslPostStage LeanSVM.Verify.DslBranch LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.DslIxSysvar (queryU16)
open Percolator
open Percolator.OracleAdapter
open Percolator.Oracle

/-! ### Constants, Modes, State Enum & Error Codes -/

def MAGIC_EWMA_ORACLE : UInt32 := 0x4F415745 -- "EWAO"

def MODE_AFTER_HOURS : UInt8 := 0
def MODE_TERMINAL    : UInt8 := 1

def STATE_LIVE       : UInt8 := 0
def STATE_SETTLING   : UInt8 := 1
def STATE_TERMINATED : UInt8 := 2

def FLAG_PIN_LIVE_FID   : UInt8 := 1
def FLAG_PIN_SETTLE_FID : UInt8 := 2

/-- "ewma", the first signer seed. -/
def TAG_EWMA_AUTH : UInt32 := 0x616D7765

def MAX_MARK_HORIZON_SLOTS : UInt64 := 10_000_000 -- ~46 days at 400ms/slot (overflow-free birth check!)

namespace EErr
  def terminated      : UInt64 := 700
  def alreadySettling : UInt64 := 701
  def notExpired      : UInt64 := 702
  def badSettlePrice  : UInt64 := 703
  def badFeeBudget    : UInt64 := 704
  def badPda          : UInt64 := 705
  def notTerminalMode : UInt64 := 706
end EErr

/-! ### Exact Zero-Copy Byte Layout: `EwmaOracleCfg` (376 bytes, 0 admin/owner/pause keys!) -/

namespace EwoOff
  def size             : UInt64 := 376
  def magic            : UInt64 := 0   -- u32 ("EWAO")
  def state            : UInt64 := 4   -- u8  (0=LIVE, 1=SETTLING, 2=TERMINATED)
  def pdaBump          : UInt64 := 5   -- u8
  def feedKind         : UInt64 := 6   -- u8  (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def settleFeedKind   : UInt64 := 7   -- u8  (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def flags            : UInt64 := 8   -- u8  (bit 0 = pinLiveFid, bit 1 = pinSettleFid)
  def mode             : UInt64 := 9   -- u8  (0=MODE_AFTER_HOURS, 1=MODE_TERMINAL, IMMUTABLE!)
  def ahBandBps        : UInt64 := 10  -- u16 immutable after-hours ±band around lastLivePrice
  -- bytes 12..15: zero padding
  def percProg         : UInt64 := 16  -- Pubkey (32B immutable)
  def market           : UInt64 := 48  -- Pubkey (32B immutable)
  def liveFeed         : UInt64 := 80  -- Pubkey (32B immutable)
  def liveFeedOwner    : UInt64 := 112 -- Pubkey (32B immutable)
  def liveFeedId       : UInt64 := 144 -- [u8 x 32] immutable
  def settleFeed       : UInt64 := 176 -- Pubkey (32B immutable)
  def settleFeedOwner  : UInt64 := 208 -- Pubkey (32B immutable)
  def settleFeedId     : UInt64 := 240 -- [u8 x 32] immutable
  def maxFeedAge       : UInt64 := 272 -- u64 immutable
  def maxConfBps       : UInt64 := 280 -- u64 immutable
  def markHorizonSlots : UInt64 := 288 -- u64 immutable
  def expirySlot       : UInt64 := 296 -- u64 immutable
  def minSettlePrice   : UInt64 := 304 -- u64 immutable (>= BPS_DEN in MODE_TERMINAL)
  def maxSettlePrice   : UInt64 := 312 -- u64 immutable (<= MAX_PRICE in MODE_TERMINAL)
  def settleMaxAge     : UInt64 := 320 -- u64 immutable
  def settleMaxConfBps : UInt64 := 328 -- u64 immutable
  -- Mutable state-machine fields:
  def ewmaPrice        : UInt64 := 336 -- u64
  def settledPrice     : UInt64 := 344 -- u64 (0 while LIVE, latched once in TriggerSettle)
  def lastCrankSlot    : UInt64 := 352 -- u64
  def decaySlots       : UInt64 := 360 -- u64 (cached immutable from mkt.fundingCfg >>> 48)
  def lastLivePrice    : UInt64 := 368 -- u64 (last fresh live feed price, initialized to initMark)
end EwoOff

theorem ewmaOracle_layout_sizes_valid :
    EwoOff.lastLivePrice + 8 == EwoOff.size ∧
    EwoOff.size % 8 == 0 ∧
    EwoOff.ahBandBps % 2 == 0 ∧
    EwoOff.ahBandBps + 2 <= EwoOff.percProg ∧
    EwoOff.percProg % 8 == 0 ∧
    EwoOff.ewmaPrice % 8 == 0 ∧
    EwoOff.settledPrice % 8 == 0 ∧
    EwoOff.lastCrankSlot % 8 == 0 ∧
    EwoOff.lastLivePrice % 8 == 0 := by
  decide

/-! ### Pure Step & Birth-Check Specifications (shared by runtime & formal proofs!) -/

/-- Exact integer EV≤0 birth-check predicate (zero overflow in `UInt64` when
    `maxMoveBps ≤ BPS_DEN`, `maxFundBps ≤ MAX_FUND_8H_BPS`, `decaySlots ≤ 65535`,
    `irrecFeeBps ≤ BPS_DEN`, `markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`):
    `2 * max(maxFundBps, maxMoveBps) * decaySlots * (markHorizonSlots + 72_000)
       ≤ irrecFeeBps * 72_000 * markHorizonSlots`. -/
@[inline] def evBudgetOkU64
    (maxMoveBps maxFundBps decaySlots irrecFeeBps markHorizonSlots : UInt64) : Bool :=
  let effRate := if maxFundBps > maxMoveBps then maxFundBps else maxMoveBps
  let lhs := 2 * effRate * decaySlots * (markHorizonSlots + SLOTS_PER_8H)
  let rhs := irrecFeeBps * SLOTS_PER_8H * markHorizonSlots
  lhs <= rhs

/-- Pure clamp-safe monotonic step from `curMark` toward `target` bounded by `maxStep`
    (with instant snap when `isEmpty = true`). -/
@[inline] def computeSettleStepU64
    (curMark target maxStep : UInt64) (isEmpty : Bool) : UInt64 :=
  if isEmpty then target
  else if target >= curMark then
    let d := target - curMark
    let s := if d < maxStep then d else maxStep
    curMark + s
  else
    let d := curMark - target
    let s := if d < maxStep then d else maxStep
    curMark - s

/-! ### Declarative state commits -/

/-- Replace the `state` byte (offset 4) inside word 0 of `EwmaOracleCfg`. -/
@[inline] def patchStateWord0 (w0 : UInt64) (st : UInt8) : UInt64 :=
  (w0 &&& (0xFFFFFF00FFFFFFFF : UInt64)) ||| (st.toUInt64 <<< 32)

/-! ### Op 1 (`Crank`)

One declared handler. The second instruction byte names how the price is read, and the handler
checks that the config says the same. Accounts: `0: cfg (W)`, `1: mkt (W)`, `2: liveFeed`,
`3: ewoPda`, `4: percProg`. -/

/-- The config words a crank uses. -/
structure CrankCfg where
  settled  : UInt64
  lastLive : UInt64
  decay    : UInt64
  horizon  : UInt64
  maxConf  : UInt64
  maxAge   : UInt64
  band     : UInt16
  feedKind : UInt8
  flags    : UInt8
  bump     : UInt8

/-- The market words a crank uses. -/
structure CrankMkt where
  mark     : UInt64
  lastSlot : UInt64
  maxMove  : UInt64
  empty    : Bool
  premium  : UInt64

/-- Everything the price decision of a crank depends on. -/
structure CrankIn where
  state : UInt8
  cfg   : CrankCfg
  mkt   : CrankMkt
  slot  : UInt64
  feed  : Quote

/-- The result: the pushed mark, whether it came from a fresh quote, the new `lastLivePrice`, and
whether settlement is complete. -/
structure CrankOut where
  mark     : UInt64
  fresh    : Bool
  lastLive : UInt64
  done     : Bool

/-- `lastLive + d` and `lastLive - d`, kept inside `[BPS_DEN, MAX_PRICE]`, stop the mark. A mark
already past the edge in the direction of the push stays where it is. -/
@[inline] def clampToBand (mark cand lastLive d : UInt64) (up : Bool) : UInt64 :=
  if up then
    let hi := if d <= MAX_PRICE && lastLive <= MAX_PRICE - d then lastLive + d else MAX_PRICE
    if mark >= hi then mark else if cand <= hi then cand else hi
  else
    let lo := if lastLive > d && lastLive - d > BPS_DEN then lastLive - d else BPS_DEN
    if mark <= lo then mark else if cand >= lo then cand else lo

/-- The price decision of Op 1. Straight-line: every case is computed, then one is chosen. -/
@[inline] def crankPlan (i : CrankIn) : Query.Scalar CrankOut := do
  let m := i.mkt
  -- A mark of 0 is a market without a price yet.
  Query.Scalar.require ((m.mark == 0 || m.mark >= BPS_DEN) && m.mark <= MAX_PRICE &&
    m.maxMove >= 2 && m.maxMove <= BPS_DEN) PErr.invalidParams
  -- Without a price yet: only an empty market, and never a first price below $0.01.
  Query.Scalar.require (m.mark != 0 || (m.empty && (i.state == STATE_SETTLING || i.feed.price >= BPS_DEN)))
    PErr.invalidParams
  -- One step per slot.
  Query.Scalar.require (i.slot > m.lastSlot) OErr.feedStale
  let allowed ← Query.Scalar.mulDiv m.mark
    (if i.slot == m.lastSlot + 1 then m.maxMove >>> 1 else m.maxMove) BPS_DEN
  let limit ← Query.Scalar.mulDiv i.feed.price i.cfg.maxConf BPS_DEN
  let settling := i.state == STATE_SETTLING
  let usable := !settling && i.feed.fresh && i.feed.price > 0 && i.feed.conf <= limit
  let straight := settling || usable
  let target := if settling then i.cfg.settled
    else if i.feed.price < BPS_DEN then BPS_DEN else i.feed.price
  -- The drift with the feed down: the premium, at most `maxMove` percent of it, over `horizon`.
  let up := m.premium > PREM_ZERO
  let mag := if m.premium == 0 then 0 else
    if up then m.premium - PREM_ZERO else PREM_ZERO - m.premium
  let cap := m.maxMove * 100
  let prem := if mag < cap then mag else cap
  let since := i.slot - m.lastSlot
  let dt := if since < i.cfg.decay then since else i.cfg.decay
  let perHorizon ← Query.Scalar.mulDiv m.mark prem POS_SCALE
  let raw ← Query.Scalar.mulDiv perHorizon dt i.cfg.horizon
  let nudge := if raw < allowed then raw else allowed
  let cand := if up then
      (if nudge <= MAX_PRICE - m.mark then m.mark + nudge else MAX_PRICE)
    else
      (if m.mark > nudge && m.mark - nudge > BPS_DEN then m.mark - nudge else BPS_DEN)
  let d ← Query.Scalar.mulDiv i.cfg.lastLive i.cfg.band.toUInt64 BPS_DEN
  let drift := clampToBand m.mark cand i.cfg.lastLive d up
  -- C-1: with the feed down, a repeat of the same price would keep `lastOracleSlot` fresh forever.
  Query.Scalar.require
    (straight || (!m.empty && i.cfg.lastLive != 0 && drift != m.mark)) OErr.feedStale
  let next := if straight then computeSettleStepU64 m.mark target allowed m.empty else drift
  return ⟨next, usable, if usable then target else i.cfg.lastLive,
    settling && next == i.cfg.settled⟩

/-- What the checks of one crank read. `word0` holds the state byte. -/
structure CrankView where
  word0 : UInt64
  state : UInt8
  cfg   : CrankCfg
  mkt   : CrankMkt
  feed  : Quote

variable {l : Nat}

@[inline] def crankCfgQ : Query (Fin 5) l CrankCfg := do
  let settled ← Query.word 0 EwoOff.settledPrice
  let lastLive ← Query.word 0 EwoOff.lastLivePrice
  let decay ← Query.word 0 EwoOff.decaySlots
  let horizon ← Query.word 0 EwoOff.markHorizonSlots
  let maxConf ← Query.word 0 EwoOff.maxConfBps
  let maxAge ← Query.word 0 EwoOff.maxFeedAge
  let band ← queryU16 0 EwoOff.ahBandBps
  let feedKind ← Query.byte 0 EwoOff.feedKind
  let flags ← Query.byte 0 EwoOff.flags
  let bump ← Query.byte 0 EwoOff.pdaBump
  return { settled, lastLive, decay, horizon, maxConf, maxAge, band, feedKind, flags, bump }

@[inline] def crankMktQ : Query (Fin 5) l CrankMkt := do
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  let lastSlot ← Query.word 1 Percolator.Rec.Market.lastOracleSlotOff
  let maxMove ← Query.word 1 Percolator.Rec.Market.maxMoveBpsOff
  let oiL ← Query.word 1 Percolator.Rec.Market.oiLongOff
  let oiS ← Query.word 1 Percolator.Rec.Market.oiShortOff
  let rL ← Query.word 1 Percolator.Rec.Market.rawBasisLongOff
  let rS ← Query.word 1 Percolator.Rec.Market.rawBasisShortOff
  let premium ← Query.word 1 Percolator.Rec.Market.premiumEwmaOff
  return { mark, lastSlot, maxMove, empty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0, premium }

/-- The state the instruction is for, and the config's program and market. -/
@[inline] def crankStateQ (st : UInt8) : Query (Fin 5) l Unit := do
  Query.check ((← Query.byte 0 EwoOff.state) == st) EErr.terminated
  Query.check (← Query.same (.account 4) (.field 0 EwoOff.percProg)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 EwoOff.market)) PErr.marketMismatch

/-- The live feed: the account and owner fixed at Init, in the format `kind`. -/
@[inline] def liveFeedQ (kind : UInt8) : Query (Fin 5) l Unit := do
  Query.check ((← Query.byte 0 EwoOff.feedKind) == kind) OErr.badFeedFormat
  Query.check (← Query.same (.account 2) (.field 0 EwoOff.liveFeed)) OErr.feedMismatch
  Query.check (← Query.same (.owner 2) (.field 0 EwoOff.liveFeedOwner)) Err.illegalOwner

@[inline] def crankViewQ (st : UInt8) (quote : CrankCfg → Query (Fin 5) 2 Quote) :
    Query (Fin 5) 2 CrankView := do
  crankStateQ st
  let word0 ← Query.word 0 0
  let cfg ← crankCfgQ
  let mkt ← crankMktQ
  let feed ← quote cfg
  return ⟨word0, st, cfg, mkt, feed⟩

@[inline] def customRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_CUSTOM
    customQuote (2 : Fin 5) now c.maxAge

@[inline] def chainlinkRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_CHAINLINK
    chainlinkQuote (2 : Fin 5) now c.maxAge

@[inline] def switchboardRead (now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_SWITCHBOARD
    switchboardQuote (2 : Fin 5) now c.maxAge

/-- Pyth ages are in seconds, so the read takes the unix time. A feed id given at Init must match. -/
@[inline] def pythRead (ts now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_LIVE fun c => do
    liveFeedQ FEED_PYTH_V2
    let flags ← Query.byte 0 EwoOff.flags
    pythQuote (2 : Fin 5) ((flags &&& FLAG_PIN_LIVE_FID) != 0) (.field 0 EwoOff.liveFeedId) now ts c.maxAge

/-- Settling reads no feed. -/
@[inline] def settlingRead (_now : UInt64) : Query (Fin 5) 2 CrankView :=
  crankViewQ STATE_SETTLING fun _ => Query.pure ⟨false, 0, 0⟩

/-- `percolator::UpdateOracle(mkt, ewoPda, price, 0, 0)`, signed by `["ewma", cfg, bump]`. -/
@[inline] def updateOracleCall : BoundCpiSpecExt (Fin 5) CrankView CrankOut :=
  .signed (.field 0 EwoOff.percProg) 4 184 24
    (fun _ _ o => IxBytes.u8 IxOp.updateOracle
      (IxBytes.u64 o.mark (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil))))
    (fun _ _ _ => BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
    (fun a _ _ => { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump := a.cfg.bump })

/-- The call in its own function: the compiler otherwise passes a stack size through a join. -/
@[noinline] def callUpdateOracle (cfg mkt ewoPda percProg : AccountView) (price : UInt64) (bump : UInt8) :
    SolanaM Unit :=
  let p : Query.Cursor (Fin 5) :=
    LeanSVM.Verify.Query.Cursor.fixed (slot5 cfg mkt mkt ewoPda percProg) ⟨0, 0⟩ 0
  unroll_handler [invokeBoundExt, CallSigner.write, PdaSpecN.write, keyPtrExt, slot5]
    (invokeBoundExt (.field (0 : Fin 5) EwoOff.percProg) 184 24 (p.slot 4)
      (IxBytes.u8 IxOp.updateOracle
        (IxBytes.u64 price (IxBytes.u8 0 (IxBytes.u64 0 IxBytes.nil))))
      (BoundEntries.cons 1 true false (BoundEntries.cons 3 false true BoundEntries.nil))
      (some (.seeds { tag := TAG_EWMA_AUTH, seed1 := some (.account 0), bump })) p Err.incorrectProgramId)

/-- The crank over one way of reading the price. -/
@[inline] def crank (read : UInt64 → Query (Fin 5) 2 CrankView) (now : UInt64) :
    Handler 1 (Fin 5) 2 CrankView CrankOut where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := EwoOff.size,
           exactSize := some EwoOff.size, tag := some (EwoOff.magic, MAGIC_EWMA_ORACLE) }),
     (1, { owner := .account 4, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
           tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read now
  compute := fun a slot => crankPlan ⟨a.state, a.cfg, a.mkt, slot, a.feed⟩
  fields := fun _ a slot o =>
    Writes.nil
      |>.put EwoOff.lastCrankSlot slot
      |>.put EwoOff.ewmaPrice o.mark
      |>.put EwoOff.lastLivePrice o.lastLive
      |>.put 0 (patchStateWord0 a.word0 (if o.done then STATE_TERMINATED else a.state))
  event := fun _ slot o => ⟨1, o.mark, slot, o.lastLive, 0⟩
  after := fun a _ o p => callUpdateOracle (p.slot 0) (p.slot 1) (p.slot 3) (p.slot 4) o.mark a.cfg.bump

def crankCustom (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entry (crank customRead) getClockSlot PErr.aliasedAccounts input)

def crankSettling (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entry (crank settlingRead) getClockSlot PErr.aliasedAccounts input)

def crankChainlink (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entry (crank chainlinkRead) getClockSlot PErr.aliasedAccounts input)

def crankSwitchboard (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entry (crank switchboardRead) getClockSlot PErr.aliasedAccounts input)

def crankPyth (input : Ptr) : SolanaM Unit := do
  unroll_entry [CallSigner.write, PdaSpecN.write, keyPtrExt] (Handler.entryTimed
    (fun now => crank (pythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

/-- The second instruction byte of a crank that reads no feed. -/
def KIND_SETTLING : UInt8 := 4

/-- Op 1 (`Crank`, permissionless). Instruction: `[1, kind]`. -/
@[inline] def handleCrank (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [(FEED_CUSTOM, crankCustom), (FEED_PYTH_V2, crankPyth), (FEED_CHAINLINK, crankChainlink),
     (FEED_SWITCHBOARD, crankSwitchboard),
     (KIND_SETTLING, crankSettling)] OErr.badFeedFormat kind input)

/-! ### Op 2 (`TriggerSettle`)

One declared handler per settle feed format, as for the crank: the second instruction byte names
the format and the config must say the same. Accounts: `0: cfg (W)`, `1: mkt`, `2: settleFeed`,
`3: percProg`. -/

/-- What the checks of one settlement read. -/
structure SettleView where
  word0   : UInt64
  quote   : Quote
  maxConf : UInt64
  minP    : UInt64
  maxP    : UInt64
  mark    : UInt64

/-- The config is live and terminal, the market and program are the ones it names, and it has expired. -/
@[inline] def settleStateQ (slot : UInt64) : Query (Fin 4) l UInt64 := do
  Query.check ((← Query.byte 0 EwoOff.mode) == MODE_TERMINAL) EErr.notTerminalMode
  Query.check ((← Query.byte 0 EwoOff.state) == STATE_LIVE) EErr.alreadySettling
  Query.check (← Query.same (.account 3) (.field 0 EwoOff.percProg)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 EwoOff.market)) PErr.marketMismatch
  Query.check ((← Query.byte 1 Percolator.Rec.Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  let expiry ← Query.word 0 EwoOff.expirySlot
  Query.check (slot >= expiry) EErr.notExpired
  return expiry

/-- The settle feed fixed at Init, in the format `kind`; returns the age limit for it. A settle feed
of the live feed's format is also held to `maxFeedAge`: across formats the units differ. -/
@[inline] def settleFeedQ (kind : UInt8) : Query (Fin 4) l UInt64 := do
  Query.check ((← Query.byte 0 EwoOff.settleFeedKind) == kind) OErr.badFeedFormat
  Query.check (← Query.same (.account 2) (.field 0 EwoOff.settleFeed)) OErr.feedMismatch
  Query.check (← Query.same (.owner 2) (.field 0 EwoOff.settleFeedOwner)) Err.illegalOwner
  let settleAge ← Query.word 0 EwoOff.settleMaxAge
  let liveAge ← Query.word 0 EwoOff.maxFeedAge
  let liveKind ← Query.byte 0 EwoOff.feedKind
  return if kind != liveKind || settleAge < liveAge then settleAge else liveAge

/-- For feeds dated by slot, "published at or after expiry" is one more age limit. -/
@[inline] def sinceExpiry (age slot expiry : UInt64) : UInt64 :=
  if age < slot - expiry then age else slot - expiry

@[inline] def settleTailQ (word0 : UInt64) (q : Quote) : Query (Fin 4) l SettleView := do
  Query.check q.fresh OErr.feedStale
  let maxConf ← Query.word 0 EwoOff.settleMaxConfBps
  let minP ← Query.word 0 EwoOff.minSettlePrice
  let maxP ← Query.word 0 EwoOff.maxSettlePrice
  let mark ← Query.word 1 Percolator.Rec.Market.markPriceOff
  return ⟨word0, q, maxConf, minP, maxP, mark⟩

@[inline] def settleCustomRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_CUSTOM
  let word0 ← Query.word 0 0
  let q ← customQuote (2 : Fin 4) now (sinceExpiry age now expiry)
  settleTailQ word0 q

@[inline] def settleChainlinkRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_CHAINLINK
  let word0 ← Query.word 0 0
  let q ← chainlinkQuote (2 : Fin 4) now (sinceExpiry age now expiry)
  settleTailQ word0 q

@[inline] def settleSwitchboardRead (now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_SWITCHBOARD
  let word0 ← Query.word 0 0
  let q ← switchboardQuote (2 : Fin 4) now (sinceExpiry age now expiry)
  settleTailQ word0 q

/-- Pyth: the post slot is chosen by whoever posts, so the publish time must also be no older than
the time since expiry, at three slots to a second or fewer. -/
@[inline] def settlePythRead (ts now : UInt64) : Query (Fin 4) 2 SettleView := do
  let expiry ← settleStateQ now
  let age ← settleFeedQ FEED_PYTH_V2
  let word0 ← Query.word 0 0
  let flags ← Query.byte 0 EwoOff.flags
  let q ← pythQuote (2 : Fin 4) ((flags &&& FLAG_PIN_SETTLE_FID) != 0) (.field 0 EwoOff.settleFeedId)
    now ts age
  Query.check q.fresh OErr.feedStale
  let posted ← Query.word 2 PythOff.postedSlot
  let published ← Query.word 2 PythOff.publishTime
  Query.check (posted >= expiry) EErr.notExpired
  Query.check (published > ts || ts - published <= (now - expiry) / 3) EErr.notExpired
  settleTailQ word0 q

/-- The quote's confidence and price are within the limits of the config. Returns whether the market
is already at the price. -/
@[inline] def settlePlan (v : SettleView) : Query.Scalar Bool := do
  let widest ← Query.Scalar.mulDiv v.quote.price v.maxConf BPS_DEN
  Query.Scalar.require (v.quote.conf <= widest) OErr.feedWideConf
  Query.Scalar.require (v.quote.price >= v.minP && v.quote.price <= v.maxP) EErr.badSettlePrice
  return v.quote.price == v.mark

/-- One settlement: store the price once, then settle, or terminate if the market is there. -/
@[inline] def settle (read : UInt64 → Query (Fin 4) 2 SettleView) (now : UInt64) :
    Handler 1 (Fin 4) 2 SettleView Bool where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, owner := .program, minSize := EwoOff.size,
           exactSize := some EwoOff.size, tag := some (EwoOff.magic, MAGIC_EWMA_ORACLE) }),
     (1, { owner := .account 3, minSize := Percolator.Rec.Market.size, exactSize := some Percolator.Rec.Market.size,
           tag := some ((0 : UInt64), MAGIC_MARKET) })]
  errAlias := PErr.aliasedAccounts
  read := read now
  compute := fun v _ => settlePlan v
  fields := fun _ v _ done =>
    Writes.nil
      |>.put EwoOff.settledPrice v.quote.price
      |>.put 0 (patchStateWord0 v.word0 (if done then STATE_TERMINATED else STATE_SETTLING))
  event := fun v slot _ => ⟨2, v.quote.price, slot, v.mark, 0⟩

def settleCustom (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleCustomRead) getClockSlot PErr.aliasedAccounts input)

def settleChainlink (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleChainlinkRead) getClockSlot PErr.aliasedAccounts input)

def settleSwitchboard (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entry (settle settleSwitchboardRead) getClockSlot PErr.aliasedAccounts input)

def settlePyth (input : Ptr) : SolanaM Unit := do
  unroll_entry [] (Handler.entryTimed
    (fun now => settle (settlePythRead now.unixTime) now.slot) Handler.getClockNow PErr.aliasedAccounts input)

/-- Op 2 (`TriggerSettle`, permissionless). Instruction: `[2, kind]`. -/
@[inline] def handleTriggerSettle (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [(FEED_CUSTOM, settleCustom), (FEED_PYTH_V2, settlePyth), (FEED_CHAINLINK, settleChainlink),
     (FEED_SWITCHBOARD, settleSwitchboard)]
    OErr.badFeedFormat kind input)

end Percolator.EwmaOracle
