import Percolator.Core.Audit.Withdraw
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.WindDown

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for the 3 wind-down
and settlement opcodes:
- Op 16 (`IxOp.resolveMarket`, `SimpleOps.handleResolveMarket`)
- Op 13 (`IxOp.clearDeadLeg`, `TradeAndLiqOps.handleClearDeadLeg`)
- Op 17 (`IxOp.claimResolved`, `TradeAndLiqOps.handleClaimResolved`)

Each promise is paired 1-to-1 with a concrete outer-existential (`∃`) non-vacuity
witness (`*NV`). All 3 opcodes are CPI-free (zero SPL / external CPI calls).
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Shared Pure Audit Helpers -/

abbrev resolveMetas (dex mkt : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩]

abbrev crankMetas (dex mkt pfl : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

abbrev opIx (op : UInt8) : ByteArray := ⟨#[op]⟩

/-- Frozen market configuration and authority keys that wind-down/settlement ops must preserve. -/
structure MarketFrozenRules where
  dex             : Pubkey
  marketId        : UInt64
  oracleAuth      : Pubkey
  insuranceAuth   : Pubkey
  bufferAuth      : Pubkey
  rewardRecipient : Pubkey
  imBps           : UInt64
  mmBps           : UInt64
  liqFeeBps       : UInt64
  tradeFeeBps     : UInt64
  maxMoveBps      : UInt64
  maxOi           : UInt64
  minMm           : UInt64
  fundingCfg      : UInt64
  maxStaleness    : UInt64
  maxFrontBps     : UInt16
  deriving DecidableEq

def marketFrozenRules (m : Market) : MarketFrozenRules :=
  ⟨m.dex, m.marketId, m.oracleAuth, m.insuranceAuth, m.bufferAuth, m.rewardRecipient,
   m.imBps, m.mmBps, m.liqFeeBps, m.tradeFeeBps, m.maxMoveBps, m.maxOi, m.minMm,
   m.fundingCfg, m.maxStaleness, m.maxFrontBps⟩

/-- Exact pro-rata floor payout for a resolved market leg (`floor(posPnl * resolvedNum / resolvedDen)`). -/
def resolvedPayoutNat (m : Market) (l : Leg) : Nat :=
  if m.resolvedDen = 0 then 0 else l.posPnl.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- Exact `deriveAdlU64` value in `Nat`: `ADL_ONE` if `raw = 0 ∨ raw ≤ oi`, else `floor(ADL_ONE * oi / raw)`. -/
def deriveAdlNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then ADL_ONE.toNat else ADL_ONE.toNat * oi.toNat / raw.toNat

/-- Exact `legCloseCap` effective close capacity in `Nat`. -/
def legCloseCapNat (rawB oi raw : UInt64) : Nat :=
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat

/-- Exact post-`closeSingleLegSide` `(oi', rawBasis', adl')` for closing `rawB` on `(oi, raw)`. -/
def closeSidePost (oi raw rawB : UInt64) (isWindDown : Bool) : UInt64 × UInt64 × UInt64 :=
  let r' := raw - rawB
  let oi' :=
    if !isWindDown then oi
    else
      let oiRed :=
        if oi = 0 ∨ raw = 0 then 0
        else if rawB = raw then oi
        else UInt64.ofNat (rawB.toNat * oi.toNat / raw.toNat)
      oi - oiRed
  (oi', r', UInt64.ofNat (deriveAdlNat oi' r'))

/-- Exact market side-accounting transition for `ClearDeadLeg` (`TradeAndLiqOps.handleClearDeadLeg` +
    `Kernels.closeSingleLegSide` + `Market.sub_activeLegs`): decrements `activeLegs` by `1`, keeps
    the opposite side untouched, and updates the leg's side `(oi, rawBasis, adl)` with active-mode
    dead-leg guard or wind-down proportional OI reduction. -/
def clearDeadLegMktStep (m0 m1 : Market) (l0 : Leg) : Prop :=
  1 ≤ m0.activeLegs ∧
  m1.activeLegs = m0.activeLegs - 1 ∧
  (m1.status = m0.status ∨ (m0.status = STATUS_ACTIVE ∧ m1.status = STATUS_WINDDOWN)) ∧
  let isWd := m0.status == STATUS_WINDDOWN
  if l0.side = SIDE_LONG then
    l0.rawBasis ≤ m0.rawBasisLong ∧
    (m0.status = STATUS_ACTIVE →
      m0.oiLong = 0 ∨ legCloseCapNat l0.rawBasis m0.oiLong m0.rawBasisLong = 0) ∧
    (m1.oiLong, m1.rawBasisLong, m1.adlLong) =
      closeSidePost m0.oiLong m0.rawBasisLong l0.rawBasis isWd ∧
    m1.oiShort = m0.oiShort ∧ m1.rawBasisShort = m0.rawBasisShort ∧ m1.adlShort = m0.adlShort
  else
    l0.rawBasis ≤ m0.rawBasisShort ∧
    (m0.status = STATUS_ACTIVE →
      m0.oiShort = 0 ∨ legCloseCapNat l0.rawBasis m0.oiShort m0.rawBasisShort = 0) ∧
    (m1.oiShort, m1.rawBasisShort, m1.adlShort) =
      closeSidePost m0.oiShort m0.rawBasisShort l0.rawBasis isWd ∧
    m1.oiLong = m0.oiLong ∧ m1.rawBasisLong = m0.rawBasisLong ∧ m1.adlLong = m0.adlLong

/-- Exact 3-stage terminal dust & orphan sweep (`Kernels.sweepResolvedDust` on a `STATUS_RESOLVED`
    market when `totalPosPnl = 0`): sweeps residual `realizedPool` dust, zeros `insFronted` and
    sweeps orphan `insurance` when `insuranceAuth = 0 ∧ rewardRecipient ≠ 0`, and sweeps orphan
    `buffer` when `bufferAuth = 0`. -/
def resolvedDustSweep (d : Dex) (m : Market) : Dex × Market :=
  let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
  let (d1, m1) :=
    if m.realizedPool > 0 then
      if hasIns then
        ({ d with totalResidual := d.totalResidual - m.realizedPool
                  totalInsurance := d.totalInsurance + m.realizedPool },
         { m with realizedPool := 0, insurance := m.insurance + m.realizedPool })
      else if hasRew then
        ({ d with totalResidual := d.totalResidual - m.realizedPool
                  totalRewards := d.totalRewards + m.realizedPool },
         { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + m.realizedPool })
      else
        ({ d with totalResidual := d.totalResidual - m.realizedPool
                  totalInsurance := d.totalInsurance + m.realizedPool },
         { m with realizedPool := 0, insurance := m.insurance + m.realizedPool })
    else (d, m)
  let (d2, m2) :=
    if !hasIns && hasRew then
      if m1.insurance > 0 then
        ({ d1 with totalInsurance := d1.totalInsurance - m1.insurance
                   totalRewards := d1.totalRewards + m1.insurance },
         { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance })
      else (d1, { m1 with insFronted := 0 })
    else (d1, { m1 with insFronted := 0 })
  if !hasBuf && m2.buffer > 0 then
    if hasRew then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer
                 totalRewards := d2.totalRewards + m2.buffer },
       { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer })
    else if hasIns then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer
                 totalInsurance := d2.totalInsurance + m2.buffer },
       { m2 with buffer := 0, insurance := m2.insurance + m2.buffer })
    else (d2, m2)
  else (d2, m2)

/-- Sum of a `Leg` field across all active leg slots in serialized portfolio bytes. -/
def pflLegSum (f : Leg → UInt64) (data : ByteArray) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (legAt data j).active = 0 then 0 else (f (legAt data j)).toNat).sum

/-- Exact header-vs-leg margin & flat-zero consistency (`PflMarginExact` + `PflMmExact`). -/
def pflMarginExact (data : ByteArray) : Prop :=
  let h := PortfolioHeader.readBytes data
  h.totalLockedMm.toNat = pflLegSum Leg.lockedMm data ∧
  h.totalMm.toNat = pflLegSum Leg.cachedMm data ∧
  h.totalIm.toNat = pflLegSum Leg.cachedIm data ∧
  ∀ j : Nat, j < MAX_LEGS.toNat →
    (legAt data j).active = 0 ∨ (legAt data j).side = SIDE_FLAT →
      (legAt data j).cachedMm = 0 ∧ (legAt data j).cachedIm = 0 ∧ (legAt data j).lockedMm = 0

/-! ### Op 16 (`ResolveMarket`): Wind-Down to Resolved Transition & Rejects -/

/-- Any passing Op 16 (`IxOp.resolveMarket`) requires a `STATUS_WINDDOWN` market linked to
    `dex` with zero OI, raw basis, and active legs on both sides, transitions the market to
    `STATUS_RESOLVED` with exact `resolvedNum = min realizedPool totalPosPnl ≤ resolvedDen`,
    zeros `insFronted`, preserves frozen market rules, `dex.vaultBalance`, 5-bucket
    `dexSolvent`, and all non-target accounts. -/
def ResolveMarketTransitions : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.resolveMarket →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt rest d' m',
      ms = dex :: mkt :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      m0.dex = dex.key ∧ m0.status = STATUS_WINDDOWN ∧
      m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧
      m0.rawBasisShort = 0 ∧ m0.activeLegs = 0 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let mMid := { m0 with
        status := STATUS_RESOLVED
        resolvedNum := min m0.realizedPool m0.totalPosPnl
        resolvedDen := m0.totalPosPnl
        insFronted := 0 }
      m1.status = STATUS_RESOLVED ∧
      m1.resolvedNum = min m0.realizedPool m0.totalPosPnl ∧
      m1.resolvedDen = m0.totalPosPnl ∧
      m1.resolvedNum ≤ m1.resolvedDen ∧
      m1.insFronted = 0 ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧
      d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (m0.totalPosPnl ≠ 0 → d1 = d0 ∧ m1 = mMid) ∧
      (m0.totalPosPnl = 0 →
        m1.realizedPool = 0 ∧
        (d1, m1) = resolvedDustSweep d0 mMid) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → (runCore c pid ms sg ix).accts k = c.accts k)

/-- Op 16 rejects any market that is not in `STATUS_WINDDOWN` or still has nonzero OI,
    raw basis, or active legs, leaving all accounts unchanged. -/
def ResolveMarketRejectsInvalid : Prop :=
  ∀ c pid dex mkt rest sg ix,
    let ms := dex :: mkt :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.resolveMarket →
    (m0.status ≠ STATUS_WINDDOWN ∨ m0.oiLong ≠ 0 ∨ m0.oiShort ≠ 0 ∨
      m0.rawBasisLong ≠ 0 ∨ m0.rawBasisShort ≠ 0 ∨ m0.activeLegs ≠ 0) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 13 (`ClearDeadLeg`): Dead-Leg Clearing & Margin Consistency -/

/-- Any passing Op 13 (`IxOp.clearDeadLeg`) requires an active or wind-down market and an
    open leg on that market, flattens the leg (`side = SIDE_FLAT`, `rawBasis = 0`, margins
    and lock zeroed), keeps the market non-resolved with frozen rules intact, preserves
    `pflMarginExact`, other legs, `dex.vaultBalance`, 5-bucket `dexSolvent`, and all
    non-target accounts. -/
def ClearDeadLegSettlesAndClears : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.clearDeadLeg →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl rest d' m' p' i,
      ms = dex :: mkt :: pfl :: rest ∧ i < MAX_LEGS.toNat ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0Data := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      let l0 := legAt p0Data i
      m0.dex = dex.key ∧ p0.dex = dex.key ∧
      (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      l0.active ≠ 0 ∧ l0.market = mkt.key ∧ l0.side ≠ SIDE_FLAT ∧ 0 < l0.rawBasis ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let l1 := legAt p'.data i
      m1.status ≠ STATUS_RESOLVED ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧
      clearDeadLegMktStep m0 m1 l0 ∧
      l1.side = SIDE_FLAT ∧ l1.rawBasis = 0 ∧
      l1.cachedMm = 0 ∧ l1.cachedIm = 0 ∧ l1.lockedMm = 0 ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → legAt p'.data j = legAt p0Data j) ∧
      (pflMarginExact p0Data → pflMarginExact p'.data) ∧
      d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → (runCore c pid ms sg ix).accts k = c.accts k)

/-- Op 13 rejects any market whose status is neither `STATUS_ACTIVE` nor `STATUS_WINDDOWN`
    (in particular `STATUS_RESOLVED`), leaving all accounts unchanged. -/
def ClearDeadLegRejectsResolved : Prop :=
  ∀ c pid dex mkt pfl rest sg ix,
    let ms := dex :: mkt :: pfl :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.clearDeadLeg →
    (m0.status ≠ STATUS_ACTIVE ∧ m0.status ≠ STATUS_WINDDOWN) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 17 (`ClaimResolved`): Pro-Rata Resolved Payout & Solvency -/

/-- Any passing Op 17 (`IxOp.claimResolved`) requires a `STATUS_RESOLVED` market and a flat
    leg on that market, credits `pfl.capital` by exact `floor(posPnl * resolvedNum / resolvedDen)`,
    zeros the leg's `posPnl` (and frees the slot when `lockedMm = 0`), decrements `totalPosPnl`
    and `realizedPool`, preserves other legs, frozen market rules, `dex.vaultBalance`,
    5-bucket `dexSolvent`, and all non-target accounts. -/
def ClaimResolvedPayoutAndSolvency : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimResolved →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl rest d' m' p' i,
      ms = dex :: mkt :: pfl :: rest ∧ i < MAX_LEGS.toNat ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0Data := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      let l0 := legAt p0Data i
      let pay := resolvedPayoutNat m0 l0
      m0.dex = dex.key ∧ p0.dex = dex.key ∧ m0.status = STATUS_RESOLVED ∧
      l0.active ≠ 0 ∧ l0.market = mkt.key ∧ l0.side = SIDE_FLAT ∧ l0.rawBasis = 0 ∧
      pay ≤ m0.realizedPool.toNat ∧ pay ≤ d0.totalResidual.toNat ∧ l0.posPnl ≤ m0.totalPosPnl ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let p1 := PortfolioHeader.readBytes p'.data
      let dMid := { d0 with
        totalResidual := d0.totalResidual - UInt64.ofNat pay
        totalCapital := d0.totalCapital + UInt64.ofNat pay }
      let mMid := { m0 with
        realizedPool := m0.realizedPool - UInt64.ofNat pay
        totalPosPnl := m0.totalPosPnl - l0.posPnl }
      p1 = { p0 with capital := p0.capital + UInt64.ofNat pay } ∧
      p1.capital.toNat = p0.capital.toNat + pay ∧
      (legAt p'.data i).posPnl = 0 ∧
      (l0.lockedMm = 0 → (legAt p'.data i).active = 0) ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → legAt p'.data j = legAt p0Data j) ∧
      m1.status = STATUS_RESOLVED ∧
      m1.resolvedNum = m0.resolvedNum ∧
      m1.resolvedDen = m0.resolvedDen ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧
      m1.totalPosPnl = m0.totalPosPnl - l0.posPnl ∧
      m1.realizedPool.toNat ≤ m0.realizedPool.toNat - pay ∧
      (m0.totalPosPnl ≠ l0.posPnl →
        m1.realizedPool.toNat = m0.realizedPool.toNat - pay ∧
        d1 = dMid ∧ m1 = mMid) ∧
      (m0.totalPosPnl = l0.posPnl →
        m1.realizedPool = 0 ∧ m1.insFronted = 0 ∧
        (d1, m1) = resolvedDustSweep dMid mMid) ∧
      d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → (runCore c pid ms sg ix).accts k = c.accts k)

/-- Op 17 rejects any market not in `STATUS_RESOLVED`, leaving all accounts unchanged. -/
def ClaimResolvedRejectsNonResolved : Prop :=
  ∀ c pid dex mkt pfl rest sg ix,
    let ms := dex :: mkt :: pfl :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimResolved →
    m0.status ≠ STATUS_RESOLVED →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per promise) -/

def ResolveMarketTransitionsNV : Prop :=
  ∃ c pid dex mkt d0 m0 d' m',
    let ms := resolveMetas dex mkt
    let ix := opIx IxOp.resolveMarket
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    (Market.readBytes m0.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes m0.data).insFronted ≠ 0 ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧
    (Market.readBytes m'.data).resolvedNum = 3 ∧
    (Market.readBytes m'.data).resolvedDen = 5 ∧
    (Market.readBytes m'.data).insFronted = 0 ∧
    dexSolvent (Dex.readBytes d'.data)

def ResolveMarketRejectsInvalidNV : Prop :=
  ∃ cBad cGood pid dex mkt mBad mGood,
    let ms := resolveMetas dex mkt
    let ix := opIx IxOp.resolveMarket
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket ∧
    cBad.accts mkt = some mBad ∧ cGood.accts mkt = some mGood ∧
    (Market.readBytes mBad.data).status = STATUS_WINDDOWN ∧
    (Market.readBytes mBad.data).oiLong ≠ 0 ∧
    coreOk cBad pid ms [] ix = false ∧ (runCore cBad pid ms [] ix).accts = cBad.accts ∧
    coreOk cGood pid ms [] ix = true

def ClearDeadLegSettlesAndClearsNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0 p0 d' m' p',
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.clearDeadLeg
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.clearDeadLeg ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    (Market.readBytes m0.data).activeLegs = 1 ∧
    (legAt p0.data 0).side ≠ SIDE_FLAT ∧ 0 < (legAt p0.data 0).rawBasis ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    Dex.readBytes d'.data = Dex.readBytes d0.data ∧
    (Market.readBytes m'.data).activeLegs = 0 ∧
    (legAt p'.data 0).active = 0 ∧
    (legAt p'.data 0).side = SIDE_FLAT ∧
    dexSolvent (Dex.readBytes d'.data)

def ClearDeadLegRejectsResolvedNV : Prop :=
  ∃ cBad cGood pid dex mkt pfl mBad mGood,
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.clearDeadLeg
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.clearDeadLeg ∧
    cBad.accts mkt = some mBad ∧ cGood.accts mkt = some mGood ∧
    (Market.readBytes mBad.data).status = STATUS_RESOLVED ∧
    (Market.readBytes mGood.data).status = STATUS_ACTIVE ∧
    coreOk cBad pid ms [] ix = false ∧ (runCore cBad pid ms [] ix).accts = cBad.accts ∧
    coreOk cGood pid ms [] ix = true

def ClaimResolvedPayoutAndSolvencyNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0 p0 d' m' p',
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.claimResolved
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimResolved ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    (Market.readBytes m0.data).status = STATUS_RESOLVED ∧
    (legAt p0.data 0).posPnl = 4 ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    (PortfolioHeader.readBytes p'.data).capital = (PortfolioHeader.readBytes p0.data).capital + 4 ∧
    (legAt p'.data 0).active = 0 ∧
    (Market.readBytes m'.data).totalPosPnl = (Market.readBytes m0.data).totalPosPnl - 4 ∧
    (Market.readBytes m'.data).realizedPool = (Market.readBytes m0.data).realizedPool - 4 ∧
    dexSolvent (Dex.readBytes d'.data)

def ClaimResolvedRejectsNonResolvedNV : Prop :=
  ∃ cBad cGood pid dex mkt pfl mBad mGood,
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.claimResolved
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimResolved ∧
    cBad.accts mkt = some mBad ∧ cGood.accts mkt = some mGood ∧
    (Market.readBytes mBad.data).status = STATUS_ACTIVE ∧
    (Market.readBytes mGood.data).status = STATUS_RESOLVED ∧
    coreOk cBad pid ms [] ix = false ∧ (runCore cBad pid ms [] ix).accts = cBad.accts ∧
    coreOk cGood pid ms [] ix = true

/-! ### Wind-Down & Settlement Master Bundle -/

def WindDownPromises : Prop :=
  ResolveMarketTransitions ∧ ResolveMarketRejectsInvalid ∧
  ClearDeadLegSettlesAndClears ∧ ClearDeadLegRejectsResolved ∧
  ClaimResolvedPayoutAndSolvency ∧ ClaimResolvedRejectsNonResolved ∧
  ResolveMarketTransitionsNV ∧ ResolveMarketRejectsInvalidNV ∧
  ClearDeadLegSettlesAndClearsNV ∧ ClearDeadLegRejectsResolvedNV ∧
  ClaimResolvedPayoutAndSolvencyNV ∧ ClaimResolvedRejectsNonResolvedNV

end Percolator.Core.Audit
