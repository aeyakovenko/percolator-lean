import LeanSVM.Math
import Percolator.Layout

/-!
# Percolator.Matchers.Impl.LimitMatcherBase

Layout constants, instructions-sysvar caller authentication, OCO slot clearing and the
order-fill kernels of `Percolator.LimitMatcher`. Every name stays in namespace
`Percolator.LimitMatcher`.
-/

namespace Percolator.LimitMatcher

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

namespace LErr
  def paused         : UInt64 := 300
  def noMatchingOrd  : UInt64 := 301
  def wrongCaller    : UInt64 := 302
  def badSysvar      : UInt64 := 303
  def badSlot        : UInt64 := 304
  def badOrderType   : UInt64 := 305
  def badMarket      : UInt64 := 306
end LErr

/-- Canonical `Sysvar1nstructions1111111111111111111111111` pubkey in 4 little-endian `UInt64` words. -/
def SYSVAR_IX_W0 : UInt64 := 0x66d17b1817d5a706
def SYSVAR_IX_W1 : UInt64 := 0xc0c2fd5504d4da35
def SYSVAR_IX_W2 : UInt64 := 0xa57556218fc624c1
def SYSVAR_IX_W3 : UInt64 := 0x000000085fcbbadb

def MAX_ORDERS : UInt64 := 8
def OCO_NONE   : UInt8  := 0xFF

/-! Order Types (`OrdType`) and Execution Flags (`OrdFlag`) -/
namespace OrdType
  def limit        : UInt8 := 0 -- GTC / GTD Limit (with optional ALO, FOK, Reduce-Only, Price-Improve)
  def stopLoss     : UInt8 := 1 -- Stop-Loss Market (`limitPrice == 0`) or Stop-Loss Limit (`limitPrice > 0`)
  def takeProfit   : UInt8 := 2 -- Take-Profit Market (`limitPrice == 0`) or Take-Profit Limit (`limitPrice > 0`)
  def trailingStop : UInt8 := 3 -- Trailing Stop (`triggerPrice = watermark`, `paramA = trailBps`)
  def twap         : UInt8 := 4 -- TWAP Slicer (`triggerPrice = sliceQty`, `paramA = intervalSlots`)
end OrdType

namespace OrdFlag
  def postOnly     : UInt8 := 1 -- bit 0: ALO / Maker-Only (must not cross `markPrice`)
  def fillOrKill   : UInt8 := 2 -- bit 1: FOK (must fill 100% of remaining/slice qty)
  def reduceOnly   : UInt8 := 4  -- bit 2: Reduce-Only (`mode == 1` only)
  def priceImprove : UInt8 := 8  -- bit 3: Improve limit fill price to `markPrice` when favorable
  def pauseOnRamp  : UInt8 := 16 -- bit 4: Auto-skip resting order while market is in outage catch-up ramp
  def triggered    : UInt8 := 32 -- bit 5: internal latch set after first partial fill of SL/TP/Trailing
                                 -- (fresh-book immutable deployment model: upgrade authority burned,
                                 -- so every resting slot originates from `handlePlaceOrder` with bit 5 = 0)
end OrdFlag

/-! Zero-copy Multi-Order Limit Book Context (`896` bytes, 8-byte aligned):
    - `[0..16)`    standard `MatcherReturn` header (`magic="MRET"`, `status`, `seq`)
    - `[16..144)`  8 × 16B `(execPrice:u64, fillQty:u64)` quote return slots (`k ∈ [1..8]`)
    - `[144..176)` `owner: Pubkey` (EOA who owns/places/cancels orders)
    - `[176..208)` `percolatorProg: Pubkey` (IMMUTABLE pinned `Percolator` program ID)
    - `[208..240)` `dex: Pubkey` (IMMUTABLE pinned `Percolator` `Dex` — blocks cross-DEX market spoofing!)
    - `[240..241)` `paused: u8`
    - `[256..896)` 8 × 80B `OrderSlot` records -/
namespace BookOff
  def size           : UInt64 := 896
  def magic          : UInt64 := 0
  def status         : UInt64 := 4
  def seq            : UInt64 := 8
  def quotesBase     : UInt64 := 16
  def owner          : UInt64 := 144
  def percolatorProg : UInt64 := 176
  def dex            : UInt64 := 208
  def paused         : UInt64 := 240
  def ordersBase     : UInt64 := 256
  def orderStride    : UInt64 := 80
end BookOff

namespace OrdOff
  def active       : UInt64 := 0  -- u8 (0 = empty, 1 = active)
  def orderType    : UInt64 := 1  -- u8 (`OrdType.*`)
  def makerIsBuy   : UInt64 := 2  -- u8 (1 = Buy, 0 = Sell)
  def flags        : UInt64 := 3  -- u8 (`OrdFlag.*` bitmask)
  def ocoLink      : UInt64 := 4  -- u8 (`0..7` linked OCO slot, `0xFF` = none)
  def marketId     : UInt64 := 8  -- u64
  def limitPrice   : UInt64 := 16 -- u64 (E6, 0 = market fill for SL/TP/Trailing/TWAP)
  def triggerPrice : UInt64 := 24 -- u64 (SL/TP trigger, Trailing watermark, TWAP sliceQty)
  def remainingQty : UInt64 := 32 -- u64 (decremented atomically on fill)
  def expirySlot   : UInt64 := 40 -- u64 (0 = GTC, else `curSlot <= expirySlot`)
  def paramA       : UInt64 := 48 -- u64 (Trailing trailBps, TWAP intervalSlots, SL/TP slippageBps)
  def lastFillSlot : UInt64 := 56 -- u64 (TWAP last fill slot)
end OrdOff

@[inline] def orderPtrAt (d slot : Ptr) : Ptr :=
  d + BookOff.ordersBase + slot * BookOff.orderStride

/-- Wrap-free `UInt64` TWAP cooldown gate: returns `true` iff this is the first fill (`lastSl == 0`)
    or `curSlot ≥ lastSl` and `curSlot - lastSl ≥ interval` (100% immune to `lastSl + interval` `u64` wraparound!). -/
@[inline] def twapReadyU64 (curSlot lastSl interval : UInt64) : Bool :=
  lastSl == 0 || (curSlot >= lastSl && (curSlot - lastSl) >= interval)

/-! ### Runtime Helpers & Instructions-Sysvar Caller Authentication -/

/-- Verify `sysvarAcc` is the canonical Solana `Sysvar1nstructions` account and that the
    currently executing top-level instruction is `Percolator::TradeWithMatcher` (`op == 23`)
    targeting this exact `dex` at account index `0`, this exact `lpPfl` at account index `3`,
    AND this exact `ctx` at account index `5`! -/
@[noinline] def checkCallerIsPercolatorTradeWithMatcher
    (ctx sysvarAcc lpPfl : AccountView) (percolatorProgPtr dexPtr : Ptr) : SolanaM Unit := do
  let sk := AccountView.keyPtr sysvarAcc
  let w0 ← loadU64 sk 0
  let w1 ← loadU64 sk 8
  let w2 ← loadU64 sk 16
  let w3 ← loadU64 sk 24
  SolanaM.require (w0 == SYSVAR_IX_W0 && w1 == SYSVAR_IX_W1 &&
                   w2 == SYSVAR_IX_W2 && w3 == SYSVAR_IX_W3) LErr.badSysvar
  let sysLen ← AccountView.dataLen sysvarAcc
  SolanaM.require (sysLen >= 6) LErr.badSysvar
  let sysData := AccountView.dataPtr sysvarAcc
  let numIxs := (← loadU16 sysData 0).toUInt64
  let curIdx := (← loadU16 sysData (sysLen - 2)).toUInt64
  SolanaM.require (curIdx < numIxs && 2 + curIdx * 2 + 2 <= sysLen) LErr.badSysvar
  let ixStart := (← loadU16 sysData (2 + curIdx * 2)).toUInt64
  SolanaM.require (ixStart + 2 <= sysLen) LErr.badSysvar
  let p := sysData + ixStart
  let numAccs := (← loadU16 p 0).toUInt64
  SolanaM.require (numAccs >= 8 && numAccs <= 64) LErr.wrongCaller
  let accBytes := numAccs * 33
  SolanaM.require (ixStart + 37 + accBytes <= sysLen) LErr.badSysvar
  -- Account 0 is `dex` (`p + 3`), account 3 is `lpPfl` (`p + 102`), account 5 is `matcherCtx` (`p + 168`)!
  SolanaM.require (← pubkeyEq (p + 3)   dexPtr)                   LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 102) (AccountView.keyPtr lpPfl)) LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 168) (AccountView.keyPtr ctx)) LErr.wrongCaller
  SolanaM.require (← pubkeyEq (p + 2 + accBytes) percolatorProgPtr) LErr.wrongCaller
  let topDataLen := (← loadU16 p (34 + accBytes)).toUInt64
  SolanaM.require (topDataLen >= 20) LErr.wrongCaller
  let topOp ← loadU8 p (36 + accBytes)
  SolanaM.require (topOp == IxOp.tradeWithMatcher) LErr.wrongCaller

/-- Clear all 80 bytes (10 words) of order slot `slotIdx`, atomically unlinking any reciprocal
    OCO partner back-link so no dangling one-way OCO link can ever survive cancellation or replacement! -/
def clearOrderSlot (d slotIdx : Ptr) : SolanaM Unit := do
  let op := orderPtrAt d slotIdx
  if (← loadU8 op OrdOff.active) != 0 then
    let oco8 ← loadU8 op OrdOff.ocoLink
    let ocoSlot := oco8.toUInt64
    if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
      let pPtr := orderPtrAt d ocoSlot
      if (← loadU8 pPtr OrdOff.active) != 0 && (← loadU8 pPtr OrdOff.ocoLink).toUInt64 == slotIdx then
        storeU8 pPtr OrdOff.ocoLink OCO_NONE
  zeroWords op 0 (BookOff.orderStride >>> 3)

/-- Cancel all 8 slots cleanly. -/
def clearAllOrdersLoop (d : Ptr) (i : UInt64) : SolanaM Unit := do
  if h : i < MAX_ORDERS then
    clearOrderSlot d i
    clearAllOrdersLoop d (i + 1)
  else
    return ()
termination_by (MAX_ORDERS.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < MAX_ORDERS.toNat := UInt64.lt_iff_toNat_lt.mp h
  have h8 : MAX_ORDERS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Compute market-trigger execution price with optional `slippageBps` (clamped by `maxMoveDelta`)
    and optional `limitPrice` worst-price cap (`0` = pure market execution).
    Returns `0` if `markP` blew past `limitPrice` outside `maxMoveDelta` (ineligible). -/
@[noinline] def computeTriggerExecPrice
    (makerIsBuy : Bool) (markP maxMoveDelta limitP slippageBps : UInt64) : SolanaM UInt64 := do
  let slipRaw ← if slippageBps > 0 then mulDiv64 markP slippageBps BPS_DEN else pure 0
  let slip := if slipRaw < maxMoveDelta then slipRaw else maxMoveDelta
  let rawExec ← if makerIsBuy then
      checkedAdd64 markP slip
    else
      pure (if markP > slip then markP - slip else 1)
  if limitP == 0 then
    return rawExec
  else if makerIsBuy then
    -- Maker buys: willing to pay AT MOST `limitP`
    if rawExec <= limitP then return rawExec
    else if markP <= limitP then return limitP
    else return 0
  else
    -- Maker sells: willing to receive AT LEAST `limitP`
    if rawExec >= limitP then return rawExec
    else if markP >= limitP then return limitP
    else return 0

/-- Try matching a single order slot `slotIdx` against offer
    `(mode, takerIsLong, mid, maxQty, takerLim, markP, maxMove)`
    at `curSlot`. On match, writes `(execPrice, fillQty)` directly into `d + qOff` / `d + qOff + 8`
    (mutating `remainingQty`, `lastFillSlot`, and linked `ocoLink` atomically) and returns `true`,
    returns `false` if ineligible. -/
@[noinline] def tryFillOrderSlot
    (d oPtr : Ptr) (qOff slotIdx curSlot : UInt64) : SolanaM Bool := do
  let op := orderPtrAt d slotIdx
  if (← loadU8 op OrdOff.active) == 0 then return false
  let mid ← loadU64 oPtr 8
  if (← loadU64 op OrdOff.marketId) != mid then return false
  let rem ← loadU64 op OrdOff.remainingQty
  if rem == 0 then return false
  let expiry ← loadU64 op OrdOff.expirySlot
  if expiry != 0 && curSlot > expiry then return false

  let mode        ← loadU8  oPtr 0
  let takerIsLong ← loadU8  oPtr 1
  let maxQty      ← loadU64 oPtr 16
  let takerLim    ← loadU64 oPtr 24
  let markP       ← loadU64 oPtr 32
  let maxMove     ← loadU64 oPtr 40

  let takerIsBuying : Bool := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
  let makerIsBuy    : Bool := (← loadU8 op OrdOff.makerIsBuy) != 0
  if makerIsBuy == takerIsBuying then return false

  let flags ← loadU8 op OrdOff.flags
  let isPostOnly     : Bool := (flags &&& OrdFlag.postOnly) != 0
  let isFok          : Bool := (flags &&& OrdFlag.fillOrKill) != 0
  let isReduceOnly   : Bool := (flags &&& OrdFlag.reduceOnly) != 0
  let isPriceImprove : Bool := (flags &&& OrdFlag.priceImprove) != 0
  let isTriggered    : Bool := (flags &&& OrdFlag.triggered) != 0

  if isReduceOnly && mode != 1 then return false
  if (flags &&& OrdFlag.pauseOnRamp) != 0 && ((← loadU8 oPtr 2) &&& 3) != 0 then return false

  let otype   ← loadU8  op OrdOff.orderType
  let limitP  ← loadU64 op OrdOff.limitPrice
  let trigP   ← loadU64 op OrdOff.triggerPrice
  let paramA  ← loadU64 op OrdOff.paramA
  let maxDelta ← mulDiv64 markP maxMove BPS_DEN

  -- ALO (Post-Only): maker price must rest strictly on the passive side of `markP`!
  if isPostOnly then
    if limitP == 0 then return false
    if makerIsBuy && limitP > markP then return false
    if !makerIsBuy && limitP < markP then return false

  let mut execP : UInt64 := 0
  let mut capQty : UInt64 := rem

  if otype == OrdType.limit then
    if limitP == 0 then return false
    execP :=
      if isPriceImprove then
        if makerIsBuy then (if markP < limitP then markP else limitP)
        else (if markP > limitP then markP else limitP)
      else limitP
  else if otype == OrdType.stopLoss then
    -- SL: Buy stops trigger on markP >= trigP, Sell stops trigger on markP <= trigP
    let fired := if makerIsBuy then markP >= trigP else markP <= trigP
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP paramA
  else if otype == OrdType.takeProfit then
    -- TP: Buy TP triggers on markP <= trigP, Sell TP triggers on markP >= trigP
    let fired := if makerIsBuy then markP <= trigP else markP >= trigP
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP paramA
  else if otype == OrdType.trailingStop then
    -- Trailing Stop: watermark = trigP, trailBps = paramA
    if trigP == 0 || paramA == 0 then return false
    let trailDelta ← mulDiv64Ceil trigP paramA BPS_DEN
    let fired :=
      if makerIsBuy then markP >= trigP + trailDelta
      else (trigP > trailDelta && markP <= trigP - trailDelta)
    if !isTriggered && !fired then return false
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP 0
  else if otype == OrdType.twap then
    -- TWAP Slicer: sliceQty = trigP, intervalSlots = paramA (wrap-free `twapReadyU64`!)
    if trigP == 0 then return false
    let lastSl ← loadU64 op OrdOff.lastFillSlot
    if !twapReadyU64 curSlot lastSl paramA then return false
    capQty := if trigP < rem then trigP else rem
    execP ← computeTriggerExecPrice makerIsBuy markP maxDelta limitP 0
  else
    return false

  if execP == 0 || execP > MAX_PRICE then return false
  -- Allow wide real-price closes on `mode == 1` / `mode == 4` when taker supplies an explicit `takerLim != 0`
  -- (matching core `applyExecSpread` unclamped `mode = 1` closes during outage catch-up ramps!),
  -- otherwise enforce `maxMoveBps` clamp so unprotected `limitPrice == 0` orders stay within mark ± maxMove!
  let diff := if execP >= markP then execP - markP else markP - execP
  let allowWide := (mode == 1 || mode == 4) && takerLim != 0
  if !allowWide && diff > maxDelta then return false
  -- Respect taker's `limitPrice` if specified (`!= 0`)
  if takerLim != 0 then
    if takerIsBuying && execP > takerLim then return false
    if !takerIsBuying && execP < takerLim then return false

  -- FOK check: must fill 100% of `capQty` (`rem` for normal/SL/TP/Trail, `min sliceQty rem` for TWAP)
  if isFok && maxQty < capQty then return false
  let fillQty := if maxQty < capQty then maxQty else capQty
  if fillQty == 0 then return false

  -- Commit atomic fill: decrement `remainingQty`, deactivate if 0, update TWAP `lastFillSlot`
  let rem' := rem - fillQty
  -- Latch: first partial fill of SL/TP/Trailing keeps the remainder eligible even if the mark retraces.
  if rem' > 0 && !isTriggered &&
      (otype == OrdType.stopLoss || otype == OrdType.takeProfit || otype == OrdType.trailingStop) then
    storeU8 op OrdOff.flags (flags ||| OrdFlag.triggered)
  let oco8 ← loadU8 op OrdOff.ocoLink
  storeU64 op OrdOff.remainingQty rem'
  if rem' == 0 then
    storeU8 op OrdOff.active 0
    storeU8 op OrdOff.ocoLink OCO_NONE
  if otype == OrdType.twap then
    storeU64 op OrdOff.lastFillSlot curSlot

  -- Atomic OCO partner sync (`ocoLink ∈ 0..7`, `!= slotIdx`, same `marketId`):
  -- Clears BOTH sides' `ocoLink` symmetrically whenever either side deactivates (`rem' == 0`
  -- or `ocoRem' == 0`) so no dangling OCO link can ever cancel an unrelated future order!
  let ocoSlot := oco8.toUInt64
  if ocoSlot < MAX_ORDERS && ocoSlot != slotIdx then
    let ocoPtr := orderPtrAt d ocoSlot
    if (← loadU8 ocoPtr OrdOff.active) != 0 && (← loadU64 ocoPtr OrdOff.marketId) == mid then
      let ocoRem ← loadU64 ocoPtr OrdOff.remainingQty
      let ocoDec := if fillQty < ocoRem then fillQty else ocoRem
      let ocoRem' := ocoRem - ocoDec
      storeU64 ocoPtr OrdOff.remainingQty ocoRem'
      if ocoRem' == 0 then
        storeU8 ocoPtr OrdOff.active 0
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE
        storeU8 op     OrdOff.ocoLink OCO_NONE
      else if rem' == 0 then
        storeU8 ocoPtr OrdOff.ocoLink OCO_NONE

  storeU64 d qOff       execP
  storeU64 d (qOff + 8) fillQty
  return true

/-- Scan all 8 order slots to match offer `oPtr` into `d + qOff`, fails with `LErr.noMatchingOrd` if none eligible. -/
def scanAndFillSlotLoop (d oPtr : Ptr) (qOff curSlot slotIdx : UInt64) : SolanaM Unit := do
  if _h : slotIdx < MAX_ORDERS then
    let matched ← tryFillOrderSlot d oPtr qOff slotIdx curSlot
    if matched then
      return ()
    else
      scanAndFillSlotLoop d oPtr qOff curSlot (slotIdx + 1)
  else
    SolanaM.fail LErr.noMatchingOrd
termination_by (MAX_ORDERS.toNat - slotIdx.toNat)
decreasing_by
  have hlt : slotIdx.toNat < MAX_ORDERS.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h8 : MAX_ORDERS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (slotIdx + 1).toNat = slotIdx.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Fill all `k ∈ [1..8]` offers in one `TradeWithMatcher` CPI call, writing `(execPrice_i, fillQty_i)`
    into `BookOff.quotesBase + i * 16`. -/
def fillBatchOffersLoop (d ixPtr : Ptr) (curSlot i k : UInt64) : SolanaM Unit := do
  if _h : i < k then
    let oPtr := ixPtr + 32 + i * 48
    let mode   ← loadU8  oPtr 0
    let maxQty ← loadU64 oPtr 16
    let markP  ← loadU64 oPtr 32
    SolanaM.require ((mode == 0 || mode == 1 || mode == 4) && maxQty > 0 && markP > 0) PErr.invalidParams
    let qOff := BookOff.quotesBase + i * 16
    scanAndFillSlotLoop d oPtr qOff curSlot 0
    fillBatchOffersLoop d ixPtr curSlot (i + 1) k
  else
    return ()
termination_by (k.toNat - i.toNat)
decreasing_by
  have hlt : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    have hk := k.toNat_lt
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

end Percolator.LimitMatcher
