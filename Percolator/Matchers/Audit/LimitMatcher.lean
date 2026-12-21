import Percolator.Matchers.Impl.Common

/-!
# Percolator.Matchers.Audit.LimitMatcher

Concise user-facing security promises directly over REAL compiled
`Percolator.LimitMatcher.dispatch` (Personal 8-slot Limit/SL/TP/Trailing/TWAP/OCO orderbook
matcher, Ops 0..5 + unknown opcode rejection), paired 1-to-1 with concrete outer-existential
(`∃`) non-vacuity witnesses (`*NV`).

Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl

/-! ### Promise L1: `InitBook` (Op 0) Co-Sign, Dex/Prog Pinning & Clean Book -/

/-- Any passing Op 0 (`InitBook`) enforces co-signing of both `ctx` and `owner`, writable
    program-owned uninitialized 896 B `ctx`, genuine `Dex` owned by `percProg`, writes
    `MAGIC_MRET`, pins `(owner, percolatorProg, dex)`, clears all 8 order slots, and leaves
    every account outside `{ctx}` untouched. -/
def LimitInitPinsOwnerDexProgAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner percProg dex rest ctx',
      ms = ctx :: owner :: percProg :: dex :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      ctx.key ∈ sg ∧ owner.key ∈ sg ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧
      (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat ∧ c0.ret.magic = 0 ∧
      (c.acctOrEmpty dex.key).owner = percProg.key ∧
      (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat ∧ d0.magic = MAGIC_DEX ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      let c' := readLimitBook ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.ret.status = 0 ∧ c'.owner = owner.key ∧
      c'.percolatorProg = percProg.key ∧ c'.dex = dex.key ∧ c'.paused = 0 ∧
      (∀ i, i < MAX_ORDERS.toNat → (readOrderSlot ctx'.data i).active = 0) ∧
      (∀ k, k ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise L2: `PlaceOrder` (Op 1) Owner Auth, Bounds, Unlatched Flags & Frame -/

/-- Any passing Op 1 (`PlaceOrder`) enforces `owner` signature matching pinned `ctx.owner`,
    valid slot (`< 8`), valid order type (`≤ 4`), positive `marketId`/`remainingQty`, bounded
    `limitPrice ≤ MAX_PRICE`, writes slot `slotIdx` active with internal `triggered` bit
    cleared (`flags &&& OrdFlag.triggered = 0`), preserves immutable book headers, and leaves
    every account outside `{ctx}` untouched. -/
def LimitPlaceOrderAuthValidationAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let slotIdx := (byteArrayRead ix 1).toNat
      let otype := byteArrayRead ix 2
      let mid := byteArrayReadU64 ix 6
      let limP := byteArrayReadU64 ix 14
      let remQ := byteArrayReadU64 ix 30
      owner.key ∈ sg ∧ owner.key = c0.owner ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧ c0.ret.magic = MAGIC_MRET ∧
      54 ≤ ix.size ∧ slotIdx < MAX_ORDERS.toNat ∧ otype ≤ OrdType.twap ∧
      0 < mid ∧ 0 < remQ ∧ limP ≤ MAX_PRICE ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      let c' := readLimitBook ctx'.data
      let s' := readOrderSlot ctx'.data slotIdx
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      s'.active = 1 ∧ s'.orderType = otype ∧ (s'.flags &&& OrdFlag.triggered) = 0 ∧
      s'.marketId = mid ∧ s'.limitPrice = limP ∧ s'.remainingQty = remQ ∧
      (∀ k, k ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise L3: `FillOrders` (Op 2) Caller Auth, Taker Limit/Fill Bounds, Return & Frame -/

/-- Per-leg security guarantee on a passing `FillOrders` (Op 2) leg `j`: valid mode, positive
    bounded execution price, positive fill capped by `maxQty`, and strict respect for taker's
    `takerLim` when non-zero. -/
def LimitFillLegBound (ctx'Data ix : ByteArray) (j : Nat) : Prop :=
  let o := 32 + j * 48
  let mode := byteArrayRead ix o
  let side := byteArrayRead ix (o + 1)
  let maxQty := byteArrayReadU64 ix (o + 16)
  let takerLim := byteArrayReadU64 ix (o + 24)
  let markP := byteArrayReadU64 ix (o + 32)
  let execP := readQuotePrice ctx'Data j
  let fillQ := readQuoteQty ctx'Data j
  let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
  0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
  (takerLim ≠ 0 →
    (takerIsBuying = true → execP ≤ takerLim) ∧
    (takerIsBuying = false → takerLim ≤ execP))

/-- Any passing Op 2 (`FillOrders`) enforces unpaused `ctx`, full `lpPfl` ownership/DEX/binding
    authentication, canonical `Sysvar1nstructions` key (`sysvarIx.key = sysvarIxPubkey`),
    exact `MatcherReturn` header `(MAGIC_MRET, 0, reqSeq)`, `LimitFillLegBound` on every leg
    `j < k`, immutable book headers, and non-interference outside `{ctx}`. -/
def LimitFillCallerAuthReturnAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx sysvarIx lpPfl rest ctx',
      ms = ctx :: sysvarIx :: lpPfl :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
      let k := (byteArrayRead ix 1).toNat
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ c0.paused = 0 ∧
      (c.acctOrEmpty lpPfl.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat ∧
      p0.magic = MAGIC_PORTFOLIO ∧ p0.dex = c0.dex ∧
      p0.owner = c0.owner ∧ p0.matcherCtx = ctx.key ∧
      sysvarIx.key = sysvarIxPubkey ∧
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ ix.size ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      let c' := readLimitBook ctx'.data
      c'.ret = ⟨MAGIC_MRET, 0, byteArrayReadU64 ix 24⟩ ∧
      (∀ j, j < k → LimitFillLegBound ctx'.data ix j) ∧
      c'.owner = c0.owner ∧ c'.percolatorProg = c0.percolatorProg ∧
      c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L4: `CancelOrder` & `CancelAll` (Ops 3 & 4) Owner Auth, Slot Clear & Frame -/

/-- Any passing Op 3 (`CancelOrder`) or Op 4 (`CancelAll`) enforces `owner` signature matching
    pinned `ctx.owner`, deactivates the target slot (Op 3) or all 8 slots (Op 4), preserves
    immutable book headers, and leaves every account outside `{ctx}` untouched. -/
def LimitCancelAuthClearsAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → (byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      owner.key ∈ sg ∧ owner.key = c0.owner ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧ c0.ret.magic = MAGIC_MRET ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      let c' := readLimitBook ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (byteArrayRead ix 0 = 3 →
        2 ≤ ix.size ∧ (byteArrayRead ix 1).toNat < MAX_ORDERS.toNat ∧
        (readOrderSlot ctx'.data (byteArrayRead ix 1).toNat).active = 0) ∧
      (byteArrayRead ix 0 = 4 →
        ∀ i, i < MAX_ORDERS.toNat → (readOrderSlot ctx'.data i).active = 0) ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L5: `CrankTrailing` (Op 5) Fresh Active Market & Monotone Watermark -/

/-- Any passing Op 5 (`CrankTrailing`) verifies a genuine ACTIVE fresh `Market` on `ctx.dex`,
    an unlatched active trailing-stop slot on the same `marketId`, monotone watermark
    inequalities (`≤` for Buy, `≥` for Sell vs prior watermark and `markPrice`), preserves all
    other slots and immutable book headers, and leaves every account outside `{ctx}` untouched. -/
def LimitCrankTrailingMonotoneAndFresh : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx mkt rest ctx',
      ms = ctx :: mkt :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let slotIdx := (byteArrayRead ix 1).toNat
      let o0 := readOrderSlot (c.acctOrEmpty ctx.key).data slotIdx
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ 2 ≤ ix.size ∧ slotIdx < MAX_ORDERS.toNat ∧
      (c.acctOrEmpty mkt.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      m0.magic = MAGIC_MARKET ∧ m0.dex = c0.dex ∧ m0.status = STATUS_ACTIVE ∧
      m0.lastOracleSlot ≤ c.slot ∧ c.slot - m0.lastOracleSlot ≤ m0.maxStaleness ∧
      o0.active ≠ 0 ∧ o0.orderType = OrdType.trailingStop ∧
      o0.marketId = m0.marketId ∧ (o0.flags &&& OrdFlag.triggered) = 0 ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      let c' := readLimitBook ctx'.data
      let o' := readOrderSlot ctx'.data slotIdx
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (if o0.makerIsBuy ≠ 0 then
         o'.triggerPrice ≤ o0.triggerPrice ∧ o'.triggerPrice ≤ m0.markPrice
       else
         o0.triggerPrice ≤ o'.triggerPrice ∧ m0.markPrice ≤ o'.triggerPrice) ∧
      (∀ j, j < MAX_ORDERS.toNat → j ≠ slotIdx →
        readOrderSlot ctx'.data j = readOrderSlot (c.acctOrEmpty ctx.key).data j) ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L6: Rejection on Missing Auth, Paused/Bad Sysvar, Inactive Market, or Unknown Op -/

def LimitRejectsBadAuthOrPausedOrUnknown : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → 0 < ix.size →
    ((byteArrayRead ix 0 = 0 ∧ ∀ ctx owner rest, ms = ctx :: owner :: rest →
        ctx.key ∉ sg ∨ owner.key ∉ sg) ∨
     ((byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) ∧
        ∀ ctx owner rest, ms = ctx :: owner :: rest →
          owner.key ∉ sg ∨ owner.key ≠ (readLimitBook (c.acctOrEmpty ctx.key).data).owner) ∨
     (byteArrayRead ix 0 = 2 ∧ ∀ ctx sysvarIx lpPfl rest, ms = ctx :: sysvarIx :: lpPfl :: rest →
        (readLimitBook (c.acctOrEmpty ctx.key).data).paused ≠ 0 ∨
        sysvarIx.key ≠ sysvarIxPubkey) ∨
     (byteArrayRead ix 0 = 5 ∧ ∀ ctx mkt rest, ms = ctx :: mkt :: rest →
        (Market.readBytes (c.acctOrEmpty mkt.key).data).status ≠ STATUS_ACTIVE) ∨
     6 ≤ (byteArrayRead ix 0).toNat) →
    limitMatcherOk c pid ms sg ix = false ∧ (runLimitMatcher c pid ms sg ix).accts = c.accts

/-! ### Paired 1-to-1 Non-Vacuity Witnesses (`*NV`) -/

def LimitInitPinsOwnerDexProgAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ limitMatcherOk c pid ms sg ix = true

def LimitPlaceOrderAuthValidationAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ limitMatcherOk c pid ms sg ix = true

def LimitFillCallerAuthReturnAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ limitMatcherOk c pid ms sg ix = true

def LimitCancelAuthClearsAndFrameNV : Prop :=
  ∃ c pid ms sg ix3 ix4,
    AgaveTxBounds c ms sg ix3 ∧ Live c ms ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = 3 ∧ limitMatcherOk c pid ms sg ix3 = true ∧
    AgaveTxBounds c ms sg ix4 ∧
    0 < ix4.size ∧ byteArrayRead ix4 0 = 4 ∧ limitMatcherOk c pid ms sg ix4 = true

def LimitCrankTrailingMonotoneAndFreshNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧ limitMatcherOk c pid ms sg ix = true

def LimitRejectsBadAuthOrPausedOrUnknownNV : Prop :=
  ∃ c pid ctx owner rest sg ixBad ixGood,
    let ms := ctx :: owner :: rest
    AgaveTxBounds c ms sg ixGood ∧ AgaveTxBounds c ms [] ixBad ∧
    0 < ixGood.size ∧ byteArrayRead ixGood 0 = 3 ∧
    0 < ixBad.size ∧ byteArrayRead ixBad 0 = 3 ∧
    limitMatcherOk c pid ms sg ixGood = true ∧
    limitMatcherOk c pid ms [] ixBad = false ∧
    (runLimitMatcher c pid ms [] ixBad).accts = c.accts

/-- Master bundle for `Percolator.LimitMatcher` (6 universal promises + 6 paired `*NV` witnesses). -/
def LimitMatcherPromises : Prop :=
  LimitInitPinsOwnerDexProgAndFrame ∧ LimitInitPinsOwnerDexProgAndFrameNV ∧
  LimitPlaceOrderAuthValidationAndFrame ∧ LimitPlaceOrderAuthValidationAndFrameNV ∧
  LimitFillCallerAuthReturnAndFrame ∧ LimitFillCallerAuthReturnAndFrameNV ∧
  LimitCancelAuthClearsAndFrame ∧ LimitCancelAuthClearsAndFrameNV ∧
  LimitCrankTrailingMonotoneAndFresh ∧ LimitCrankTrailingMonotoneAndFreshNV ∧
  LimitRejectsBadAuthOrPausedOrUnknown ∧ LimitRejectsBadAuthOrPausedOrUnknownNV

end Percolator.Matchers.Audit
