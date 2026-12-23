/-
  Percolator.Core.TradeAndLiqOps
  Deployed entry points of three opcodes, called by `Percolator.Core.Dispatch`:
    - `handleLiquidate` (Op 12), a wrapper of `Impl.handleLiquidateDsl`
    - `handleClearDeadLeg` (Op 13)
    - `handleClaimResolved` (Op 17)

  Op 10 and Op 11 are `Impl.handleRefreshLegDsl` and `Impl.handleTradeDsl` (`Impl/TradeDsl.lean`).
  Op 23 is `Impl.tradeWithMatcherEntry` (`Impl/TradeMatcherDsl.lean`).
-/
import LeanSVM.Verify.TypedTrail
import Percolator.TypedAccounts
import Percolator.Core.Kernels
import Percolator.Core.Impl.LiquidateDsl
import Percolator.Core.Impl.AdminOpsDsl

namespace Percolator.Core.TradeAndLiqOps

open LeanSVM hiding getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify (checkOwnedMagic isNonDupAcc)
open Percolator
open Kernels

/-- Slot order and aliases of Op 13. The handler validates the account attributes itself, in ABI
    order, so that instruction, signature and state errors keep their precedence. -/
svm_accounts DexMarketPortfolioAccs (dupErr := PErr.aliasedAccounts) where
  | dex : readOnly
  | mkt : readOnly
  | pfl : readOnly

/-! ### Op 12 (`Liquidate`) & Op 13 (`ClearDeadLeg`) -/

/-- Fair, transparent $O(1)$ liquidation supporting:
    - Partial OR full liquidation (`reqQty = 0` → full leg; `reqQty > 0` → partial `min(reqQty, rawB)`),
    - Flat capped fee (`min(maxFee, freeCap + legLock)`, inside target leg's firewall, `0` on bankruptcy),
    - `mode = 1`: Transparent Percolator Vault / counterparty position takeover (9 accs, **ZERO ADL!**),
    - `mode = 0`: Bad-debt `buffer` charge (in settle) + proportional OI-reduction & ADL/wind-down (`0` `I_m` draw). -/
def handleLiquidate (input : Ptr) : SolanaM Unit :=
  Impl.handleLiquidateDsl input

def handleClearDeadLeg (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
  let st ← unroll_entry_flat [Impl.clearDeadLegHeaderQuery, LeanSVM.Verify.DslEvent.slot3]
    (Impl.clearDeadLegHeaderQuery.run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot3 dex mkt pfl) ix progId) :
      SolanaM UInt8)
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  let curSlot ← getClockSlot
  let mid ← Market.get_marketId mData
  let slotIdx ← findLegLoop fData mid 0
  SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
  unroll_entry_flat [Impl.clearDeadLegOpenQuery, LeanSVM.Verify.DslEvent.slot2]
    ((Impl.clearDeadLegOpenQuery slotIdx).run
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 mkt pfl) ix progId) :
      SolanaM Unit)
  let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
  if sf > 0 then
    let n ← numAccounts input
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let tc := if n > 3 then n - 3 else 0
    let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0  progId
    storeU64 freshCtx 8  mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 ts
    storeU64 freshCtx 32 tc
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false

  unroll_branch
    [Impl.clearDeadLegCloseHandler, Impl.clearCloseCompute, Impl.matchLegAt2, Impl.findLegIdx2,
      LeanSVM.Verify.DslLoop.findMapList, LeanSVM.Verify.DslLoop.queryFail,
      LeanSVM.Verify.Query.branch,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.run,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv,
      LeanSVM.Verify.DslMultiWrite.UpdateNEv.run,
      LeanSVM.Verify.DslMultiWrite.wordStoresN]
    (Impl.clearDeadLegCloseHandler.run (pure st.toUInt64)
      (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 mkt pfl) ix progId))
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx

/-! ### Op 17 (`ClaimResolved`): Settle Resolved Market PnL into Portfolio Capital -/

def handleClaimResolved (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, pfl, ix, progId) ← LeanSVM.Verify.unpack3 input PErr.aliasedAccounts
  unroll_branch
    [Impl.claimPayoutHandler, Impl.claimCompute, Impl.adminDexSpec, Impl.marketSpec,
      Impl.portfolioSpec, Impl.matchLegAt, Impl.findLegIdx3,
      LeanSVM.Verify.DslLoop.findMapList, LeanSVM.Verify.DslLoop.queryFail,
      LeanSVM.Verify.Query.branch,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.run,
      LeanSVM.Verify.DslMultiWrite.VerifiedHandlerNEv.toUpdateNEv,
      LeanSVM.Verify.DslMultiWrite.UpdateNEv.run,
      LeanSVM.Verify.DslMultiWrite.wordStoresN]
    (Impl.claimPayoutHandler.run (pure 0)
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot3 dex mkt pfl) ix progId))
  let mid ← Market.get_marketId (AccountView.dataPtr mkt)
  let slotIdx ← findLegLoop (AccountView.dataPtr pfl) mid 0
  freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
  sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)

end Percolator.Core.TradeAndLiqOps
