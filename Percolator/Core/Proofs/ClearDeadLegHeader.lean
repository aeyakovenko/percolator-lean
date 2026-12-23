import Percolator.Core.Proofs.LegacyTrade

/-!
# Percolator.Core.Proofs.ClearDeadLegHeader

`handleClearDeadLeg` (Op 13) reads its header through `Impl.clearDeadLegHeaderQuery`. This file
proves it equal to the imperative guard sequence, so the handler proofs step over the guards one by one.
-/
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.Proofs.LegacyTrade
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

namespace Percolator.Core.TradeAndLiqOps

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math Percolator Percolator.Core.Kernels

private theorem magic_eq (a : AccountView) : loadU32 a.dataPtr 0 = a.readDataU32 0 := by
  simp only [loadU32, AccountView.readDataU32, AccountView.dataPtr, UInt64.add_zero]

private theorem header_eq (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (k : UInt8 → SolanaM Unit) :
    ((unroll_entry_flat [Impl.clearDeadLegHeaderQuery, LeanSVM.Verify.DslEvent.slot3]
        (Impl.clearDeadLegHeaderQuery.run
            (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot3 dex mkt pfl) ix progId) :
          SolanaM UInt8)) >>= k) =
      (do
        (ta_priv% checkDexMarketPortfolio) dex mkt pfl progId
        Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_dex (AccountView.dataPtr pfl) (AccountView.keyPtr dex) PErr.dexMismatch
        let st ← Market.get_status (AccountView.dataPtr mkt)
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
        k st) := by
  have h0 : Dex.magicOff = 0 := rfl
  have hc : (ta_priv% checkDexMarketPortfolio) dex mkt pfl progId = (do
      requireWritable dex
      requireWritable mkt
      requireWritable pfl
      checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
      checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
      checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) := rfl
  rw [hc]
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, requireWritable,
    AccountView.requireWritable,
    checkOwnedMagic, checkOwned, checkMagic, Market.require_dex,
    PortfolioHeader.require_dex, Market.get_status, requireKeyEq, bind_assoc, pure_bind, Fin.val_zero,
    Fin.val_one, Fin.val_two, h0, magic_eq]

private theorem leg_off_comm (fData slotIdx off : UInt64) :
    fData + (slotIdx * Leg.size + (PflOff.headerSize + off)) =
      legPtrAt fData slotIdx + off := by
  unfold legPtrAt slotAddr
  change fData + (slotIdx * Leg.size + (PflOff.headerSize + off)) =
    fData + PflOff.headerSize + slotIdx * Leg.size + off
  rw [UInt64.add_comm (slotIdx * Leg.size) (PflOff.headerSize + off)]
  rw [← UInt64.add_assoc, ← UInt64.add_assoc]
  rw [UInt64.add_assoc (fData + PflOff.headerSize) off (slotIdx * Leg.size)]
  rw [UInt64.add_comm off (slotIdx * Leg.size)]
  rw [← UInt64.add_assoc]

private theorem open_query_eq (mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (slotIdx : UInt64) (k : Unit → SolanaM Unit) :
    ((unroll_entry_flat [Impl.clearDeadLegOpenQuery, LeanSVM.Verify.DslEvent.slot2]
        ((Impl.clearDeadLegOpenQuery slotIdx).run
          (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 mkt pfl)
            ix progId) : SolanaM Unit)) >>= k) =
      (do
        let lp := legPtrAt pfl.dataPtr slotIdx
        Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
        let side ← Leg.get_side lp
        let rawB ← Leg.get_rawBasis lp
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
        k ()) := by
  simp only [LeanSVM.Verify.DslEvent.verifiedBody,
    Leg.require_market, Leg.get_side, Leg.get_rawBasis,
    requireKeyEq, loadU8, loadU64, bind_assoc, Fin.val_zero, Fin.val_one, leg_off_comm]

/-- Op 13 with its header written as imperative guards. -/
theorem handleClearDeadLeg_legacy (input : Ptr) : handleClearDeadLeg input =
    (do
      let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
      (ta_priv% checkDexMarketPortfolio) dex mkt pfl progId
      let dData := AccountView.dataPtr dex
      let mData := AccountView.dataPtr mkt
      let fData := AccountView.dataPtr pfl
      Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
      let st ← Market.get_status mData
      SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let mid ← Market.get_marketId mData
      let slotIdx ← findLegLoop fData mid 0
      SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
      let lp := legPtrAt fData slotIdx
      Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
      let side ← Leg.get_side lp
      let rawB ← Leg.get_rawBasis lp
      SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
      let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
      if sf > 0 then
        let n ← LeanSVM.Input.numAccounts input
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        checkAllLegsFreshLoop fData freshCtx curSlot 0 false
      Impl.clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64)
        (LeanSVM.Verify.Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 mkt pfl) ix progId)
      syncLegMargins mData fData slotIdx curSlot
      freeLegIfEmpty fData slotIdx) := by
  unfold handleClearDeadLeg
  refine congrArg (Bind.bind _) (funext fun x => ?_)
  obtain ⟨dex, mkt, pfl, ix, progId⟩ := x
  dsimp only
  rw [header_eq dex mkt pfl ix progId _]
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun _ => ?_)
  exact open_query_eq mkt pfl ix progId _ _

end Percolator.Core.TradeAndLiqOps
