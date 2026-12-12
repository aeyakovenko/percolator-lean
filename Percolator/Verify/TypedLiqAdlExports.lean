import Percolator.Verify.TypedCoreExactRules

/-!
# Astra W80 + W81 — user-facing liquidation / ADL exports

Clean, directly usable theorems distilled from the exact compiled rules in
`Percolator.Verify.TypedCoreExactRules`:

* **W80** `mode0_success_implies_positive_shortfall`: a successful mode-0 `handleLiquidate`
  saw a strictly positive shortfall and charged exactly `liqFeeExact`.
* **W81** `active_adl_branch_classification` and `active_adl_nonzero_sameSide_or_floor`:
  the explicit active-market ADL branch split (`WdArm` vs `ActArm` / `HealthyLeg`).
-/

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedCoreExactRules

namespace Percolator.Verify.TypedLiqAdlExports

section Exports
variable {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s →
        checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
include hSp hPF

/-- **W80.** A successful compiled `handleLiquidate` in `mode = 0` saw a strictly positive
shortfall (the victim was under-margined) and was charged exactly the deterministic
`liqFeeExact` fee on the exact close quantity. -/
theorem mode0_success_implies_positive_shortfall
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx
        curSlot mid shortfall freshCtx sSettle sFresh sPost ∧
      (mode = 0 → 0 < shortfall.toNat) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, _⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, ?_⟩
  intro hm
  rcases hExt.2.1 with h1 | h2
  · exact absurd (hm.symm.trans h1) (by decide)
  · exact h2

/-- **W81.** On a successful compiled `handleLiquidate` with `mode = 0` over an active market, the
ADL tail is exactly one of two arms: `WdArm` (market wound down, only the liquidated leg closed) or
`ActArm` (market still active, the liquidated side keeps the `ADL_MIN` healthy-leg invariant). -/
theorem active_adl_branch_classification
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8)
      (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall
        (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx
        slotIdx sFee = .ok () sPost ∧
      (mode = 0 → StackRoom sFee 128 →
        (Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
        WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∨
        ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
          ActArm side (Market.read sPost (AccountView.dataPtr mkt)))) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, rawClose, sIn, sSettle, sD4, sFresh, sFee,
    hHead, hRaw, hTail, hCls⟩ :=
    handleLiquidate_active_preserves_adl_min_or_winddown hSp hPF h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, rawClose, sIn, sSettle, sD4, sFresh, sFee,
    hHead, hRaw, hTail, ?_⟩
  intro hm hRoom hAct
  exact (hCls hm hRoom).2 hAct

/-- **W81 corollary.** Same split as `active_adl_branch_classification`, with the active arm
unfolded to its exact `HealthyLeg` field conditions: the liquidated side's leg is healthy
(`rawBasis = 0 ∧ oi = 0`, or `rawBasis > 0 ∧ oi · ADL_ONE / rawBasis ≥ ADL_MIN`), and whenever any
liquidated-side basis remains, **both** sides satisfy the invariant. -/
theorem active_adl_nonzero_sameSide_or_floor
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8)
      (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall
        (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx
        slotIdx sFee = .ok () sPost ∧
      (mode = 0 → StackRoom sFee 128 →
        (Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
        WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∨
        ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
          (if side == SIDE_LONG then
            HealthyLeg (Market.read sPost (AccountView.dataPtr mkt)).rawBasisLong
              (Market.read sPost (AccountView.dataPtr mkt)).oiLong
          else
            HealthyLeg (Market.read sPost (AccountView.dataPtr mkt)).rawBasisShort
              (Market.read sPost (AccountView.dataPtr mkt)).oiShort) ∧
          (0 < (if side == SIDE_LONG then (Market.read sPost (AccountView.dataPtr mkt)).rawBasisLong
              else (Market.read sPost (AccountView.dataPtr mkt)).rawBasisShort).toNat →
            HealthyLeg (Market.read sPost (AccountView.dataPtr mkt)).rawBasisLong
              (Market.read sPost (AccountView.dataPtr mkt)).oiLong ∧
            HealthyLeg (Market.read sPost (AccountView.dataPtr mkt)).rawBasisShort
              (Market.read sPost (AccountView.dataPtr mkt)).oiShort))) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, rawClose, sIn, sSettle, sD4, sFresh, sFee,
    hHead, hRaw, hTail, hCls⟩ :=
    handleLiquidate_active_preserves_adl_min_or_winddown hSp hPF h
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, shortfall, freshCtx, rawClose, sIn, sSettle, sD4, sFresh, sFee,
    hHead, hRaw, hTail, ?_⟩
  intro hm hRoom hAct
  rcases (hCls hm hRoom).2 hAct with hW | hA
  · exact Or.inl hW
  · exact Or.inr ⟨hA.1, hA.2⟩

end Exports

end Percolator.Verify.TypedLiqAdlExports

/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqAdlExports."
