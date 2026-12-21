/-
  Percolator.Verify.PromiseCoreBackwardSafety
  Three backward safety facts about the compiled Core handlers (`#200` items 3, 4 and 7), each consuming a run.
  1. Mode-4 `handleTrade` (`#159`, not Op 23): after netting, a residual that is OPENED passes IM on both
     portfolios, and a hand-off that uses up the rest passes IM on its receiver. Both are read at `post`.
  2. Liquidation no-loop (`#137`, `#161`): a second `handleLiquidate` on a state carrying the post-state summary
     `SettledHealthy` fails. The summary is a HYPOTHESIS about that state. It is not derived from the first run.
  3. Winner payout (`#184`): `handleClaimResolved` credits exactly `resolvedPayout` to the capital read at `post`.
  ASSUMED where stated: account layout (`PFrame`, `Pair`) and stack room (`StackRoom`). An IM check writes stack
  scratch, so an inequality checked before a later IM check is carried to `post` under that check's 320 bytes.
-/
import Percolator.Verify.PromiseCoreLiqAndAdl
import Percolator.Verify.AbstractTradeAndLiqSpecs

namespace Percolator.Verify.PromiseCoreBackwardSafety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.PromiseCoreLiqAndAdl (Selected legEquity healthy_position_immune_to_liquidation)

/-! ## 1. Mode-4 flip: initial margin at `post` (compiled `handleTrade`) -/

private theorem mode_after_qty (s : SvmState) (sub : Ptr) (k : UInt8) (q : UInt64) :
    ((s.writeU8 (sub + TradeArgs.modeOff) k).writeU64 (sub + TradeArgs.qtyOff) q).readU8
      (sub + TradeArgs.modeOff) = k := by
  simp [TradeArgs.modeOff, TradeArgs.qtyOff, SvmState.readU8, SvmState.writeU64, SvmState.writeU32,
    SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc]

/-- The open step ended in `post` through the seller's IM check, started at `mid` where the buyer had just passed
    its own. The seller's inequality holds at `post`. The buyer's holds at `mid`, and at `post` too when the
    seller's check had its 320 bytes of stack at `mid`. -/
def BothIm (buyer seller : Ptr) (post : SvmState) : Prop :=
  ∃ (ctx slot : UInt64) (mid : SvmState), ImOk mid buyer ∧ requirePortfolioIm seller ctx slot mid = .ok () post ∧
    ImOk post seller ∧ (StackRoom mid 320 → ImOk post buyer)

/-- **Compiled.** The open step of `tradeNettedCore` (stage mode `0` and the residual, then `tradeCore`). -/
theorem nettedOpen_bothIm {d m buyer seller sub : Ptr} {rem : UInt64} {s post : SvmState} (pr : Pair seller buyer)
    (h : (TradeArgs.set_mode sub 0 >>= fun _ => TradeArgs.set_qty sub rem >>= fun _ =>
      tradeCore d m buyer seller sub) s = .ok () post) : BothIm buyer seller post := by
  svm_symexec h 2
  have mode : s₂.readU8 (sub + TradeArgs.modeOff) = 0 := by rw [hs₂, hs₁, mode_after_qty]
  obtain ⟨ctx, slot, _, mid, hL, hS⟩ := tradeCore_openImChecks mode h
  have im := (requirePortfolioIm_header hL).2
  exact ⟨ctx, slot, mid, im, hS, (requirePortfolioIm_header hS).2, fun room => im_after_check pr hS room im⟩

/-- The hand-off was the last step. The receiving portfolio `to` passed its IM check at `after`, and the handler
    freed `giver`'s slot `i` from `freed` to `post`. Either nothing ran in between and `to`'s inequality holds at
    `post`, or the IM check of `giver` ran (it paid a spread) and `to`'s inequality holds at `post` when that
    check had its 320 bytes of stack at `after`. -/
def HandOffIm (to giver : Ptr) (post : SvmState) : Prop :=
  ∃ (i : UInt64) (after freed : SvmState), ImOk after to ∧ freeLegIfEmpty giver i freed = .ok () post ∧
    ((freed = after ∧ ImOk post to) ∨ ∃ ctx slot : UInt64,
      requirePortfolioIm giver ctx slot after = .ok () freed ∧ (StackRoom after 320 → ImOk post to))

/-- **Compiled.** A hand-off step of `tradeNettedCore` (stage mode `2` or `3` and the quantity, then `tradeCore`). -/
theorem nettedHandOff_im {d m giver to sub : Ptr} {k : UInt8} {q : UInt64} {s post : SvmState} (pr : Pair giver to)
    (hk : k = 2 ∨ k = 3) (h : (TradeArgs.set_mode sub k >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m giver to sub) s = .ok () post) : HandOffIm to giver post := by
  svm_symexec h 2
  have mode : s₂.readU8 (sub + TradeArgs.modeOff) = 2 ∨ s₂.readU8 (sub + TradeArgs.modeOff) = 3 := by
    rwa [hs₂, hs₁, mode_after_qty]
  obtain ⟨ctx, slot, i, _, after, freed, hi, hTo, hGiver, hFree⟩ := tradeCore_handOffImCheck mode h
  have im := (requirePortfolioIm_header hTo).2
  refine ⟨i, after, freed, im, hFree, ?_⟩
  rcases hGiver with rfl | hGiver
  · exact .inl ⟨rfl, im_after_free pr hi hFree im⟩
  · exact .inr ⟨ctx, slot, hGiver, fun room => im_after_free pr hi hFree (im_after_check pr hGiver room im)⟩

/-- Flip rule of a netted trade of `qty` on market id `mid` from `s` to `post`. `closeB`, `closeS` are the
    handler's entry probes, `netted` is the state after its close phase, `remS`, `remB` are its probes there.
    If a residual is left after the close and the hand-off it is opened, and both portfolios pass IM (`BothIm`).
    If the hand-off uses up the rest, its receiver passes IM (`HandOffIm`): the buyer when it takes over the
    seller's long (`remS > 0`), else the seller taking over the buyer's short. -/
def NettedFlipIm (d m buyer seller args : Ptr) (qty mid : UInt64) (s post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS netted : SvmState), legCloseCapU64 m buyer mid SIDE_SHORT s = .ok closeB sB ∧
    legCloseCapU64 m seller mid SIDE_LONG sB = .ok closeS sS ∧
    nettedClose d m buyer seller args (nettedBoth qty closeB closeS) s sS = .ok () netted ∧
    (qty - nettedBoth qty closeB closeS > 0 → ∃ (remS remB : UInt64) (sRS sRB : SvmState),
      legCloseCapU64 m seller mid SIDE_LONG netted = .ok remS sRS ∧
      legCloseCapU64 m buyer mid SIDE_SHORT sRS = .ok remB sRB ∧
      (qty - nettedBoth qty closeB closeS - nettedHandOff (qty - nettedBoth qty closeB closeS) remS remB > 0 →
        BothIm buyer seller post) ∧
      (qty - nettedBoth qty closeB closeS - nettedHandOff (qty - nettedBoth qty closeB closeS) remS remB = 0 →
        HandOffIm (if remS > 0 then buyer else seller) (if remS > 0 then seller else buyer) post))

/-- **Compiled (`tradeNettedCore`).** Every successful netted trade satisfies the flip rule. -/
theorem tradeNettedCore_flip_bothIm {d m buyer seller args : Ptr} {s post : SvmState} (pr : Pair seller buyer)
    (h : tradeNettedCore d m buyer seller args s = .ok () post) : NettedFlipIm d m buyer seller args
      (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (m + Market.marketIdOff)) s post := by
  unfold tradeNettedCore at h
  svm_symexec h
  peel h with closeB sB hB
  peel h with closeS sS hS
  bdn sub _ k
  iterate 2 bdn _ _ k
  bdn _ s4 k
  obtain ⟨netted, hClose, h⟩ : ∃ netted, nettedClose d m buyer seller args
      (nettedBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS) s sS = .ok () netted ∧ _ := by
    unfold nettedClose nettedBoth
    rcases ifRun h with ⟨hc, h⟩ | ⟨hc, h⟩
    · iterate 3 bdn _ _ k
      bdn _ s8 k
      exact ⟨s8, by grind [bind_ok_iff, pure_ok_iff], h⟩
    · exact ⟨s4, by grind [bind_ok_iff, pure_ok_iff], h⟩
  refine ⟨closeB, closeS, sB, sS, netted, hB, hS, hClose, fun pos => ?_⟩
  unfold nettedBoth at pos
  unfold nettedBoth nettedHandOff
  dsimp only at h
  rw [ite_eq_left pos] at h
  peel h with remS sRS hRS
  peel h with remB sRB hRB
  refine ⟨remS, remB, sRS, sRB, hRS, hRB, ?_⟩
  rcases ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
  case' inr => rcases ifRun h with ⟨hb, h⟩ | ⟨hb, h⟩
  case inr.inr =>
    simp only [hs, hb, ↓reduceIte, UInt64.sub_zero] at h ⊢
    refine ⟨fun flip => ?_, fun zero => absurd (zero ▸ pos) (by decide)⟩
    rw [ite_eq_left flip] at h
    exact nettedOpen_bothIm pr h
  all_goals
    obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h3, h⟩ := (bind_ok_iff ..).mp h
    first
    | simp only [hs, hb, ↓reduceIte] at h ⊢
    | simp only [hs, ↓reduceIte] at h ⊢
    refine ⟨fun flip => ?_, fun zero => ?_⟩
    · rw [ite_eq_left flip] at h
      exact nettedOpen_bothIm pr h
    · rw [ite_eq_right (zero ▸ UInt64.lt_irrefl 0)] at h
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
      first
      | exact nettedHandOff_im pr (.inl rfl)
          ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2, h3⟩⟩)
      | exact nettedHandOff_im pr.symm (.inr rfl)
          ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2, h3⟩⟩)

/-- **Promise (compiled Op 11).** Take the accounts this input parses to, under the ASSUMED layout `Pair` of its
    two portfolios (`pflL` buys, `pflS` sells). If its mode byte (instruction byte 1) is `4`, the handler stages
    `args` by `tradeStage` on `parsed` with the instruction's own quantity (bytes 2..9) and optional price, runs
    `tradeNettedCore` from the staged state `entry` to `post`, and that run obeys the flip rule `NettedFlipIm`. -/
theorem handleTrade_bothIm {input : Ptr} {s post : SvmState}
    (layout : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed : SvmState), TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid)
        parsed → Pair pflS.dataPtr pflL.dataPtr)
    (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid) parsed ∧
      (parsed.readU8 (slice.ptr + 1) = 4 → ∃ (args : Ptr) (entry : SvmState),
        tradeStage input mkt pflS pid 4 (parsed.readU64 (slice.ptr + 2))
          (if slice.len ≥ 18 then parsed.readU64 (slice.ptr + 10) else 0) parsed = .ok args entry ∧
        tradeNettedCore dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr args entry = .ok () post ∧
        NettedFlipIm dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr args (parsed.readU64 (slice.ptr + 2))
          (entry.readU64 (mkt.dataPtr + Market.marketIdOff)) entry post) := by
  unfold handleTrade at h
  peel h with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩ parsed hParse
  svm_symexec h
  replace h := conditionalRead h rfl rfl
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid, _, hParse, fun mode4 => ?_⟩
  rw [mode4] at h
  have h : (tradeStage input mkt pflS pid 4 (parsed.readU64 (slice.ptr + 2))
      (if slice.len ≥ 18 then parsed.readU64 (slice.ptr + 10) else 0) >>=
      tradeNettedCore dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr) parsed = .ok () post := by
    obtain ⟨n, counted, hN, h⟩ := (bind_ok_iff ..).mp h
    unfold tradeStage
    simp only [bind_assoc]
    refine (bind_ok_iff ..).mpr ⟨n, counted, hN, ?_⟩
    by_cases c : (if n > 6 then n - 6 else 0) > 0
    all_goals simpa only [c, ↓reduceIte, bind_assoc, pure_bind, beq_self_eq_true] using h
  peel h with args entry hStage
  exact ⟨args, entry, hStage, h,
    tradeStage_qty hStage ▸ tradeNettedCore_flip_bothIm (layout _ _ _ _ _ _ _ _ _ hParse) h⟩

/-! ## 2. Liquidation no-loop: the second attempt is refused (compiled `handleLiquidate`) -/

/-- Post-state summary of a partial liquidation, as the next attempt meets leg `i`: disjoint account layout and
    stack room (ASSUMED), an open remainder already settled to the market's side `K`, and equity (free capital,
    the leg's lock and its positive PnL, of any size) covering the maintenance margin recomputed at the current
    mark (`newMarginNat`). -/
structure SettledHealthy (d m p : Ptr) (i : UInt64) (s : SvmState) : Prop where
  layout : PFrame d m p
  room : StackRoom s 48
  remainder : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis > 0
  settled : (Leg.read s (legPtrAt p i)).entryK = s.readU64 (m +
    if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff)
  healthy : newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps ≤
    legEquity (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i))

/-- **Compiled (`settleAndRefreshLeg`).** On a `SettledHealthy` leg the settle is a no-op for health: no
    shortfall, and equity still covers the margin it caches, whether the pending PnL is realized or not. -/
theorem settle_noop {d m p : Ptr} {i slot sf : UInt64} {ab : Bool} {s t : SvmState} (hi : i.toNat < 8)
    (q : SettledHealthy d m p i s) (h : settleAndRefreshLeg d m p i slot ab s = .ok sf t) :
    sf = 0 ∧ (legAt t p i).cachedMm.toNat ≤ legEquity (PortfolioHeader.read t p) (legAt t p i) := by
  have f := q.layout.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold settleAndRefreshLeg at h
  ctx_peel h
  rw [ite_eq_left (by simpa using q.remainder)] at h
  ctx_peel h
  rw [← q.settled] at h
  simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte] at h
  setL Leg.read_after_set_entryK
  have r1 := StackRoom.of_sp_eq q.room (storeU64_sp hk)
  bdn pnl realized hWin
  have out := realizeWinnerPnl_spec f _ pnl _ realized c.rd c.rm c.rh c.rl (r1.mono (by omega)) hWin
  have r2 := (realizeWinnerPnl_stack (r1.mono (by omega)) hWin).room_after r1
  obtain ⟨rfl, c2⟩ | ⟨rfl, -, _, _, _, c2, hcap, -, -, -, ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, -⟩⟩ := out
  all_goals
    have c := c.trans c2
    setL Leg.read_after_set_posPnl
    bdn _ _ hSync
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    obtain ⟨newMm, _, hMm, _, c', ⟨l1, l2⟩, _⟩ := syncLegMargins_spec q.layout hi slot _ _ c.rd c.rm c.rh c.rl
      (StackRoom.of_sp_eq r2 (storeU64_sp hk)) hSync
    refine ⟨rfl, ?_⟩
    change (Leg.read t (legPtrAt p i)).cachedMm.toNat ≤ _ + (Leg.read t (legPtrAt p i)).lockedMm.toNat +
      (Leg.read t (legPtrAt p i)).posPnl.toNat
    rw [c'.rl, c'.rh]
    have hm : newMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps := hMm
    have healthy := q.healthy
    dsimp only [legEquity] at *
    omega

/-- **Promise (compiled Op 12).** `post` is any state a second liquidation attempt runs on, for instance the
    first attempt's post-state. If the leg its own `findLegLoop` selects, on the accounts its own input parses to
    and at its own clock sample, carries the summary `SettledHealthy`, the attempt fails. The summary is assumed,
    the refusal is proved through the handler's own settle and its liquidatable guard. -/
theorem handleLiquidate_partial_second_errors_of_post {input : Ptr} {post : SvmState}
    (summary : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed pre : SvmState) (i slot : UInt64),
      LiquidateBaseAccs.unpack input post = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed →
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot pre → Selected mkt victim parsed pre i →
      SettledHealthy dex.dataPtr mkt.dataPtr victim.dataPtr i pre)
    (post2 : SvmState) : handleLiquidate input post ≠ .ok () post2 :=
  healthy_position_immune_to_liquidation (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hParse hClock hSel hSettle => by
    obtain ⟨rfl, hle⟩ := settle_noop (UInt64.lt_iff_toNat_lt.mp hSel.2)
      (summary _ _ _ _ _ _ _ _ _ _ _ _ _ hParse hClock hSel) hSettle
    exact ⟨rfl, hle⟩) post2

/-! ## 3. Winner payout: the exact pro-rata credit (compiled `handleClaimResolved`) -/

/-- **Promise (compiled Op 17).** Take the accounts this input parses to and the leg `i` its `findLegLoop`
    selects on the resolved market. Under the ASSUMED layout and 8 bytes of stack, the portfolio's capital at
    `post` is its capital at entry plus exactly `resolvedPayout` (`posPnl * resolvedNum / resolvedDen`, the
    haircut ratio stored at resolution), and the claimed leg's `posPnl` is zeroed at `post` (no double claim:
    `resolvedPayout` at `post` is `0`). The handler's final dust sweep is included: it keeps the portfolio. -/
theorem handleClaimResolved_exact_payout {input : Ptr} {s post : SvmState}
    (layout : ∀ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed →
      PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr ∧ StackRoom parsed 8)
    (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState) (i : UInt64),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
      findLegLoop pfl.dataPtr (Market.read parsed mkt.dataPtr).marketId 0 parsed = .ok i parsed ∧ i.toNat < 8 ∧
      (Market.read parsed mkt.dataPtr).status = STATUS_RESOLVED ∧
      (PortfolioHeader.read post pfl.dataPtr).capital.toNat =
        (PortfolioHeader.read parsed pfl.dataPtr).capital.toNat +
          resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ∧
      (legAt post pfl.dataPtr i).posPnl = 0 ∧
      resolvedPayout (Market.read post mkt.dataPtr) (legAt post pfl.dataPtr i) = 0 := by
  obtain ⟨dex, mkt, pfl, slice, pid, parsed, i, hParse, hFind, hi, hRes, -, -, hPay⟩ := handleClaimResolved_spec h
  obtain ⟨pf, room⟩ := layout _ _ _ _ _ _ hParse
  exact ⟨dex, mkt, pfl, slice, pid, parsed, i, hParse, hFind, hi, hRes, (hPay pf room).2⟩

end Percolator.Verify.PromiseCoreBackwardSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreBackwardSafety."
