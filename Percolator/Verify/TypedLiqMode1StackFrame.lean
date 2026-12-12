import Percolator.Verify.TypedLiqMode1Helpers
namespace Percolator.Verify.TypedLiqMode1StackFrame
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.TxForward LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)
local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n
section StandaloneArithmetic
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
private theorem ceilAlloc {a b d r : UInt64}
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64Ceil at run
  obtain ⟨_, _, guard, afterGuard⟩ := (bind_ok_iff ..).mp run
  obtain rfl := ((require_ok_iff ..).mp guard).2
  split at afterGuard
  · exact congrArg SvmState.txDataAllocated ((pure_ok_iff ..).mp afterGuard).2
  obtain ⟨q, u, floor, tail⟩ := (bind_ok_iff ..).mp afterGuard
  obtain rfl := SvmPeel.PureOp.pureM _ _ _ tail
  rcases mulDiv64_state_eq _ _ _ _ _ _ floor with rfl | rfl
  all_goals rfl
open Core.Kernels in
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧ t.txDataAllocated = s.txDataAllocated := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], rfl⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (ceilAlloc r2).trans (ceilAlloc r1)⟩
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, rfl⟩
  split
  · exact ⟨_, _, rfl, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h, ceilAlloc h⟩
open Core.Kernels in
private theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧ t.txDataAllocated = s.txDataAllocated ∧
      (adjusted L M nM).toNat = newMarginNat L M M.mmBps ∧ (adjusted L M nI).toNat = newMarginNat L M M.imBps := by
  obtain ⟨eff, a, run, alloc⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) := by
    exact cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM, allocM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI, allocI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI, allocI.trans (allocM.trans alloc),
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩
private theorem afterSet {set : SolanaM Unit} {k : Unit → SolanaM α} {C : SvmState → Prop} {Q : α → SvmState → Prop}
    (write : ∃ t, set s = .ok () t ∧ t.stackSp = s.stackSp ∧ C t)
    (next : ∀ t, C t → ExecAuto.ExecOk (k ()) t Q) : ExecAuto.ExecOk (set >>= k) s Q :=
  match write with | ⟨t, run, _, post⟩ => ExecAuto.ExecOk.bind_of_eq run (next t post)
open Core.Kernels in
private theorem sync_act (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  unfold syncLegMargins
  refine bind_totP _ (fieldRun Leg.cachedMm c.rl) (bind_totP _ (fieldRun Leg.cachedIm c.rl) ?_)
  refine bind_totP _ (fieldRun Leg.side c.rl) (bind_totP _ (fieldRun Leg.rawBasis c.rl) ?_)
  refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
  refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, hEffStep, hCm1S, hCm2S, _, mm, im⟩ :=
    openMargins hs hr hSp hE1 hDm hDi
  refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
  have c := c.stackOnly f hEffStep.2.1
  refine bind_totP _ (fieldRun Market.markPrice c.rm) (bind_totP _ (fieldRun Market.minMm c.rm)
    (bind_totP _ (fieldRun Market.mmBps c.rm) ?_))
  refine bind_totP n0 hCm1 ?_
  have c := c.stackOnly f hCm1S.2.1
  refine bind_totP _ (fieldRun Market.imBps c.rm) (bind_totP n1 hCm2 ?_)
  have c := c.stackOnly f hCm2S.2.1
  refine bind_totP _ (fieldRun PortfolioHeader.totalMm c.rh) (bind_totP _ (fieldRun PortfolioHeader.totalIm c.rh) ?_)
  generalize adjusted L M n0 = nM at mm ⊢
  generalize adjusted L M n1 = nI at im ⊢
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine afterSet (ctx_set_PortfolioHeader_totalMm f c _) fun _ c => ?_
  refine afterSet (ctx_set_PortfolioHeader_totalIm f c _) fun _ c => ?_
  refine afterSet (ctx_set_Leg_cachedMm f c nM) fun _ c => ?_
  refine afterSet (ctx_set_Leg_cachedIm f c nI) fun _ c => ?_
  refine afterSet (ctx_set_Leg_lastRefreshSlot f c curSlot) fun _ c => ?_
  refine afterSet (ctx_set_Leg_bankruptMark f c 0) fun _ c => ?_
  refine bind_totP _ (fieldRun Market.lastOracleSlot c.rm) ?_
  refine afterSet (ctx_set_Leg_postOracle f c _) fun _ c => ?_
  refine bind_totP _ (fieldRun Leg.lockedMm c.rl) ?_
  by_cases hA : L.lockedMm > nM
  all_goals simp only [hA, ↓reduceIte]
  · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    refine afterSet (ctx_set_Leg_lockedMm f c nM) fun _ c => ?_
    obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show _ ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + _ < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩)
  by_cases hB : nM > L.lockedMm
  all_goals simp only [hB, ↓reduceIte]
  · refine bind_totP _ (fieldRun PortfolioHeader.capital c.rh) ?_
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0
    all_goals simp only [hT, ↓reduceIte]
    · refine afterSet (ctx_set_PortfolioHeader_capital f c _) fun _ c => ?_
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + _ < 2 ^ 64 by omega)
      obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), s10, h10, trivial⟩
    exact ⟨(), _, rfl, trivial⟩
  exact ⟨(), _, rfl, trivial⟩
end StandaloneArithmetic
theorem syncLegMargins_belowSp {d m p i cur : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : syncLegMargins m p i cur s = .ok () t) :
    MemBelowSpOr s t (inSpan p PflOff.size) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨frame, stack⟩ := syncLegMargins_frame pf hi run room
  refine ⟨MemBelowBoundOr.weaken ?_ frame.mem, stack.2⟩
  intro x hx
  simp only [AccountFrameAuto.WallOf, or_false] at hx
  rcases hx with hx | hx
  · exact hx
  · exact TypedTradeWire3.legPtrAt_inSpan_pfl pf hi hx
theorem findOrAllocLegSlot_belowSp {d m p key mid r : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (run : findOrAllocLegSlot p key mid s = .ok r t) :
    MemBelowSpOr s t (inSpan p PflOff.size) ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  have a := TypedKernelInvPfl.allocation_effect pf run
  exact ⟨MemBelowSpOr.of_acc a.memory, Nat.le_of_eq (congrArg UInt64.toNat a.stack)⟩
theorem creditLegRaw_belowSp {d m p i raw cur : Ptr} {side : UInt8} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : creditLegRaw m p i side raw cur s = .ok () t) :
    MemBelowSpOr s t (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  have f := TypedKernelInvPfl.rawLeg_frame (side := some side) pf hi room run
  exact ⟨f.mem, f.spLe⟩
private theorem creditMarketFrame {d m cap : Ptr} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : creditMarketFromLoser d m cap s = .ok () t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  svm_symexec +split run using [creditMarketFromLoser]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem writeOffFrame {d m sf r : Ptr} {ab : Bool} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : Core.Kernels.writeOffShortfall d m sf ab s = .ok r t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  unfold Core.Kernels.writeOffShortfall at run
  svm_symexec +split run using [creditMarketFrame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem capFrame {d m cap : Ptr} {s t : SvmState}
    (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (run : capStep d m cap s = .ok () t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s t ∧
      StackStep s t 0 := by
  svm_symexec +split run using [capStep, creditMarketFrame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem firewallFrame {d m p i pp loss : Ptr} {ab : Bool} {s t : SvmState}
    {r : UInt64 × UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    (run : settleFirewallLoss d m p (legPtrAt p i) pp loss ab s = .ok r t) :
    SymExec.SymFrame (TypedTradeWire3.TriWall d m p) s t ∧ StackStep s t 0 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  rw [sfl_eq_model] at run
  svm_symexec +split run using [sflModel, burnStep, freeStep, lockStep, writeOffFrame, capFrame]
  all_goals
    unfold TypedTradeWire3.TriWall
    exact ⟨hframe.weaken (by svm_wall_sub), hstack⟩
private theorem winnerFrame {d m p pp r : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (room : StackRoom s 8)
    (run : realizeWinnerPnl d m p pp s = .ok r t) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s t ∧
      StackStep s t 8 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  svm_symexec +split run using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by
    first | exact .of_eq hpost _ _ | svm_step_compose)
theorem settleAndRefreshLeg_belowSp {d m p i cur r : Ptr} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur ab s = .ok r t) :
    MemBelowSpOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x) ∧
      t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  unfold settleAndRefreshLeg at run
  svm_symexec +split run using [mulDiv64Sat, ceilSat_frame, creditSatGain, firewallFrame,
    winnerFrame, syncLegMargins_frame]
  all_goals
    have f : AccountFrameAuto.StepFrame (TypedTradeWire3.TriWall d m p) 56 s t := by
      unfold TypedTradeWire3.TriWall
      svm_step_compose
      all_goals exact fun _ => id
    exact ⟨f.mem, f.spLe⟩
/-- A settled ACTIVE open leg has no funding delta or winner payout. Only margin refresh remains. -/
theorem settleAndRefreshLeg_open_settled_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40) (_active : M.status = STATUS_ACTIVE)
    (side : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (raw : 0 < L.rawBasis.toNat)
    (entry : L.entryK = kSideOf L M) (pnl : L.posPnl = 0) (fits : SyncFits L M H) :
    ∃ t nM nI, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 t d m p (legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if M.lastOracleSlot == curSlot then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } := by
  have openSide : L.side ≠ SIDE_FLAT := by
    rcases side with h | h
    all_goals simp [h, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have f := pf.leg hi
  obtain ⟨a, putEntry, spa, ca⟩ := ctx_set_Leg_entryK f c L.entryK
  have ca : Ctx s0 a d m p (legPtrAt p i) D M H L := by simpa using ca
  obtain ⟨b, putPnl, spb, cb⟩ := ctx_set_Leg_posPnl f ca L.posPnl
  have cb : Ctx s0 b d m p (legPtrAt p i) D M H L := by simpa using cb
  have roomB := room.of_sp_eq (spb.trans spa)
  obtain ⟨_, t, sync, -⟩ := sync_act pf hi curSlot cb roomB openSide raw fits
  obtain ⟨nM, nI, mm, im, ct, -⟩ :=
    syncLegMargins_spec pf hi curSlot b t cb.rd cb.rm cb.rh cb.rl roomB sync
  refine ⟨t, nM, nI, ?_, mm, im, cb.trans ct⟩
  unfold settleAndRefreshLeg
  refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
    (bind_step (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro openSide raw)]
  have k := TypedMultiMarketOutageExit.load_sideSel s m L.side Market.kLongOff Market.kShortOff
    M.kLong M.kShort (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  have ke : (if L.side = SIDE_LONG then M.kLong else M.kShort) = L.entryK := by
    simpa [TypedGeneralLiveness.kSideOf] using entry.symm
  rw [ke] at k
  refine bind_step k (bind_step (fieldRun Leg.entryK c.rl) ?_)
  simp only [UInt64.lt_irrefl, ↓reduceIte]
  refine bind_step putEntry ?_
  rw [pnl] at putPnl ⊢
  exact bind_step (rfl : realizeWinnerPnl d m p 0 a = .ok 0 a)
    (bind_step putPnl (bind_step sync rfl))
/-- Transport through a one-market caller frame. The protected regions include the live leg,
header, market data and ownership metadata, so changes to other portfolios are allowed. -/
theorem SuppliedLiveLeg_transport_belowSp {p lp ctx slot arr : Ptr} {s t : SvmState} {W : Ptr → Prop}
    (h : SuppliedLiveLeg p lp ctx slot s) (frame : MemBelowSpOr s t W)
    (vp : SpanValid p PortfolioHeader.size) (vm : SpanValid (AccountView.dataPtr h.market) Market.size)
    (count : s.readU64 (ctx + 16) = 1) (array : s.readU64 (ctx + 8) = arr)
    (head : s.readU64 arr = h.market)
    (key : readPubkey t (AccountView.keyPtr h.market) = readPubkey t (lp + Leg.marketOff))
    (safe : ∀ a n, (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (lp, Leg.size), (p, PortfolioHeader.size), (AccountView.dataPtr h.market, Market.size),
      (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)] →
      a.toNat + n.toNat ≤ 2 ^ 64 ∧ s.stackSp.toNat ≤ a.toNat ∧ ∀ x, inSpan a n x → ¬ W x) :
    Nonempty (SuppliedLiveLeg p lp ctx slot t) := by
  have mem a n (ha : (a, n) ∈ [(ctx, 8), (ctx + 8, 8), (ctx + 16, 8), (arr, 8),
      (lp, Leg.size), (p, PortfolioHeader.size), (AccountView.dataPtr h.market, Market.size),
      (AccountView.ownerPtr h.market, 32), (s.readU64 ctx, 32), (h.market + ABI.accDataLenOffset, 8)]) :=
    frame.read_eq_of_disj (safe a n ha).2.1 (safe a n ha).2.2
  have word a (ha) := frame.readU64_eq_of_disj (safe a 8 ha).2.1 (safe a 8 ha).1
    (safe a 8 ha).2.2
  have pid := word ctx (by simp)
  have rarr := (word (ctx + 8) (by simp)).trans array
  have rcnt := (word (ctx + 16) (by simp)).trans count
  have rhead := (word arr (by simp)).trans head
  have rl : Leg.read t lp = Leg.read s lp := frame.readStruct_eq_of_disj (svm_codec Leg)
    h.facts.legSpan (safe lp Leg.size (by simp)).2.1 (safe lp Leg.size (by simp)).2.2
  have rh : PortfolioHeader.read t p = PortfolioHeader.read s p :=
    frame.readStruct_eq_of_disj (svm_codec PortfolioHeader) vp (safe p PortfolioHeader.size (by simp)).2.1
      (safe p PortfolioHeader.size (by simp)).2.2
  have rm : Market.read t (AccountView.dataPtr h.market) = Market.read s (AccountView.dataPtr h.market) :=
    frame.readStruct_eq_of_disj (svm_codec Market) vm (safe _ Market.size (by simp)).2.1
      (safe _ Market.size (by simp)).2.2
  have owner := (readPubkey_eq_of_memEqRange (safe (AccountView.ownerPtr h.market) 32 (by simp)).1
    (mem (AccountView.ownerPtr h.market) 32 (by simp))).symm
  have prog := (readPubkey_eq_of_memEqRange (safe (s.readU64 ctx) 32 (by simp)).1
    (mem (s.readU64 ctx) 32 (by simp))).symm
  have size := word (h.market + ABI.accDataLenOffset) (by simp)
  refine ⟨⟨h.market, h.market, ?_, Or.inl ⟨h.nonzero, rfl⟩, h.nonzero, ?_⟩⟩
  · rw [rcnt, rarr, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := h.market) (t := t) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using
        congrArg (fun x => SvmStep.ok x t) rhead
    · exact bind_step (fwd_pubkeyEq_true _ _ t key).run rfl
  · rcases h.facts with ⟨vl, own, sz, magic, os, pos, bk, entry, oracle, post, mm, fits⟩
    rw [pid]
    constructor
    all_goals try simp only [rl, rh, rm]
    all_goals first | assumption | exact owner.trans (own.trans prog.symm) | exact size.trans sz
end Percolator.Verify.TypedLiqMode1StackFrame
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1StackFrame."
