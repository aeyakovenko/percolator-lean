/-
  Percolator.Verify.TypedLiqMeta

  Runtime-metadata preservation (`cpiHandler`, `callerProgramId`, clock, rent: lean-svm's `SvmMetaPres`) of the
  compiled kernels that run in `handleLiquidate` *before* the vault-signed fee CPI, and of the fee CPI itself
  (`CPI.tokenTransferCheckedSigned`, delta-expanding its private outlined executor).  This is what discharges the
  `hHand : sD.cpiHandler = hCpi` / `hCaller` premises of the fee-transfer bridge.
-/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.MonadPres

namespace Percolator.Verify.TypedLiqMeta

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps

theorem mp_addErr (b o d e : UInt64) : SvmMetaPres (addU64AtErr b o d e) := by
  intro s r s' h
  obtain ⟨-, -, -, rfl⟩ := (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option hygiene false in
macro "mps" : tactic => `(tactic| with_reducible first
  | apply SvmMetaPres.bind | apply SvmMetaPres.ite | apply SvmMetaPres.cond | apply SvmMetaPres.dite
  | exact SvmMetaPres.pure _ | exact SvmMetaPres.ld64 _ _ | exact SvmMetaPres.ld8 _ _
  | exact SvmMetaPres.ld32 _ _ | exact SvmMetaPres.ld16 _ _ | exact SvmMetaPres.st64 _ _ _
  | exact SvmMetaPres.st8 _ _ _ | exact SvmMetaPres.st32 _ _ _ | exact SvmMetaPres.rawLoadU64 _
  | exact SvmMetaPres.rawLoadU8 _ | exact SvmMetaPres.dlen _ | exact SvmMetaPres.req _ _ | exact SvmMetaPres.ca _ _
  | exact SvmMetaPres.cs _ _ _ | exact SvmMetaPres.add64 _ _ _ | exact SvmMetaPres.sub64 _ _ _ _
  | exact mp_addErr _ _ _ _ | exact SvmMetaPres.md _ _ _ | exact SvmMetaPres.mdc _ _ _ | exact SvmMetaPres.fail _
  | exact SvmMetaPres.stackAlloc _ | exact mp_eqc _ _ _ | exact mp_cmaf _ _ _ _ _ _ | exact mp_sEff _ _ _
  | exact SvmMetaPres.of_pureM (PureM.nextCursor _) | exact mp_clock | exact sysInvokeSignedC_preservesMeta _ _ _ _ _
  | exact hrec | exact mp_lcc _ _ _ | exact mp_findArr _ _ _ _ | exact mp_findTrail _ _ _
  | exact SvmMetaPres.sysGetClock _ | intro _)

macro "mpk" : tactic => `(tactic| (
  ikunf
  repeat' mps))

/-- `unfold` the given kernels, then close the `SvmMetaPres` goal with `mpk`. -/
local macro "mpu " xs:ident+ : tactic => `(tactic| (
  unfold $xs*
  mpk))

theorem mp_eqc (a b c : UInt64) : SvmMetaPres (effQtyCeil a b c) := by mpu effQtyCeil
theorem mp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideEffQty m s r) := by mpu sideEffQty
theorem mp_cmaf (a b c d e f : UInt64) : SvmMetaPres (computeMarginWithAdlFloor a b c d e f) := by
  mpu computeMarginWithAdlFloor computeMarginReq

theorem mp_clock : SvmMetaPres Core.Kernels.getClockSlot := by mpu Core.Kernels.getClockSlot

theorem mp_settle (d m p i c : UInt64) (ab : Bool) : SvmMetaPres (settleAndRefreshLeg d m p i c ab) := by
  mpu settleAndRefreshLeg mulDiv64Sat creditSatGain mulDiv64CeilSat settleFirewallLoss writeOffShortfall
    creditMarketFromLoser realizeWinnerPnl realizeFrontedPnl syncLegMargins activeEffQty

theorem mp_lcc (a b c : UInt64) : SvmMetaPres (legCloseCap a b c) := by mpu legCloseCap

private theorem mp_findArr (mktArr lpKey count i : UInt64) :
    SvmMetaPres (findMktInArrLoop mktArr lpKey i count) := by
  induction i using findMktInArrLoop.induct count with
  | case1 i _ hrec =>
    rw [findMktInArrLoop]
    unfold pubkeyEq
    repeat' mps
  | case2 i h =>
    rw [findMktInArrLoop, dite_eq_right h]
    mps

private theorem mp_findTrail (lpKey cur rem : UInt64) : SvmMetaPres (findMktInTrailLoop cur lpKey rem) := by
  induction cur, rem using findMktInTrailLoop.induct with
  | case1 cur rem _ hrec =>
    rw [findMktInTrailLoop]
    unfold pubkeyEq
    repeat' mps
  | case2 cur rem h =>
    rw [findMktInTrailLoop, dite_eq_right h]
    mps

theorem mp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → SvmMetaPres (checkAllLegsFreshLoop p c cs idx rl) := by
  rintro - idx -
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [checkAllLegsFreshLoop, dite_eq_left h]
    mps
  | case2 idx _ hrec =>
    rw [checkAllLegsFreshLoop]
    unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart
      FreshCtx.get_trailCnt verifyLegFreshAgainstMkt requireKeyEq pubkeyEq mulDiv64CeilSat
    mpk

open Lean Meta Elab Tactic in
/-- Delta-expand the private constants of the goal (lean-svm's outlined CPI executor). -/
local elab "unfold_private" : tactic => liftMetaTactic1 fun g => do
  return some (← g.replaceTargetDefEq (← deltaExpand (← g.getType) isPrivateName))

theorem mp_cpi (tokProg source mint dest auth : AccountView) (amount : UInt64) (dec : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    SvmMetaPres (CPI.tokenTransferCheckedSigned tokProg source mint dest auth amount dec tag seed bump) := by
  unfold CPI.tokenTransferCheckedSigned
  unfold_private
  mpu CPI.writeMeta CPI.writeAccountInfo CPI.writeInstruction

/-- Preservation of the runtime fields that matter for CPIs (`cpiHandler`, `callerProgramId`) between two states. -/
def MPq (s s' : SvmState) : Prop := s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId

theorem MPq.trans {s1 s2 s3 : SvmState} (h1 : MPq s1 s2) (h2 : MPq s2 s3) : MPq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem MPq.of_pres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' :=
  ⟨(hp s a s' h).2.2.2.2.2.2.2, (hp s a s' h).2.2.2.2.2.2.1⟩

end Percolator.Verify.TypedLiqMeta
