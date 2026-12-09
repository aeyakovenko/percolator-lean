/-
  Percolator.Verify.TypedLiqMeta

  Runtime-metadata preservation (`cpiHandler`, `callerProgramId`, clock, rent: lean-svm's `SvmMetaPres`) of the
  compiled kernels that run in `handleLiquidate` *before* the vault-signed fee CPI, and of the fee CPI itself
  (`CPI.tokenTransferCheckedSigned`, through a public mirror of the outlined executor).  This is what discharges the
  `hHand : sD.cpiHandler = hCpi` / `hCaller` premises of the fee-transfer bridge.

  Pure Lean 4 kernel ONLY, 0 `sorry`, no heartbeat bumps.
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
  | exact SvmMetaPres.stackAlloc _ | exact mp_mdSat _ _ _ | exact mp_mdcSat _ _ _ | exact mp_csg _ _ _
  | exact mp_cml _ _ _ | exact mp_wos _ _ _ _ | exact mp_sfl _ _ _ _ _ _ _ | exact mp_rfp _ _ _ _ _ _ _
  | exact mp_rwp _ _ _ _ | exact mp_eqc _ _ _ | exact mp_aeq _ _ _ _ | exact mp_cmr _ _ _ | exact mp_cmf _ _ _ _
  | exact mp_cmaf _ _ _ _ _ _ | exact mp_sEff _ _ _ | exact mp_lEff _ _ | exact mp_sync _ _ _ _
  | exact SvmMetaPres.of_pureM (PureM.nextCursor _) | exact mp_clock | exact mp_wm _ _ _ _ | exact mp_wai _ _
  | exact mp_wins _ _ _ _ _ _ | exact sysInvokeSignedC_preservesMeta _ _ _ _ _ | exact mp_mirror _ _ _ _ _
  | exact hrec | exact mp_rke _ _ _ | exact mp_lcc _ _ _ | exact mp_findArr _ _ _ _ _ rfl
  | exact mp_findTrail _ _ _ _ rfl | exact mp_vlfa _ _ _ _ _ _ | exact mp_vlmf _ _ _ _ _ | exact mp_pubkeyEq _ _
  | exact SvmMetaPres.sysGetClock _ | intro _)

macro "mpk" : tactic => `(tactic| (
  ikunf
  repeat' mps))

/-- `unfold` the given kernels, then close the `SvmMetaPres` goal with `mpk`. -/
local macro "mpu " xs:ident+ : tactic => `(tactic| (
  unfold $xs*
  mpk))

theorem mp_mdSat (a b d : UInt64) : SvmMetaPres (mulDiv64Sat a b d) := by mpu mulDiv64Sat
theorem mp_mdcSat (a b d : UInt64) : SvmMetaPres (mulDiv64CeilSat a b d) := by mpu mulDiv64CeilSat
theorem mp_csg (m p g : UInt64) : SvmMetaPres (creditSatGain m p g) := by mpu creditSatGain
theorem mp_cml (d m c : UInt64) : SvmMetaPres (creditMarketFromLoser d m c) := by mpu creditMarketFromLoser
theorem mp_wos (d m s : UInt64) (ab : Bool) : SvmMetaPres (writeOffShortfall d m s ab) := by mpu writeOffShortfall
theorem mp_sfl (d m p lp pp l : UInt64) (ab : Bool) : SvmMetaPres (settleFirewallLoss d m p lp pp l ab) := by
  mpu settleFirewallLoss
theorem mp_rfp (d m f a b c e : UInt64) : SvmMetaPres (realizeFrontedPnl d m f a b c e) := by mpu realizeFrontedPnl
theorem mp_rwp (d m f a : UInt64) : SvmMetaPres (realizeWinnerPnl d m f a) := by mpu realizeWinnerPnl
theorem mp_eqc (a b c : UInt64) : SvmMetaPres (effQtyCeil a b c) := by mpu effQtyCeil
theorem mp_aeq (p : Bool) (a b c : UInt64) : SvmMetaPres (activeEffQty p a b c) := by mpu activeEffQty
theorem mp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideEffQty m s r) := by mpu sideEffQty
theorem mp_lEff (a b : UInt64) : SvmMetaPres (legEffectiveQty a b) := by mpu legEffectiveQty
theorem mp_cmr (a b c : UInt64) : SvmMetaPres (computeMarginReq a b c) := by mpu computeMarginReq
theorem mp_cmf (a b c d : UInt64) : SvmMetaPres (computeMarginWithFloor a b c d) := by mpu computeMarginWithFloor
theorem mp_cmaf (a b c d e f : UInt64) : SvmMetaPres (computeMarginWithAdlFloor a b c d e f) := by
  mpu computeMarginWithAdlFloor
theorem mp_sync (m p i c : UInt64) : SvmMetaPres (syncLegMargins m p i c) := by mpu syncLegMargins

theorem mp_clock : SvmMetaPres Core.Kernels.getClockSlot := by mpu Core.Kernels.getClockSlot

theorem mp_settle (d m p i c : UInt64) (ab : Bool) : SvmMetaPres (settleAndRefreshLeg d m p i c ab) := by
  mpu settleAndRefreshLeg

theorem mp_lcc (a b c : UInt64) : SvmMetaPres (legCloseCap a b c) := by mpu legCloseCap
theorem mp_pubkeyEq (a b : UInt64) : SvmMetaPres (pubkeyEq a b) := by mpu pubkeyEq

theorem mp_rke (a b e : UInt64) : SvmMetaPres (requireKeyEq a b e) := by mpu requireKeyEq

theorem mp_findArr (mktArr lpKey count : UInt64) :
    ∀ (n : Nat) (i : UInt64), count.toNat - i.toNat = n → SvmMetaPres (findMktInArrLoop mktArr lpKey i count) := by
  rintro - i -
  induction i using findMktInArrLoop.induct count with
  | case1 i _ hrec =>
    rw [findMktInArrLoop]
    repeat' mps
  | case2 i h =>
    rw [findMktInArrLoop, dite_eq_right h]
    exact SvmMetaPres.pure _

theorem mp_findTrail (lpKey : UInt64) :
    ∀ (n : Nat) (cur rem : UInt64), rem.toNat = n → SvmMetaPres (findMktInTrailLoop cur lpKey rem) := by
  rintro - cur rem -
  induction cur, rem using findMktInTrailLoop.induct with
  | case1 cur rem _ hrec =>
    rw [findMktInTrailLoop]
    repeat' mps
  | case2 cur rem h =>
    rw [findMktInTrailLoop, dite_eq_right h]
    exact SvmMetaPres.pure _

theorem mp_vlfa (a b c d e : UInt64) (f : Bool) : SvmMetaPres (verifyLegFreshAgainstMkt a b c d e f) := by
  mpu verifyLegFreshAgainstMkt

theorem mp_vlmf (a b c d : UInt64) (f : Bool) : SvmMetaPres (verifyLegMktFresh a b c d f) := by
  mpu verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart
    FreshCtx.get_trailCnt

theorem mp_scc (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideCloseCap m s r) := by mpu sideCloseCap

theorem mp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → SvmMetaPres (checkAllLegsFreshLoop p c cs idx rl) := by
  rintro - idx -
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [checkAllLegsFreshLoop, dite_eq_left h]
    exact SvmMetaPres.pure _
  | case2 idx _ hrec =>
    rw [checkAllLegsFreshLoop]
    mpk

/-- Public mirror of the (private) outlined `cpiExecTransferChecked`. -/
def mirrorExecTC (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0
  let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

theorem mp_wm (m a : UInt64) (w sg : UInt8) : SvmMetaPres (CPI.writeMeta m a w sg) := by mpu CPI.writeMeta
theorem mp_wai (p a : UInt64) : SvmMetaPres (CPI.writeAccountInfo p a) := by mpu CPI.writeAccountInfo
theorem mp_wins (a b c d e f : UInt64) : SvmMetaPres (CPI.writeInstruction a b c d e f) := by mpu CPI.writeInstruction

theorem mp_mirror (tokProg : AccountView) (accs4Ptr : Ptr) (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) :
    SvmMetaPres (mirrorExecTC tokProg accs4Ptr amount decimals signersPtr) := by mpu mirrorExecTC

theorem mp_cpi (tokProg source mint dest auth : AccountView) (amount : UInt64) (dec : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    SvmMetaPres (CPI.tokenTransferCheckedSigned tokProg source mint dest auth amount dec tag seed bump) := by
  unfold CPI.tokenTransferCheckedSigned
  repeat' (first | mps | exact mp_mirror _ _ _ _ _)

/-- Preservation of the runtime fields that matter for CPIs (`cpiHandler`, `callerProgramId`) between two states. -/
def MPq (s s' : SvmState) : Prop := s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId

theorem MPq.refl (s : SvmState) : MPq s s := ⟨rfl, rfl⟩

theorem MPq.trans {s1 s2 s3 : SvmState} (h1 : MPq s1 s2) (h2 : MPq s2 s3) : MPq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem MPq.of_pres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' :=
  ⟨(hp s a s' h).2.2.2.2.2.2.2, (hp s a s' h).2.2.2.2.2.2.1⟩

theorem MPq.of_pure {α : Type} {m : SolanaM α} (hp : PureM m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' := hp s a s' h ▸ MPq.refl s

end Percolator.Verify.TypedLiqMeta
