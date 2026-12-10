import Percolator.Core.SimpleOps
import Percolator.Core.TradeAndLiqOps
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Pure
import LeanSVM.Verify.LoopFrame
import LeanSVM.Verify.Layout
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.Hygiene
import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedTradeWire1
import Percolator.Verify.TypedTradeWire3
/-!
# Typed Core exact rules (F-08 / F-09 / F-11 / F-12)
Direct specifications of the compiled `Percolator.Core` handlers on `... = .ok () s'`, with intermediate
states named by their execution equations (checked by `Hygiene.auditNamespace` below).
* **F-11** `compiled_applySidePay_unreduced_roundtrip` (+ `_short`), `compiled_applySidePay_reduced_bound`
  (+ `_short`), on `applySidePay_long_exact` / `applySidePay_short_exact`.
* **F-09** `handleCreateMarket_birth_rules` (`BirthRules`), `handleUpdateOracle_funding_and_snap`
  (`OracleRules`, `KUpdate`).
* **F-08** `handleLiquidate_trigger_and_exact_fee` (`LiqHead`, `LiqExtras`, `liqFeeExact`, live victim side),
  `handleLiquidate_rejects_healthy_victim`, `op12_anti_selective_sibling_fresh`,
  `handleLiquidate_active_preserves_adl_min_or_winddown` (mode-0 tail: wind-down or `ADL_MIN` invariant).
* **F-12** `handleTradeWithMatcher_binds_limit_and_buy` (`MatcherLoopStep`, `MatcherLegFacts`),
  `handleTrade_arg_wiring`, `handleTrade_open_arm_spread_band` (`Mode0Spread`), `tradeCore_mode0_spread_band`,
  `applyExecSpread_clamp_band`, `computeMarginReq_exact`.
Premises are environment validity only: `StackRoom` bounds, `PFrame`/`QuadFrame` spans, `SpanValid` on market
and instruction data. Oracle funding zeroes only when `fundingCfg = 0` or the market is empty; op 12 reads
health/fee inputs at the post-settle state; op 23 binds the limit only when `limitPrice ≠ 0`; op 11 claims are
for the open arm (`mode = 0`) and the exact kernels. See each theorem's docstring for its exact scope.
-/
open Lean Meta Elab Tactic
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec
open Percolator Percolator.Core.SimpleOps Percolator.TypedAccounts
namespace Percolator.Verify.TypedCoreExactRules
open SvmPeel (PureOp)
open MathAuto (checkedMul64_lift mulDiv64_lift)
open WireAuto.CpiBufAuto
set_option hygiene false in
local macro "peel " h:ident " with " v:rcasesPat st:rcasesPat run:rcasesPat : tactic => `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    obtain ⟨$v, $st, $run, $h⟩ := $h))
set_option hygiene false in
local macro "psk " h:ident : tactic => `(tactic| (
    replace $h := (bind_ok_iff ..).mp $h
    obtain ⟨_, _, _, $h⟩ := $h))
set_option hygiene false in
local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)
set_option hygiene false in
local macro "pb " h:ident : tactic => `(tactic| replace $h := LeanSVM.Verify.bind_loadU8_ok $h)
/-! ## Section F-11: exact `applySidePay` -/
/-- Exact winner credit in k-units for `deltaK`: `⌊oiW·deltaK / rW⌋` unless `rW = 0 ∨ rW ≤ oiW`. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
/-- Exact loser debit in k-units for `deltaK`: `⌈oiL·deltaK / rL⌉` unless `rL = 0`. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL
local macro "read_step " h:ident " by " spec:term " as " val:ident fact:rcasesPat : tactic => `(tactic| (
    peel $h with $val st run
    obtain ⟨$fact, hs⟩ := ($spec).mp run
    subst st))
private theorem ca_keep {m : Ptr} {s t : SvmState} (hv : SpanValid m Market.size)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hf : SymFrame (fun _ => False) s t) :
    Market.read t m = Market.read s m := by
  svm_frame_close
private theorem gain_keep (mData oiW rW dk gain : UInt64) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : winnerGainK oiW rW dk s = .ok gain s') : Market.read s' mData = Market.read s mData ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧
    gain.toNat = gainK oiW.toNat rW.toNat dk.toNat := by
  unfold winnerGainK at h
  svm_symexec +split h
  all_goals
    subst hret
    unfold gainK
    simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_zero] at hc
  · subst hpost
    exact ⟨rfl, hHi, by omega, by rw [ite_eq_left hc]⟩
  · unfold MathSpecs.StackStep at hstack
    exact ⟨ca_keep hv hHi hF₁, by omega, by omega, by rw [ite_eq_right hc, hmulDiv_2]⟩
private theorem ca_loss_keep (mData oiL rL dk loss : UInt64) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (if rL == 0 then pure dk else mulDiv64Ceil oiL dk rL) s = .ok loss s') :
    Market.read s' mData = Market.read s mData ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ loss.toNat = lossK oiL.toNat rL.toNat dk.toNat := by
  svm_symexec +split h
  all_goals
    subst hret
    unfold lossK
    simp only [← UInt64.toNat_inj, UInt64.toNat_zero] at hc
  · subst hpost
    exact ⟨rfl, hHi, by omega, by rw [ite_eq_left hc]⟩
  · unfold MathSpecs.StackStep at hstack
    exact ⟨ca_keep hv hHi hF₁, by omega, by omega, by rw [ite_eq_right hc, hmulDiv_2]⟩
set_option hygiene false in
local macro "side_pay_exact" oiWin:ident rawWin:ident oiLose:ident rawLose:ident
    kWin:ident kLose:ident : tactic => do
  let rule (stem : String) (field : Lean.Ident) (suffix : String := "") :=
    Lean.mkIdent (`Market ++ Lean.Name.mkSimple (stem ++ field.getId.toString ++ suffix))
  `(tactic| (
    unfold applySidePay at h
    simp only [show (delta == 0) = false by simpa using hZ, Bool.false_eq_true, ↓reduceIte] at h
    read_step h by $(rule "get_" oiWin "_ok_iff") .. as oiW rfl
    read_step h by $(rule "get_" rawWin "_ok_iff") .. as rW rfl
    read_step h by $(rule "get_" oiLose "_ok_iff") .. as oi rfl
    read_step h by $(rule "get_" rawLose "_ok_iff") .. as rL rfl
    obtain ⟨dk, hDk, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨hdkN, hdkLt, _⟩ := checkedMul64_lift hDk
    peel h with gain s1 hGain
    have ⟨hR1, hHi1, hBack1, hGv⟩ := gain_keep mData _ _ dk gain s s1 hv (by omega) hHi hGain
    peel h with _ s2 hAdd
    obtain ⟨hA2, -, -, hAddLt, -⟩ := $(rule "read_after_add_" kWin) mData gain _ s1 s2 hv hAdd
    have hSp2 := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kAddU64AtErr_sp hAdd)
    rw [hR1] at hA2 hAddLt
    obtain ⟨loss, s3, hLossRun, h⟩ := KernelSpecs.do_if_val_jp_ok h
    obtain ⟨hR3, hHi3, hBk3, hLv⟩ := ca_loss_keep mData _ _ dk loss s2 s3 hv (by omega) (by omega) hLossRun
    obtain ⟨_, s4, hSub, hRet⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := (pure_ok_iff _ _ _ _).mp hRet
    obtain ⟨hSubEq, -, -, hSubLe, -⟩ := $(rule "read_after_sub_" kLose) mData loss _ _ s3 s' hv hSub
    have hSp' := congrArg UInt64.toNat (Percolator.Core.Kernels.Specs.kSubU64At_sp hSub)
    rw [hR3, hA2] at hSubEq hSubLe
    simp only at hSubEq hSubLe
    rw [hdkN] at hGv hLv
    refine ⟨hdkLt, ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · simp only [hSubEq, MathAuto.toNat_add_eq hAddLt, hGv]
    · rwa [← hGv]
    · simp only [hSubEq, MathAuto.toNat_sub_eq hSubLe, hLv]
    · rwa [← hLv]
    · rw [hSubEq]))
/-- Exact effect of `applySidePay mData true delta` (winner = long). -/
theorem applySidePay_long_exact (mData delta : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (h : applySidePay mData true delta s = .ok () s') :
    let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat * K_SCALE.toNat
    dK < 2 ^ 64 ∧ post.kLong.toNat = pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK < 2 ^ 64 ∧
    post.kShort.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat ∧
    { post with kLong := pre.kLong, kShort := pre.kShort } = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  side_pay_exact oiLong rawBasisLong oiShort rawBasisShort kLong kShort
/-- Exact effect of `applySidePay mData false delta` (winner = short). -/
theorem applySidePay_short_exact (mData delta : UInt64) (s s' : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (h : applySidePay mData false delta s = .ok () s') :
    let pre := Market.read s mData
    let post := Market.read s' mData
    let dK := delta.toNat * K_SCALE.toNat
    dK < 2 ^ 64 ∧ post.kShort.toNat = pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK < 2 ^ 64 ∧
    post.kLong.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat ∧
    { post with kShort := pre.kShort, kLong := pre.kLong } = pre ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 16 := by
  side_pay_exact oiShort rawBasisShort oiLong rawBasisLong kShort kLong
private theorem sidePay_self (oi r d : Nat) (h : oi = r) (hr : 0 < r) : gainK oi r d = d ∧ lossK oi r d = d := by
  subst r
  exact ⟨by simp [gainK], by
    simpa [lossK, Nat.ne_of_gt hr, Nat.mul_comm oi d, MathAuto.ceilDiv_eq] using MathAuto.ceilDiv_mul_self d oi hr⟩
private theorem sidePay_reduced (oi r d k kC kD : Nat) (hpos : 0 < oi) (hred : oi ≤ r)
    (hKC : kC = k + gainK oi r d) (hKD : kD = k - lossK oi r d) (hLe : lossK oi r d ≤ k) :
    oi * d ≤ (k - kD) * r ∧ (k - kD) * r < oi * d + r ∧ kD ≤ k ∧ (kC - k) * r ≤ oi * d ∧ k ≤ kC := by
  have hr : 0 < r := by omega
  have hL : lossK oi r d = (oi * d + r - 1) / r := ite_eq_right (by omega)
  have hG : gainK oi r d * r ≤ oi * d := by
    unfold gainK
    split
    · exact Nat.le_of_eq (by rw [show oi = r by omega, Nat.mul_comm])
    · exact Nat.div_mul_le_self _ _
  have e1 : k - kD = lossK oi r d := by omega
  have e2 : kC - k = gainK oi r d := by omega
  rw [e1, e2, hL] at *
  exact ⟨MathAuto.le_ceilDiv_mul _ r hr, MathAuto.ceilDiv_mul_lt _ r hr, by omega, hG, by omega⟩
set_option hygiene false in
local macro "side_pay_roundtrip" credit:ident debit:ident oi:ident raw:ident : tactic => `(tactic| (
    obtain ⟨-, hK1, -, -, -, hF1, hHi1, hBk1⟩ := $credit mData delta s s1 hv (by omega) hHi hZ hCredit
    obtain ⟨-, -, -, hK2, -, -, -, -⟩ := $debit mData delta s1 s2 hv (by omega) hHi1 hZ hDebit
    have hO := congrArg (·.$oi : Market → UInt64) hF1
    have hR := congrArg (·.$raw : Market → UInt64) hF1
    dsimp only at hO hR
    obtain ⟨hGain, hLoss⟩ := sidePay_self _ _ (delta.toNat * K_SCALE.toNat) (congrArg UInt64.toNat hOi) hPos
    rw [← hO, ← hR] at hLoss
    apply UInt64.toNat_inj.mp
    rw [hK2, hK1, hGain, hLoss]
    omega))
/-- **F-11 (unreduced round trip, long side).** On a long side with `oiLong = rawBasisLong > 0`, a long
credit of `Δ` followed by a long debit of `Δ` (two compiled `applySidePay` executions) restores
`kLong` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiLong = (Market.read s mData).rawBasisLong)
    (hPos : 0 < (Market.read s mData).rawBasisLong.toNat) (hCredit : applySidePay mData true delta s = .ok () s1)
    (hDebit : applySidePay mData false delta s1 = .ok () s2) :
    (Market.read s2 mData).kLong = (Market.read s mData).kLong := by
  side_pay_roundtrip applySidePay_long_exact applySidePay_short_exact oiLong rawBasisLong
/-- **F-11 (reduced-side bounds, long side).** On a long side with `0 < oiLong ≤ rawBasisLong`, a long debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a long credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (hOiPos : 0 < (Market.read s mData).oiLong.toNat)
    (hRed : (Market.read s mData).oiLong.toNat ≤ (Market.read s mData).rawBasisLong.toNat)
    (hCredit : applySidePay mData true delta s = .ok () sC) (hDebit : applySidePay mData false delta s = .ok () sD) :
    (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) ≤
      ((Market.read s mData).kLong.toNat - (Market.read sD mData).kLong.toNat) *
      (Market.read s mData).rawBasisLong.toNat ∧
    ((Market.read s mData).kLong.toNat - (Market.read sD mData).kLong.toNat) *
      (Market.read s mData).rawBasisLong.toNat <
      (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) + (Market.read s mData).rawBasisLong.toNat ∧
    (Market.read sD mData).kLong.toNat ≤ (Market.read s mData).kLong.toNat ∧
    ((Market.read sC mData).kLong.toNat - (Market.read s mData).kLong.toNat) *
      (Market.read s mData).rawBasisLong.toNat ≤ (Market.read s mData).oiLong.toNat * (delta.toNat * K_SCALE.toNat) ∧
    (Market.read s mData).kLong.toNat ≤ (Market.read sC mData).kLong.toNat := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_long_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_short_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
/-- **F-11 (unreduced round trip, short side).** On a short side with `oiShort = rawBasisShort > 0`, a long
credit of `Δ` followed by a short debit of `Δ` (two compiled `applySidePay` executions) restores
`kShort` exactly. -/
theorem compiled_applySidePay_unreduced_roundtrip_short (mData delta : UInt64) (s s1 s2 : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0)
    (hOi : (Market.read s mData).oiShort = (Market.read s mData).rawBasisShort)
    (hPos : 0 < (Market.read s mData).rawBasisShort.toNat) (hCredit : applySidePay mData false delta s = .ok () s1)
    (hDebit : applySidePay mData true delta s1 = .ok () s2) :
    (Market.read s2 mData).kShort = (Market.read s mData).kShort := by
  side_pay_roundtrip applySidePay_short_exact applySidePay_long_exact oiShort rawBasisShort
/-- **F-11 (reduced-side bounds, short side).** On a short side with `0 < oiShort ≤ rawBasisShort`, a short debit
of `Δ` charges `c` k-units with `oi·ΔK ≤ c·raw < oi·ΔK + raw` (at least the exact economic delta
`oi·ΔK/raw`, at most one extra k-unit), and a short credit pays `g` k-units with `g·raw ≤ oi·ΔK`
(never more than the exact economic delta). -/
theorem compiled_applySidePay_reduced_bound_short (mData delta : UInt64) (s sC sD : SvmState)
    (hv : SpanValid mData Market.size) (hLo : 24 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hZ : delta ≠ 0) (hOiPos : 0 < (Market.read s mData).oiShort.toNat)
    (hRed : (Market.read s mData).oiShort.toNat ≤ (Market.read s mData).rawBasisShort.toNat)
    (hCredit : applySidePay mData false delta s = .ok () sC) (hDebit : applySidePay mData true delta s = .ok () sD) :
    (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) ≤
      ((Market.read s mData).kShort.toNat - (Market.read sD mData).kShort.toNat) *
      (Market.read s mData).rawBasisShort.toNat ∧
    ((Market.read s mData).kShort.toNat - (Market.read sD mData).kShort.toNat) *
      (Market.read s mData).rawBasisShort.toNat <
      (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) + (Market.read s mData).rawBasisShort.toNat ∧
    (Market.read sD mData).kShort.toNat ≤ (Market.read s mData).kShort.toNat ∧
    ((Market.read sC mData).kShort.toNat - (Market.read s mData).kShort.toNat) *
      (Market.read s mData).rawBasisShort.toNat ≤ (Market.read s mData).oiShort.toNat * (delta.toNat * K_SCALE.toNat) ∧
    (Market.read s mData).kShort.toNat ≤ (Market.read sC mData).kShort.toNat := by
  obtain ⟨-, hKC, -, -, -, -, -, -⟩ := applySidePay_short_exact mData delta s sC hv hLo hHi hZ hCredit
  obtain ⟨-, -, -, hKD, hLeD, -, -, -⟩ := applySidePay_long_exact mData delta s sD hv hLo hHi hZ hDebit
  exact sidePay_reduced _ _ _ _ _ _ hOiPos hRed hKC hKD hLeD
/-! ## Section F-09a: `handleCreateMarket` birth rules -/
/-- `k5MoveBps = 5·m + ⌈12·m² / 10⁴⌉`, exactly as `handleCreateMarket` computes it. -/
def k5MoveBps (m : Nat) : Nat := 5 * m + (m * m * 12 + 9999) / 10000
/-- `liqAtP5 = f + ⌈f · k5MoveBps m / 10⁴⌉` for `m = maxMoveBps`, `f = liqFeeBps`. -/
def liqAtP5 (m f : Nat) : Nat := f + (f * k5MoveBps m + 9999) / 10000
open Lean in
local elab "simplePrivate% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.SimpleOps
    (`Percolator.Core.SimpleOps ++ id.getId)))
private theorem createUnpack_pure (input : Ptr) : PureM (Lifecycle.CreateMarketAccs.unpack input) := by
  unfold Lifecycle.CreateMarketAccs.unpack
  exact PureM.bind (PeelFrameAuto.instUnpack4 input _).pureM fun _ => PureM.pure _
private theorem kernClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot getClockSlot getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]
private theorem pubkeyCopy_written {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) : ∃ k, t = writePubkey s dst k := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨⟨_, _, _, _⟩, rfl⟩
private theorem birthClock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (hLo : 41 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r t) :
    ∃ u, MemStackOr s u (fun _ => False) ∧ MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨value, u, clock, next⟩ := (bind_ok_iff ..).mp h
  obtain ⟨v, _, frame, stack, cont⟩ := AgaveAuto.step_getClockSlot hLo
    ((bind_ok_iff ..).mpr ⟨value, u, (kernClock_iff value s u).mp clock, next⟩)
  exact ⟨v, frame.to_memStackOr hHi, stack, cont⟩
private theorem createMarket_tail {mData ixPtr ixLen fundingCfg : UInt64} {sA s' : SvmState}
    (hv : SpanValid mData Market.size) (h : (do
      if ixLen >= 113 then Market.copy_rewardRecipient mData (ixPtr + 81)
      Market.set_fundingCfg mData fundingCfg
      if ixLen >= 155 then Market.copy_insuranceAuth mData (ixPtr + 123)
      if ixLen >= 187 then Market.copy_bufferAuth mData (ixPtr + 155)) sA = .ok () s') :
    ∃ v1 v3 v4, Market.read s' mData = { Market.read sA mData with
          rewardRecipient := v1, fundingCfg := fundingCfg, insuranceAuth := v3, bufferAuth := v4 } := by
  svm_symexec +split h
  all_goals exact ⟨readPubkey s' (mData + Market.rewardRecipientOff), readPubkey s' (mData + Market.insuranceAuthOff),
    readPubkey s' (mData + Market.bufferAuthOff), by svm_field_eq⟩
private theorem k5_toNat (m : UInt64) (hm : m.toNat ≤ 1500) :
    (5 * m + (m * m * 12 + 9999) / 10000).toNat = k5MoveBps m.toNat := by
  have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
  simp only [k5MoveBps, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]
  generalize m.toNat * m.toNat = q at *
  simp (disch := omega) only [Nat.mod_eq_of_lt]
private theorem liq_toNat (m f : UInt64) (hm : m.toNat ≤ 1500) (hf : f.toNat ≤ 10000) :
    (f + (f * (5 * m + (m * m * 12 + 9999) / 10000) + 9999) / 10000).toNat = liqAtP5 m.toNat f.toNat := by
  have hkb : k5MoveBps m.toNat ≤ 10200 := by
    have hmm : m.toNat * m.toNat ≤ 2250000 := Nat.mul_le_mul hm hm
    unfold k5MoveBps
    omega
  have hfk : f.toNat * k5MoveBps m.toNat ≤ 10000 * 10200 := Nat.mul_le_mul hf hkb
  rw [liqAtP5, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, k5_toNat m hm]
  simp only [UInt64.reduceToNat]
  generalize f.toNat * k5MoveBps m.toNat = q at *
  simp (disch := omega) only [Nat.mod_eq_of_lt]
private theorem condLoad64 {c : Prop} [Decidable c] {p off v : UInt64} {s t : SvmState}
    (h : (if c then loadU64 p off else (pure 0 : SolanaM UInt64)) s = .ok v t) :
    t = s ∧ v = (if c then s.readU64 (p + off) else 0) := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, loadU64_ok_iff, pure_ok_iff, and_comm] using h
private theorem condLoad16 {c : Prop} [Decidable c] {p off : UInt64} {v : UInt16} {s t : SvmState}
    (h : (if c then loadU16 p off else (pure 0 : SolanaM UInt16)) s = .ok v t) :
    t = s ∧ v = (if c then s.readU16 (p + off) else 0) := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, loadU16_ok_iff, pure_ok_iff, and_comm] using h
private theorem tradeSplit {c : Prop} [Decidable c] {a : SolanaM Unit} {b : SolanaM Bool}
    {cc : Bool → SolanaM Unit} {β : Type} {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (ha : PureM a) (hb : PureM b) (hcc : ∀ z, PureM (cc z))
    (h : (if c then (a >>= fun _ => b >>= fun z => cc z >>= fun r => jp r) else jp ()) s = .ok r s') :
    (c → a s = .ok () s ∧ ∃ z, b s = .ok z s ∧ cc z s = .ok () s) ∧ jp () s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨ha', h⟩ := bind_pureM_unit_ok ha h
    obtain ⟨z, hz, h⟩ := bind_pureM_ok hb h
    obtain ⟨hcz, h⟩ := bind_pureM_unit_ok (hcc z) h
    exact ⟨fun _ => ⟨ha', z, hz, hcz⟩, h⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun h' => absurd h' hc, h⟩
private theorem pureFundingCfg (cfg : UInt64) : PureM (Percolator.Core.Kernels.checkFundingCfg cfg) :=
  PureM.ite _ (fun _ => PureM.require _ _) (fun _ => PureM.pure _)
/-- Every birth-checked parameter written to a freshly created market (`Op 2`). All value links are
to the instruction bytes (`ix.ptr + off`) read in the pre-execution state `s`. -/
def BirthRules (s : SvmState) (ix : LeanSVM.ByteSlice) (m : Market) : Prop := m.markPrice = s.readU64 (ix.ptr + 1) ∧
  m.imBps = s.readU64 (ix.ptr + 9) ∧ m.mmBps = s.readU64 (ix.ptr + 17) ∧
  m.liqFeeBps = s.readU64 (ix.ptr + 25) ∧ m.tradeFeeBps = s.readU64 (ix.ptr + 33) ∧
  m.maxMoveBps = s.readU64 (ix.ptr + 41) ∧ m.maxOi = s.readU64 (ix.ptr + 49) ∧
  m.maxStaleness = s.readU64 (ix.ptr + 65) ∧ m.minMm = s.readU64 (ix.ptr + 73) ∧
  m.maxFrontBps = (if ix.len ≥ 123 then s.readU16 (ix.ptr + 121) else 0) ∧
  m.fundingCfg = (if ix.len ≥ 121 then s.readU64 (ix.ptr + 113) else 0) ∧
  0 < m.minMm.toNat ∧ m.maxFrontBps.toNat ≤ BPS_DEN.toNat ∧
  0 < m.markPrice.toNat ∧ m.markPrice.toNat ≤ MAX_PRICE.toNat ∧
  1 ≤ m.maxStaleness.toNat ∧ m.maxStaleness.toNat ≤ MAX_STALENESS.toNat ∧
  0 < m.mmBps.toNat ∧ m.mmBps.toNat < m.imBps.toNat ∧ m.imBps.toNat ≤ BPS_DEN.toNat ∧
  m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧ m.maxMoveBps.toNat ≤ 1500 ∧
  k5MoveBps m.maxMoveBps.toNat + liqAtP5 m.maxMoveBps.toNat m.liqFeeBps.toNat ≤ m.mmBps.toNat ∧
  m.mmBps.toNat + m.maxMoveBps.toNat ≤ m.imBps.toNat ∧
  m.tradeFeeBps.toNat ≤ 1000 ∧ (0 < m.tradeFeeBps.toNat → 113 ≤ ix.len.toNat) ∧
  0 < m.maxOi.toNat ∧ m.maxOi.toNat ≤ MAX_OI.toNat ∧ m.magic = MAGIC_MARKET ∧ m.status = STATUS_ACTIVE ∧
  m.adlLong = ADL_ONE ∧ m.adlShort = ADL_ONE ∧ m.kLong = K_ZERO ∧ m.kShort = K_ZERO ∧
  m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧
  m.totalPosPnl = 0 ∧ m.insurance = 0 ∧ m.insFronted = 0 ∧ m.buffer = 0
/-- **F-09 (birth rules).** A successful compiled `handleCreateMarket` writes a market whose every
risk parameter equals its instruction bytes and satisfies every birth check, starting at
`ADL_ONE`/`STATUS_ACTIVE` with zero OI, raw basis, PnL, insurance, fronted and buffer. -/
theorem handleCreateMarket_birth_rules (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.CreateMarketAccs.unpack input s = .ok (dex, mkt, mint, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        BirthRules s ix (Market.read s' (AccountView.dataPtr mkt))) := by
  unfold handleCreateMarket at h
  obtain ⟨⟨dex, mkt, mint, oracleAuth, ix, progId⟩, hU, h⟩ := bind_pureM_ok (createUnpack_pure input) h
  refine ⟨dex, mkt, mint, oracleAuth, ix, progId, hU, fun hv => ?_⟩
  svm_symexec h using [simplePrivate% checkFreshAccount]
  obtain ⟨fcfg, sa, hF, h⟩ := KernelSpecs.do_if_val_jp_ok h
  obtain ⟨rfl, hfcfg⟩ := condLoad64 hF
  obtain ⟨mfb, sb, hB, h⟩ := KernelSpecs.do_if_val_jp_ok h
  obtain ⟨rfl, hmfb⟩ := condLoad16 hB
  svm_symexec h
  obtain ⟨hTr, h⟩ := tradeSplit (PureM.require _ _) (PeelFrameAuto.pureM_pubkeyIsZero _) (fun z => PureM.require _ _) h
  svm_symexec h
  obtain ⟨_, h⟩ := bind_pureM_unit_ok (pureFundingCfg _) h
  svm_symexec h using [zeroWordsRun, birthClock]
  obtain ⟨v1, v3, v4, tailRead⟩ := createMarket_tail hv h
  obtain ⟨dk, _⟩ := pubkeyCopy_written hcopy
  obtain ⟨ok, _⟩ := pubkeyCopy_written hcopy_1
  have readMarket : Market.read sb₂₄ mkt.dataPtr =
      { Market.zero with
        magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := mfb,
        marketId := sb₁.readU64 (dex.dataPtr + Dex.nextMarketIdOff), dex := dk, oracleAuth := ok,
        markPrice := sb.readU64 (ix.ptr + 1), lastOracleSlot := sb₁₀.slot,
        maxStaleness := sb.readU64 (ix.ptr + 65), imBps := sb.readU64 (ix.ptr + 9),
        mmBps := sb.readU64 (ix.ptr + 17), liqFeeBps := sb.readU64 (ix.ptr + 25),
        tradeFeeBps := sb.readU64 (ix.ptr + 33), maxMoveBps := sb.readU64 (ix.ptr + 41),
        maxOi := sb.readU64 (ix.ptr + 49), minMm := sb.readU64 (ix.ptr + 73),
        adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO, kShort := K_ZERO } := by
    svm_struct_update
  rw [tailRead, readMarket]
  have hB10000 : BPS_DEN.toNat = 10000 := rfl
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt16.toNat_toUInt64, UInt64.reduceToNat, hB10000]
    at hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8
  have hk5 := k5_toNat (sb.readU64 (ix.ptr + 41)) (by omega)
  have hlq := liq_toNat (sb.readU64 (ix.ptr + 41)) (sb.readU64 (ix.ptr + 25)) (by omega) (by omega)
  rw [MathAuto.toNat_add_eq hadd, MathAuto.toNat_add_eq hadd_1, hk5, hlq] at hreq_7
  have hTrade : 0 < (sb.readU64 (ix.ptr + 33)).toNat → 113 ≤ ix.len.toNat := fun hpos => by
    simpa [UInt64.le_iff_toNat_le] using (require_ok_iff ..).mp (hTr (UInt64.lt_iff_toNat_lt.mpr hpos)).1
  unfold BirthRules
  dsimp only
  and_intros
  all_goals first | rfl | assumption | omega
/-! ## Section F-09b: `handleUpdateOracle` funding, snap and `k` direction -/
/-- The compiled `(netLong, netDelta)` of `handleUpdateOracle` (price move combined with funding). -/
def oracleNet (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 : UInt64) : Bool × UInt64 :=
  if newPrice > oldPrice then
    if fundE6 == 0 then (true, diff)
    else if fundSign != 0 then (true, diff + fundE6)
    else if diff >= fundE6 then (true, diff - fundE6)
    else (false, fundE6 - diff)
  else if oldPrice > newPrice then
    if fundE6 == 0 then (false, diff)
    else if fundSign == 0 then (false, diff + fundE6)
    else if diff >= fundE6 then (false, diff - fundE6)
    else (true, fundE6 - diff)
  else
    (fundSign != 0, fundE6)
/-- Exact `kLong`/`kShort` effect of the single combined `applySidePay` call of `handleUpdateOracle`:
nothing moves when `netDelta = 0`; otherwise the net winner side gains `gainK` and the loser side
is debited `lossK`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧ (netDelta ≠ 0 → netLong = true → kL.toNat = pre.kLong.toNat +
        gainK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kS.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false → kS.toNat = pre.kShort.toNat +
        gainK pre.oiShort.toNat pre.rawBasisShort.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      kL.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat (netDelta.toNat * K_SCALE.toNat) ≤ pre.kLong.toNat)
private theorem orc_unpack_pure (input : Ptr) : PureM (Lifecycle.UpdateOracleAccs.unpack input) := by
  unfold Lifecycle.UpdateOracleAccs.unpack
  exact PureM.bind (PeelFrameAuto.instUnpack2 input _).pureM fun _ => PureM.pure _
private def orcPrice (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 curSlot : UInt64) : SolanaM Unit := do
  let (netLong, netDelta) : Bool × UInt64 := oracleNet newPrice oldPrice diff fundSign fundE6
  if netDelta > 0 then
    applySidePay mData netLong netDelta
  Market.set_markPrice mData newPrice
  Market.set_lastOracleSlot mData curSlot
private def orcJoin (mData : Ptr) (newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot : UInt64) : SolanaM Unit := do
  let maxOiCur := if oiL > oiS then oiL else oiS
  if maxOiCur > 0 then
    let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
    SolanaM.require (decide (curNot ≤ MAX_MKT_NOTIONAL)) PErr.oiLimitExceeded
  orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot
private def orcLoaded (mData : Ptr)
    (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot lastSlot : UInt64) :
    SolanaM Unit := do
  let rawMaxMove ← Market.get_maxMoveBps mData
  let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
  let maxAllowed ← mulDiv64 oldPrice effMaxMove BPS_DEN
  SolanaM.require (decide (diff ≤ maxAllowed)) PErr.oracleClamp
  let fundingCfg ← Market.get_fundingCfg mData
  if fundingCfg == 0 then
    SolanaM.require (fundSign == 0 && fundE6 == 0) PErr.oracleClamp
  else
    let maxFundE6 := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
    let remBudget := maxAllowed - diff
    let dt := curSlot - lastSlot
    let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
    let maxFundDelta ←
      if dtCap == 0 || remBudget == 0 then pure 0
      else mulDiv64 oldPrice (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)
    let fundCap := if maxFundDelta < remBudget then maxFundDelta else remBudget
    SolanaM.require (decide (fundSign ≤ 1) && decide (fundE6 ≤ fundCap)) PErr.oracleClamp
  orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot
private theorem ca_price (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 curSlot : UInt64)
    (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcPrice mData newPrice oldPrice diff fundSign fundE6 curSlot s = .ok () s') : ∃ kL kS,
      Market.read s' mData =
        { Market.read s mData with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate (Market.read s mData) (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS := by
  unfold orcPrice at h
  generalize oracleNet newPrice oldPrice diff fundSign fundE6 = net at h ⊢
  obtain ⟨netLong, netDelta⟩ := net
  obtain ⟨s1, hSide, h⟩ := KernelSpecs.do_if_jp_ok h
  svm_symexec h
  have hS : Market.read s' mData = { Market.read s1 mData with markPrice := newPrice, lastOracleSlot := curSlot } := by
    svm_struct_update
  split at hSide
  · rename_i hn
    have hZ : netDelta ≠ 0 := fun hz => by simp [hz] at hn
    cases netLong
    all_goals
      obtain ⟨_, hGain, _, hLoss, hLe, hFrame, _, _⟩ := by
        first
        | exact applySidePay_short_exact mData netDelta s s1 hv (by omega) hHi hZ hSide
        | exact applySidePay_long_exact mData netDelta s s1 hv (by omega) hHi hZ hSide
      refine ⟨_, _, by rw [hS, ← hFrame], fun hz => absurd hz hZ, by simp_all, by simp_all⟩
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hSide
    have hz := Percolator.Core.Kernels.Specs.u64_eq_zero_of_not_pos ‹_›
    exact ⟨_, _, hS, fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hz h0, fun h0 => absurd hz h0⟩
private theorem ca_join (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 oiL oiS curSlot : UInt64)
    (s s' : SvmState) (hv : SpanValid mData Market.size) (hLo : 48 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : orcJoin mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot s = .ok () s') : ∃ kL kS,
      Market.read s' mData =
        { Market.read s mData with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate (Market.read s mData) (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS := by
  unfold orcJoin at h
  svm_symexec +split h
  · have hR : Market.read s₁ mData = Market.read s mData := by svm_frame_close
    unfold MathSpecs.StackStep at hstack
    rw [← hR]
    exact ca_price _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
  · exact ca_price _ _ _ _ _ _ _ _ _ hv (by omega) hHi h
private theorem min64_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat :=
  Percolator.Core.Kernels.Specs.minU_toNat a b
private theorem orc_cap_le (mfd rb f : UInt64) (h : f ≤ (if mfd < rb then mfd else rb)) : f ≤ rb := by
  have hNat := UInt64.le_iff_toNat_le.mp h
  rw [min64_toNat] at hNat
  exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans hNat (Nat.min_le_right ..))
set_option hygiene false in
private theorem ca_loaded (mData newPrice oldPrice diff : UInt64) (fundSign : UInt8)
    (fundE6 oiL oiS curSlot lastSlot : UInt64) (pre : Market) (s s' : SvmState) (hv : SpanValid mData Market.size)
    (hLo : 64 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRead : Market.read s mData = pre)
    (hOld : oldPrice = pre.markPrice) (hLast : lastSlot = pre.lastOracleSlot)
    (h : orcLoaded mData newPrice oldPrice diff fundSign fundE6 oiL oiS curSlot lastSlot s = .ok () s') :
    (∃ kL kS, Market.read s' mData =
        { pre with kLong := kL, kShort := kS, markPrice := newPrice, lastOracleSlot := curSlot } ∧
      KUpdate pre (oracleNet newPrice oldPrice diff fundSign fundE6).1
        (oracleNet newPrice oldPrice diff fundSign fundE6).2 kL kS) ∧ diff.toNat + fundE6.toNat ≤ pre.markPrice.toNat *
      (if curSlot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧ (pre.fundingCfg = 0 → fundSign = 0 ∧ fundE6 = 0) ∧
    (pre.fundingCfg ≠ 0 → fundSign ≤ 1) := by
  subst hRead hOld hLast
  unfold orcLoaded at h
  svm_symexec +split h
  all_goals
    unfold MathSpecs.StackStep at hstack
    have hR := ca_keep hv hHi hframe
    have hF := congrArg Market.fundingCfg (ca_keep hv hHi hF₁)
    obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
    rw [hR] at hP hK
    have hd := UInt64.le_iff_toNat_le.mp hreq
    have hcap : fundE6.toNat ≤ maxAllowed.toNat - diff.toNat := by
      first
      | simp only [hreq_1.2, UInt64.toNat_zero, Nat.zero_le]
      | rw [← MathAuto.toNat_sub_eq hd]
        exact UInt64.le_iff_toNat_le.mp (orc_cap_le _ _ _ hreq_1.2)
    rw [show s.readU64 (mData + Market.maxMoveBpsOff) = (Market.read s mData).maxMoveBps from rfl] at hmulDiv_2
    simp only [beq_iff_eq] at hmulDiv_2 ⊢
    refine ⟨⟨kL, kS, hP, hK⟩, by omega, ?_⟩
    first
    | exact ⟨fun _ => hreq_1, fun hne => absurd (hF.symm.trans hc) hne⟩
    | exact ⟨fun h0 => absurd (hF.trans h0) hc, fun _ => hreq_1.1⟩
/-- Every funding / snap / `k`-direction fact of a successful oracle step (`Op 4`), in terms of the
pre-state market `pre`, the post-state market `post` and the instruction bytes. -/
def OracleRules (s : SvmState) (ix : LeanSVM.ByteSlice) (pre post : Market) : Prop := pre.lastOracleSlot < s.slot ∧
  0 < (s.readU64 (ix.ptr + 1)).toNat ∧ s.readU64 (ix.ptr + 1) ≤ MAX_PRICE ∧
  post.markPrice = s.readU64 (ix.ptr + 1) ∧ post.lastOracleSlot = s.slot ∧
  -- (c) an empty market (all four OI / raw-basis counters zero) takes any price, with zero funding
  ((pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) →
    s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0) ∧
  -- (b) funding disabled ⇒ zero funding
  (pre.fundingCfg = 0 → s.readU8 (ix.ptr + 9) = 0 ∧ s.readU64 (ix.ptr + 10) = 0) ∧
  -- (a) combined price + funding cap on every non-empty market
  (¬ (pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0) →
    (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
      else pre.markPrice - s.readU64 (ix.ptr + 1)).toNat + (s.readU64 (ix.ptr + 10)).toNat ≤ pre.markPrice.toNat *
        (if s.slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
          else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧
    (pre.fundingCfg ≠ 0 → s.readU8 (ix.ptr + 9) ≤ 1)) ∧
  -- (d) `k` update direction / exact amounts
  KUpdate pre
    (oracleNet (s.readU64 (ix.ptr + 1)) pre.markPrice
      (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
        else pre.markPrice - s.readU64 (ix.ptr + 1))
      (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))).1
    (oracleNet (s.readU64 (ix.ptr + 1)) pre.markPrice
      (if s.readU64 (ix.ptr + 1) ≥ pre.markPrice then s.readU64 (ix.ptr + 1) - pre.markPrice
        else pre.markPrice - s.readU64 (ix.ptr + 1))
      (s.readU8 (ix.ptr + 9)) (s.readU64 (ix.ptr + 10))).2
    post.kLong post.kShort ∧
  -- everything else is untouched
  { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice, lastOracleSlot := pre.lastOracleSlot } = pre
/-- **F-09 (oracle funding & snap).** A successful compiled `handleUpdateOracle` caps price move plus
funding by the clamp, forces zero funding when funding is disabled or the market is empty, snaps the
mark to `newPrice`, and moves `kLong`/`kShort` exactly as the single combined `applySidePay` does. -/
theorem handleUpdateOracle_funding_and_snap (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → SpanValid ix.ptr ix.len →
        OracleRules s ix (Market.read s (AccountView.dataPtr mkt)) (Market.read s' (AccountView.dataPtr mkt))) := by
  have _ := hNe
  unfold handleUpdateOracle at h
  obtain ⟨⟨mkt, oracleAuth, ix, progId⟩, hUn, h⟩ := bind_pureM_ok (orc_unpack_pure input) h
  refine ⟨mkt, oracleAuth, ix, progId, hUn, fun hv hix => ?_⟩
  svm_symexec h using [birthClock]
  unfold MathSpecs.StackStep at hstack
  have hR : Market.read s₁ mkt.dataPtr = Market.read s mkt.dataPtr := by svm_frame_close
  have e1 : s₁.readU64 (ix.ptr + 1) = s.readU64 (ix.ptr + 1) := by svm_frame_close
  have e9 : s₁.readU8 (ix.ptr + 9) = s.readU8 (ix.ptr + 9) := by svm_frame_close
  have e10 : s₁.readU64 (ix.ptr + 10) = s.readU64 (ix.ptr + 10) := by svm_frame_close
  unfold OracleRules
  rw [← hR, ← e1, ← e9, ← e10]
  split at h
  · rename_i hE
    obtain ⟨hz, h⟩ := bind_require_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hz hE
    obtain ⟨kL, kS, hP, hK⟩ := ca_join _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) h
    rw [hP]
    exact ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, rfl, rfl, fun _ => hz, fun _ => hz,
      fun hn => absurd ⟨hE.1.1.1, hE.1.1.2, hE.1.2, hE.2⟩ hn, hK, rfl⟩
  · rename_i hE
    obtain ⟨⟨kL, kS, hP, hK⟩, hCap, hF0, hF1⟩ :=
      ca_loaded _ _ _ _ _ _ _ _ _ _ _ _ _ hv (by omega) (by omega) rfl rfl rfl h
    rw [hP]
    refine ⟨hreq_2, UInt64.lt_iff_toNat_lt.mp hreq_3.1, hreq_3.2, rfl, rfl, fun hz => absurd ?_ hE, hF0,
      fun _ => ⟨hCap, hF1⟩, hK, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hz.1, hz.2.1⟩, hz.2.2.1⟩, hz.2.2.2⟩
/-! ## Section F-08: compiled `handleLiquidate` -/
section Liquidation
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqPhases
  Percolator.Verify.TypedLiqMode1 LeanSVM.Verify.MathSpecs
/-- The exact compiled liquidation fee:
`min ⌊⌈closeEff · mark / POS_SCALE⌉ · liqFeeBps / BPS_DEN⌋ (freeCap + lockedMm)`. -/
def liqFeeExact (closeEff mark feeBps avail : Nat) : Nat :=
  min (((closeEff * mark + POS_SCALE.toNat - 1) / POS_SCALE.toNat * feeBps) / BPS_DEN.toNat) avail
private theorem cb_sEff {mData : Ptr} {side : UInt8} {rawB r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : sideEffQty mData side rawB s = .ok r s') :
    sideEffQty mData side rawB s = .ok r s' ∧ StackStep s s' 8 ∧ StepOK s s' 8 :=
  ⟨h, (sideEffQty_stepOK _ _ _ _ hSp h).1, sideEffQty_stepOK _ _ _ _ hSp h⟩
private theorem cb_mdc {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StackStep s s' 8 ∧ StepOK s s' 8 :=
  ⟨(mulDiv64Ceil_step hSp h).2.1, (mulDiv64Ceil_step hSp h).2.2.1, (mulDiv64Ceil_step hSp h).2.2⟩
private theorem cb_eqc {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 :=
  ⟨(effQtyCeil_spec hSp h).2.1, (effQtyCeil_spec hSp h).2⟩
private theorem cb_lcc {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 :=
  ⟨(legCloseCap_spec hSp h).2.1, (legCloseCap_spec hSp h).2⟩
private theorem cb_cmaf {eff oi raw mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') : StackStep s s' 16 ∧ StepOK s s' 16 :=
  ⟨(computeMarginWithAdlFloor_spec hSp h).2.1, (computeMarginWithAdlFloor_spec hSp h).2⟩
private theorem cb_postFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (hvm : SpanValid (AccountView.dataPtr mkt) Market.size)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock
      legMm shortfall mode side tail s0 = .ok () sPost) :
    (0 < shortfall.toNat ∨ freeCap.toNat + legLock.toNat + posPnl.toNat < legMm.toNat) ∧
    (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
      sideEffQty (AccountView.dataPtr mkt) side rawClose s0 = .ok closeEff sE ∧
      liqFee.toNat = liqFeeExact closeEff.toNat (Market.read s0 (AccountView.dataPtr mkt)).markPrice.toNat
        (Market.read s0 (AccountView.dataPtr mkt)).liqFeeBps.toNat (freeCap.toNat + legLock.toNat) ∧
      StepOK s0 sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧ tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [cb_sEff, cb_mdc, cb_eqc, cb_lcc, cb_cmaf]
  all_goals
    have st := hsideEffQty_2.trans hmulDiv64Ceil_2
    have md := (mulDiv64_step (StackStep.room_after (need := 8) (k := 16) (hSp.mono (by omega)) st.1) hmulDiv).2.2
    have hb := congrArg (·.liqFeeBps) (Market.read_eq_of_memStackOr hvm st.2.1 (fun _ _ h => h))
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hBlock, hTail⟩ := (bind_ok_iff ..).mp h
    have e := MathAuto.toNat_add_eq hadd
    have e1 := MathAuto.toNat_add_eq hadd_1
    refine ⟨hreq.imp u64_pos_iff.mp fun h => ?_, hreq_1.imp_right u64_pos_iff.mp, _, closeEff, s0₁, _, sFee,
      hsideEffQty, (minU_toNat _ _).trans ?_, ?_, hBlock, hTail⟩
    · have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rw [liqFeeExact, hmulDiv_2, show s0₂.readU64 _ = _ from hb, hmulDiv64Ceil_1, e]
      rfl
    · first
        | exact ((((st.trans md).trans heffQtyCeil_1).trans hlegCloseCap_1).trans hcomputeMarginWithAdlFloor_1)
        | exact (st.trans md).mono (by omega)
/-- The deterministic prefix of `handleLiquidate` up to the victim settle: every value (`mode`, `curSlot`,
`mid`, `slotIdx`, `shortfall`) and state (`sIn` after the clock read, `sSettle` after the settle) is named by
the execution equation of the compiled step that produces it. -/
def LiqSettled (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (slotIdx curSlot mid shortfall : UInt64) (sIn sSettle : SvmState) : Prop :=
  Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s ∧
  loadOptU8 slice.ptr slice.len 1 s = .ok mode s ∧ Percolator.Core.Kernels.getClockSlot s = .ok curSlot sIn ∧
  Market.get_marketId (AccountView.dataPtr mkt) sIn = .ok mid sIn ∧
  findLegLoop (AccountView.dataPtr victim) mid 0 sIn = .ok slotIdx sIn ∧
  Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx) sIn = .ok side sIn ∧
  settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle
/-- The prefix of `handleLiquidate` up to the end of the freshness loop (`LiqPrefix` without its fee/tail
conjunct): the compiled states `sIn` (after the clock read), `sSettle` (after the victim settle) and
`sFresh` (after the freshness loop) are named by their execution equations. -/
def LiqHead (input : Ptr) (s : SvmState)
    (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
    (sIn sSettle sD4 sFresh : SvmState) : Prop :=
  LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot mid
    shortfall sIn sSettle ∧
  Input.numAccounts input s = .ok n s ∧ checkDMP dex mkt victim pid s = .ok () s ∧
  Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s ∧
  checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s ∧
  requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s ∧
  mode ≤ 1 ∧ slotIdx.toNat < 8 ∧ side ≠ SIDE_FLAT ∧ 0 < rawB.toNat ∧ curSlot = s.slot ∧ Stk s sIn 40 ∧
  Stk sSettle sD4 48 ∧ StackRoom sD4 192 ∧
  checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sD4 = .ok () sFresh ∧
  Stk sSettle sFresh (48 + 192) ∧ StackStep s sFresh 336 ∧
  LiqKeeps (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) s sFresh
/-- Everything `liq_prefix_state_ext` adds to `LiqHead`: the unhealthy-victim trigger and the exact fee,
all read at the compiled states `sSettle` (settled leg) and `sFresh` (after the freshness loop). -/
def LiqExtras (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr) (mode side : UInt8)
    (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sSettle sFresh sPost : SvmState) : Prop :=
  (0 < shortfall.toNat ∨ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat <
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat) ∧
  (mode = 1 ∨ 0 < shortfall.toNat) ∧ ∃ (liqFee closeEff : UInt64) (sE sFeeIn sFee : SvmState),
    sideEffQty (AccountView.dataPtr mkt) side
      (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
      sFresh = .ok closeEff sE ∧
    liqFee.toNat = liqFeeExact closeEff.toNat (Market.read sFresh (AccountView.dataPtr mkt)).markPrice.toNat
      (Market.read sFresh (AccountView.dataPtr mkt)).liqFeeBps.toNat
      ((PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat) ∧
    StepOK sFresh sFeeIn 56 ∧ liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) slotIdx)
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
      (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
      tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
    liqTail dex mkt victim tokProg pid n shortfall mode side
      (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
      curSlot mid freshCtx slotIdx sFee = .ok () sPost
set_option hygiene false in
local macro "pureAuto" : tactic => `(tactic| repeat first
      | (with_reducible refine PureM.bind ?_ (fun _ => ?_))
      | (with_reducible apply PureM.ite <;> intro _)
      | (with_reducible exact PureM.loadU8 _ _) | (with_reducible exact PureM.loadU16 _ _)
      | (with_reducible exact PureM.loadU32 _ _) | (with_reducible exact PureM.loadU64 _ _)
      | (with_reducible exact PureM.rawLoadU8 _) | (with_reducible exact PureM.rawLoadU32 _)
      | (with_reducible exact PureM.rawLoadU64 _)
      | (with_reducible exact PureM.require _ _) | (with_reducible exact PureM.requireKeyEq _ _ _)
      | (with_reducible exact PureM.requireKeyNe _ _ _)
      | (with_reducible exact PureM.requireNonDup _ _) | (with_reducible exact PureM.requireWritable _ _)
      | (with_reducible exact PureM.requireSigner _ _)
      | (with_reducible exact PureM.pubkeyEq _ _) | (with_reducible exact PureM.dataLen _)
      | (with_reducible exact PureM.readDataU32 _ _)
      | (with_reducible exact PureM.checkedAdd64 _ _) | (with_reducible exact PureM.checkTokenProg _)
      | (with_reducible exact PureM.nextCursor _)
      | (with_reducible exact PureM.fail _) | (with_reducible exact PureM.pure _)
      | exact PureM.loadU8 _ _ | exact PureM.loadU16 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
      | exact PureM.requireNonDup _ _ | exact PureM.requireSigner _ _ | exact PureM.requireWritable _ _)
set_option hygiene false in
local macro "ppeel " h:ident " with " v:ident hk:ident " by " pu:term : tactic =>
  `(tactic| (obtain ⟨$v, _, $hk, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h
             have e := (PureM.eq_state $pu $hk).symm
             subst e))
/-- **F-08 / Cx6 (trigger and exact fee).** A successful compiled `handleLiquidate` (on valid accounts,
`hPF`) saw an unhealthy victim leg at the compiled settled state `sSettle` and charges exactly
`liqFeeExact`; the fee is the amount of the vault-signed SPL transfer in `liqFeeBlock`. The victim's side
also had strictly positive open interest in the entry market state (`#56 #10`: dead legs are rejected). -/
theorem handleLiquidate_trigger_and_exact_fee {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      LiqExtras dex mkt victim liqTok mint vault tokProg pid mode side n reqQty rawB slotIdx curSlot mid
        shortfall freshCtx sSettle sFresh sPost ∧
      0 < (if side = SIDE_LONG then (Market.read s (AccountView.dataPtr mkt)).oiLong
        else (Market.read s (AccountView.dataPtr mkt)).oiShort).toNat := by
  unfold Percolator.Core.TradeAndLiqOps.handleLiquidate at h
  ppeel h with accounts hParse by (liqUnpack_pure input)
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  ppeel h with n hn by (PureM.numAccounts input)
  ppeel h with mode hmode by (loadOptU8_pure _ _ _)
  passCheck h with hMode
  ppeel h with reqQty hq by (loadOptU64_pure _ _ _)
  ppeel h with u0 hDMP by (checkDMP_pure _ _ _ _)
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hParse hDMP
  ppeel h with u1 hMD by (requireDexM_pure _ _ _)
  ppeel h with u2 hPD by (requireDexP_pure _ _ _)
  ppeel h with u3 hVM by (vaultMint_pure _ _ _ _)
  ppeel h with u4 hKN by (PureM.requireKeyNe _ _ _)
  pb h
  passCheck h with hActive
  peel h with curSlot sIn hClock
  obtain ⟨cm, cs, cr⟩ := getClockSlot_stk (hSp.mono (by omega)) hClock
  have hIn : Stk s sIn 40 := ⟨cm, cs⟩
  ppeel h with u5 hOr by (oracleFresh_pure _ _)
  ppeel h with mid hMid by (by pureAuto)
  ppeel h with slotIdx hLoc by (findLegLoop_pureM _ _ _)
  passCheck h with hIndex
  ppeel h with u6 hLM by (legRequireMarket_pure _ _ _)
  ppeel h with side hSide by (by pureAuto)
  ppeel h with rawB hRaw by (by pureAuto)
  passCheck h with hOpen
  ppeel h with oiV hOiV by (by pureAuto)
  passCheck h with hLive
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  peel h with shortfall sSettle hSettle
  obtain ⟨hKS, hStS⟩ := settle_keeps pf hi curSlot (mode == 0) (cs.room_after (hSp.mono (by omega))) hSettle
  have hSpS : StackRoom sSettle 1952 := (cs.trans hStS).room_after (hSp.mono (by omega))
  read_step h by PortfolioHeader.get_capital_ok_iff .. as freeCap rfl
  read_step h by Leg.get_lockedMm_ok_iff .. as legLock rfl
  read_step h by Leg.get_cachedMm_ok_iff .. as legMm rfl
  read_step h by Leg.get_posPnl_ok_iff .. as posPnl rfl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
  svm_symexec +split h
  all_goals
    have hSetup : Stk sSettle sSettle₈ 48 := ⟨by svm_frame_close, hstack⟩
    have hSpD : StackRoom sSettle₈ 192 := StackStep.room_after (need := 192) (k := 48) (hSpS.mono (by omega)) hstack
    peel h with u13 sFresh hFresh
    obtain ⟨hlm, hls⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 false (by simpa using hSpD) hFresh
    have hFr : Stk sSettle sFresh (48 + 192) := hSetup.trans ⟨hlm, by simpa using hls⟩
    have hStAll : StackStep s sFresh 336 := StackStep.mono' (hIn.2.trans (hStS.trans hFr.2)) (by omega)
    have hSpF : StackRoom sFresh 64 := StackStep.room_after (need := 64) (k := 336) (hSp.mono (by omega)) hStAll
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
      curSlot, mid, shortfall, freshCtx, sIn, sSettle, sSettle₈, sFresh, ?_, ?_, ?_⟩
    · exact ⟨⟨hParse, hmode, hClock, hMid, hLoc, hSide, hSettle⟩, hn, hDMP, hMD, hPD, hVM, hKN,
        of_decide_eq_true hMode, hi, hOpen.1, UInt64.lt_iff_toNat_lt.mp hOpen.2, cr, hIn,
        hSetup, hSpD, hFresh, hFr, hStAll, (LiqKeeps.of_stk pf hIn).trans (hKS.trans (LiqKeeps.of_stk pf hFr))⟩
    · exact cb_postFresh dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid freshCtx slotIdx) hSpF pf.vm h
    · rw [← Market.read_eq_of_memStackOr pf.vm hIn.1 (fun _ _ h => h)]
      have hV := ((loadU64_ok_iff ..).mp hOiV).1
      have hPos := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLive)
      by_cases hl : side = SIDE_LONG <;> simp only [hl, beq_iff_eq, ↓reduceIte] at hV ⊢ <;> rwa [hV] at hPos
/-- **F-08 / Cx6 (healthy victims are rejected).** If the compiled prefix of `handleLiquidate` reaches
the settled state `sSettle` with `shortfall = 0` and `eq = freeCap + lockedMm + posPnl ≥ cachedMm`
(a healthy leg), then `handleLiquidate` returns an error. -/
theorem handleLiquidate_rejects_healthy_victim {input : Ptr} {s : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {mode side : UInt8} {slotIdx curSlot mid shortfall : UInt64} {sIn sSettle : SvmState}
    (hSet : LiqSettled input s dex mkt victim liqTok mint vault tokProg slice pid mode side slotIdx curSlot
      mid shortfall sIn sSettle) (hZero : shortfall = 0)
    (hHealthy : (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).cachedMm.toNat ≤
      (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat +
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).posPnl.toNat) :
    ∃ (code : UInt64) (st : SvmState), Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .err code st := by
  cases hres : Percolator.Core.TradeAndLiqOps.handleLiquidate input s with
  | err c st => exact ⟨c, st, rfl⟩
  | ok u sPost =>
    obtain ⟨dex', mkt', victim', liqTok', mint', vault', tokProg', slice', pid', mode', side', n', reqQty',
      rawB', slotIdx', curSlot', mid', shortfall', freshCtx', sIn', sSettle', sD4', sFresh', ⟨hS', _⟩, hExt, -⟩ :=
      handleLiquidate_trigger_and_exact_fee hSp hPF hres
    obtain ⟨hU', hMo', hCl', hMid', hFi', hSi', hSe'⟩ := hS'
    obtain ⟨hU, hMo, hCl, hMid, hFi, hSi, hSe⟩ := hSet
    have : sSettle' = sSettle ∧ slotIdx' = slotIdx ∧ shortfall' = shortfall ∧ victim' = victim := by
      grind only [SvmStep.ok.injEq, Prod.mk.injEq]
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    subst hZero
    have := hExt.1
    simp only [UInt64.toNat_zero, Nat.lt_irrefl, false_or] at this
    omega
open Percolator.Verify.TypedKernelInvPfl
/-- `ADL_MIN` healthy-leg invariant on one side. -/
def HealthyLeg (raw oi : UInt64) : Prop :=
  (raw = 0 ∧ oi = 0) ∨ (0 < raw.toNat ∧ ADL_MIN.toNat ≤ oi.toNat * ADL_ONE.toNat / raw.toNat)
/-- Active-market arm: the liquidated side's leg is healthy, and if any liquidated-side basis remains both sides are. -/
def ActArm (side : UInt8) (M' : Market) : Prop :=
  (if side == SIDE_LONG then HealthyLeg M'.rawBasisLong M'.oiLong else HealthyLeg M'.rawBasisShort M'.oiShort) ∧
  (0 < (if side == SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat →
    HealthyLeg M'.rawBasisLong M'.oiLong ∧ HealthyLeg M'.rawBasisShort M'.oiShort)
/-- Wind-down arm: status `WINDDOWN`, only the liquidated side's `rawBasis` dropped (by `rawClose`), the
opposite side's `oi` / `rawBasis` / `adl` untouched. -/
def WdArm (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop := M'.status = STATUS_WINDDOWN ∧
  (if side == SIDE_LONG then
    M'.oiShort = M.oiShort ∧ M'.rawBasisShort = M.rawBasisShort ∧ M'.adlShort = M.adlShort ∧
      M'.rawBasisLong = M.rawBasisLong - rawClose
   else
    M'.oiLong = M.oiLong ∧ M'.rawBasisLong = M.rawBasisLong ∧ M'.adlLong = M.adlLong ∧
      M'.rawBasisShort = M.rawBasisShort - rawClose)
/-- Post-state shape of the mode-0 ADL / wind-down tail, relative to the market `M` at tail entry. -/
def LiqTailPost (side : UInt8) (rawClose : UInt64) (M M' : Market) : Prop :=
  WdArm side rawClose M M' ∨ (M.status ≠ STATUS_WINDDOWN ∧ M'.status = M.status ∧ ActArm side M')
private theorem cb_adl {oi raw r : UInt64} {s s' : SvmState} (room : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  have h' := deriveAdlU64_spec room h
  ⟨h'.1, h'.2.2.1, h'.2.2.2.1⟩
private theorem cb_poi {a b c r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 a b c s = .ok r s') : StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) :=
  ⟨(proportionalOiForRawU64_spec hSp h).2.1, (proportionalOiForRawU64_spec hSp h).2.2.1⟩
private theorem cb_close {m : Ptr} {raw : UInt64} {side : UInt8} {s t : SvmState}
    (hv : SpanValid m Market.size) (room : StackRoom s 16) (status : (Market.read s m).status = STATUS_WINDDOWN)
    (h : (if side == SIDE_LONG then
      closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw true
    else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw true) s = .ok () t) :
    WdArm side raw (Market.read s m) (Market.read t m) ∧ StackStep s t 16 := by
  unfold WdArm closeSingleLegSide at *
  rw [← status]
  split at h
  all_goals
    rename_i hl
    simp only [hl, Bool.false_eq_true, ↓reduceIte]
    svm_symexec +split h using [cb_adl]
    all_goals
      refine ⟨?_, hstack.mono (by omega)⟩
      svm_pres_close
private theorem cb_healthy {oi mn eff raw a : UInt64} (hmn : mn.toNat ≤ oi.toNat) (hEff : eff.toNat ≤ mn.toNat)
    (hle : oi - eff ≤ raw)
    (ha : a.toNat = if raw = 0 ∨ raw ≤ mn - eff then 1000000000 else 1000000000 * (mn - eff).toNat / raw.toNat)
    (hchk : eff < mn → raw > 0 → ¬ a < ADL_MIN) (hlt : 0 < raw.toNat → eff < mn) : HealthyLeg raw (oi - eff) := by
  have e1 : (oi - eff).toNat = oi.toNat - eff.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have e2 : (mn - eff).toNat = mn.toNat - eff.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hEff)
  have h2 := UInt64.le_iff_toNat_le.mp hle
  rcases Nat.eq_zero_or_pos raw.toNat with hr | hr
  · exact Or.inl ⟨UInt64.toNat_inj.mp hr, UInt64.toNat_inj.mp (show (oi - eff).toNat = 0 by omega)⟩
  · refine Or.inr ⟨hr, ?_⟩
    have hA := Nat.le_of_not_lt (mt UInt64.lt_iff_toNat_lt.mpr (hchk (hlt hr) (u64_pos_iff.mpr hr)))
    change 1000000 ≤ (oi - eff).toNat * 1000000000 / raw.toNat
    change 1000000 ≤ a.toNat at hA
    split at ha
    · have := UInt64.le_iff_toNat_le.mp ((‹_ ∨ _›).resolve_left (fun h0 => by simp [h0] at hr))
      exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
    · exact Nat.le_trans (ha ▸ hA) (Nat.div_le_div_right (by omega))
private theorem cb_act {m : Ptr} (hv : SpanValid m Market.size) (side : UInt8) (rawClose : UInt64)
    {s1 s' : SvmState} (hSp : StackRoom s1 48) (h : adlActive m side rawClose s1 = .ok () s') :
    (WdArm side rawClose (Market.read s1 m) (Market.read s' m) ∨
      ((Market.read s' m).status = (Market.read s1 m).status ∧ ActArm side (Market.read s' m))) ∧
      StackStep s1 s' 40 := by
  unfold adlActive at h
  svm_symexec +split h using [cb_adl, cb_poi]
  rotate_right
  · simp only [beq_iff_eq] at hs1₆ hs1₇
    generalize s1.readU64 (m + Market.oiLongOff) = oiL at *
    generalize s1.readU64 (m + Market.oiShortOff) = oiS at *
    generalize hmn : (if oiL < oiS then oiL else oiS) = mn at *
    generalize heff : (if a < mn then a else mn) = eff at *
    generalize s1.readU64 (m + Market.rawBasisLongOff) - (if side = SIDE_LONG then rawClose else 0) = rL at *
    generalize s1.readU64 (m + Market.rawBasisShortOff) - (if side = SIDE_SHORT then rawClose else 0) = rS at *
    obtain ⟨hst, hL, hS, hRL, hRS⟩ : (Market.read s' m).status = (Market.read s1 m).status ∧
        (Market.read s' m).oiLong = oiL - eff ∧ (Market.read s' m).oiShort = oiS - eff ∧
        (Market.read s' m).rawBasisLong = rL ∧ (Market.read s' m).rawBasisShort = rS := by svm_pres_close
    refine ⟨Or.inr ⟨hst, ?_⟩, hstack⟩
    have e1 : mn.toNat = min oiL.toNat oiS.toNat := hmn ▸ minU_toNat oiL oiS
    have e2 : eff.toNat = min a.toNat mn.toNat := heff ▸ minU_toNat a mn
    have HL := cb_healthy (oi := oiL) (by omega) (by omega) hreq.1 hderiveAdlU64_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩))
    have HS := cb_healthy (oi := oiS) (by omega) (by omega) hreq.2 hderiveAdlU64_1_1
      (fun h1 h2 h3 => hc (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩))
    have hsame : 0 < (if side = SIDE_LONG then rL else rS).toNat → eff < mn := fun hp =>
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne (by omega) fun he =>
        hc (Or.inl ⟨UInt64.toNat_inj.mp he, u64_pos_iff.mpr hp⟩))
    rw [ActArm, hL, hS, hRL, hRS]
    by_cases hSL : side = SIDE_LONG <;> simp only [hSL, beq_iff_eq, ↓reduceIte] at hsame ⊢
    · exact ⟨HL hsame, fun hp => ⟨HL hsame, HS fun _ => hsame hp⟩⟩
    · exact ⟨HS hsame, fun hp => ⟨HL fun _ => hsame hp, HS hsame⟩⟩
  all_goals
    have hW : Market.read s1₄ m = {Market.read s1 m with status := STATUS_WINDDOWN} := by svm_pres_close
    obtain ⟨hWd, hk⟩ := cb_close (side := side) (t := s') hv
      (StackStep.room_after (need := 16) (hSp.mono (by omega)) hstack) (by rw [hW]) (by simpa [hc_1] using h)
    rw [hW] at hWd
    exact ⟨Or.inl hWd, hstack.trans hk⟩
private theorem cb_dfTail {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {rawClose curSlot : UInt64} {s s' : SvmState} (hSp : StackRoom s 40)
    (h : (do debitLegRaw m p slotIdx rawClose curSlot
             freeLegIfEmpty p slotIdx : SolanaM Unit) s = .ok () s') :
    ∃ a, Market.read s' m = { Market.read s m with activeLegs := a } := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, -, ⟨a, hM1⟩, -⟩ := debitLegRaw_preserves_inv pf hi s s1 hSp hk1
  exact ⟨a, ((freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2).2.2.2.1).trans hM1⟩
private theorem cb_mode0 {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqTailPost side rawClose (Market.read s m) (Market.read s' m) := by
  unfold mode0Phase at h
  read_step h by Market.get_status_ok_iff .. as st rfl
  by_cases hw : (Market.read s m).status = STATUS_WINDDOWN
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨u, sB, hClose, h⟩ := KernelSpecs.do_if_val_jp_ok h
    obtain ⟨hWd, hk⟩ := cb_close pf.vm (hSp.mono (by omega)) hw hClose
    obtain ⟨a, hM⟩ := cb_dfTail pf hi (StackStep.room_after (need := 40) (hSp.mono (by omega)) hk) h
    rw [hM]
    exact Or.inl hWd
  · simp only [beq_iff_eq, hw, ↓reduceIte] at h
    peel h with _ sB hkc
    obtain ⟨hA, stB⟩ := cb_act pf.vm side rawClose (hSp.mono (by omega)) hkc
    obtain ⟨a, hM⟩ := cb_dfTail pf hi (StackStep.room_after (need := 40) (hSp.mono (by omega)) stB) h
    rw [hM]
    exact hA.imp id fun h => ⟨hw, h⟩
/-- **Issue #46 (compiled `handleLiquidate`, mode 0): the ADL floor is never violated on a live market.**
For a successful compiled `handleLiquidate` with `mode = 0`, let `M` be the market at the tail entry `sFee`
(after the vault-signed fee CPI) and `M'` the market at `sPost`. Then, with `rawClose` the exact compiled close
quantity (`liqRawClose`), either
* `WdArm`: the market is `STATUS_WINDDOWN` and **only the liquidated leg** was closed (`closeSingleLegSide`,
  `rawBasis` of the liquidated side dropped by exactly `rawClose`; the opposite side's `oi` / `rawBasis` / `adl`
  are untouched — nothing is snapped to `0`), or
* `ActArm` (market not wound down, `status' = status`): the liquidated side satisfies the `ADL_MIN` healthy-leg
  invariant (`rawBasis = 0 ∧ oi = 0`, or `rawBasis > 0 ∧ oi · ADL_ONE / rawBasis ≥ ADL_MIN`), so a healthy
  same-side leg is never zeroed or made dead; and whenever any liquidated-side `rawBasis` remains, **both** sides
  satisfy the invariant.
The second conjunct specialises this to `M.status = STATUS_ACTIVE` (`status' = STATUS_ACTIVE`).
Scope (honest): the opposite side is *not* guarded when the liquidation drains the liquidated side completely
(`eff = minOi ∧ sameSideRem = 0`): the compiled code then stores `oiOpp − minOi` with `rawOpp` untouched, which can
leave `rawOpp > 0 ∧ oiOpp = 0` (the designed full-ADL path to a dead leg, cleared by Op 13). The stack premise
`StackRoom sFee 128` and the tail-entry status `M.status = STATUS_ACTIVE` are premises because the fee CPI is
opaque here. `ADL_ONE = 10⁹` is the ADL scale (`Layout.lean`). -/
theorem handleLiquidate_active_preserves_adl_min_or_winddown {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx rawClose : UInt64)
      (sIn sSettle sD4 sFresh sFee : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧
      rawClose = liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
        (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB ∧
      liqTail dex mkt victim tokProg pid n shortfall mode side rawClose curSlot mid freshCtx slotIdx sFee =
        .ok () sPost ∧ (mode = 0 → StackRoom sFee 128 →
        LiqTailPost side rawClose (Market.read sFee (AccountView.dataPtr mkt))
          (Market.read sPost (AccountView.dataPtr mkt)) ∧
        ((Market.read sFee (AccountView.dataPtr mkt)).status = STATUS_ACTIVE →
          WdArm side rawClose (Market.read sFee (AccountView.dataPtr mkt))
            (Market.read sPost (AccountView.dataPtr mkt)) ∨
          ((Market.read sPost (AccountView.dataPtr mkt)).status = STATUS_ACTIVE ∧
            ActArm side (Market.read sPost (AccountView.dataPtr mkt))))) := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, hExt, -⟩ :=
    handleLiquidate_trigger_and_exact_fee hSp hPF h
  obtain ⟨-, -, liqFee, closeEff, sE, sFeeIn, sFee, -, -, -, -, hTail⟩ := hExt
  obtain ⟨⟨hU, -⟩, -, hDMP, -, -, -, -, -, hi, -⟩ := id hHead
  refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, slotIdx,
    curSlot, mid, shortfall, freshCtx, _, sIn, sSettle, sD4, sFresh, sFee, hHead, rfl, hTail, ?_⟩
  intro hm0 hRoom
  subst hm0
  rw [liqTail_mode0 dex mkt victim tokProg pid n shortfall 0 side _ curSlot mid freshCtx slotIdx (by decide)] at hTail
  have hP := cb_mode0 (hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP) hi side _ curSlot hRoom hTail
  exact ⟨hP, fun ha => hP.imp id fun h => ⟨h.2.1.trans ha, h.2.2⟩⟩
end Liquidation
/-! ### Op 12 anti-selective liquidation: siblings are fresh -/
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Verify.TypedLiqMode1 LeanSVM.Verify.MathSpecs
  Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedTradeWire3 Percolator.Verify.TypedKernelInvPfl
/-- **F-08 (Op 12 anti-selective liquidation).** On a successful compiled `handleLiquidate` over
valid accounts, every *other* open leg `j ≠ slotIdx` of the victim's portfolio — read from the
**pre-execution** memory `s` — was refreshed in the current slot: `lastRefreshSlot = curSlot`.
(The freshness loop ran on the post-settle state `sD4`, so the sibling bytes are carried back to `s`
through the stack-only prefix, the settle's `Wall` footprint and the stack-only setup.) -/
theorem op12_anti_selective_sibling_fresh {input : Ptr} {s sPost : SvmState} (hSp : StackRoom s 2048)
    (hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) s → checkDMP dex mkt victim pid s = .ok () s →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim))
    (h : Percolator.Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (mode side : UInt8) (n rawB slotIdx curSlot mid shortfall freshCtx : UInt64) (sIn sSettle sD4 sFresh : SvmState),
      LiqHead input s dex mkt victim liqTok mint vault tokProg slice pid mode side n rawB slotIdx
        curSlot mid shortfall freshCtx sIn sSettle sD4 sFresh ∧ ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).active ≠ 0 →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).side ≠ SIDE_FLAT →
        (Leg.read s (legPtrAt (AccountView.dataPtr victim) j)).lastRefreshSlot = curSlot := by
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, -, rawB, slotIdx, curSlot, mid,
    shortfall, freshCtx, sIn, sSettle, sD4, sFresh, hHead, -⟩ := handleLiquidate_trigger_and_exact_fee hSp hPF h
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHead, fun j hj hne => ?_⟩
  obtain ⟨⟨hU, -, -, -, -, -, hSe⟩, -, hDMP, -, -, -, -, -, hi, -, -, -, hIn, hSetup, hRoomD4, hFreshEq, -⟩ := hHead
  have pf := hPF dex mkt victim liqTok mint vault tokProg slice pid hU hDMP
  obtain ⟨_, _, _, _, c, -⟩ := Percolator.Verify.TypedTradeWire1.o10_core pf hi curSlot (mode == 0) sIn sSettle
    shortfall rfl rfl rfl rfl (StackStep.room_after (need := 40 + 8 + 8) (hSp.mono (by omega)) hIn.2) hSe
  have e := (Leg.read_eq_of_memStackOr (pf.leg hj).vl hSetup.1 fun _ _ h => h).trans
    ((Ctx.other_leg pf hi hj (Ne.symm hne) c).trans (Leg.read_eq_of_memStackOr (pf.leg hj).vl hIn.1 fun _ _ h => h))
  rw [← e]
  exact Percolator.Verify.TypedTradeAndLiqSpecs.checkAllLegsFreshLoop_snapshot
    (Percolator.Verify.TypedKernelInvPfl.portfolio_frame pf.vp) hRoomD4 hFreshEq j hj
/-! ## Section F-12: Op 23 (`TradeWithMatcher`) and Op 11 (`Trade`) -/
/-- Per-leg facts of the Op 23 settlement loop, read at the loop's visit state `s`:
the instruction bytes `(mode, takerIsLong, maxQty, limitPrice)` of leg `i`, the economic direction
`buy` derived from them, and the matcher's returned `(execPrice, fillQty)`. -/
def MatcherLegFacts (s : SvmState) (ctx : Ptr) (i : UInt64) : Prop :=
  0 < (s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)).toNat ∧
  s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0) ≤ MAX_PRICE ∧
  0 < (s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)).toNat ∧ s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8) ≤
    s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 2)) ∧
  (s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≠ 0 → (if (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) != 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) ||
        (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) == 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) == 0) then (1 : UInt8) else 0) ≠ 0 →
    s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0) ≤ s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10))) ∧
  (s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≠ 0 → (if (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) != 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) != 0) ||
        (s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18)) == 1 &&
          s.readU8 (s.readU64 (ctx + 0) + (2 + i * 18 + 1)) == 0) then (1 : UInt8) else 0) = 0 →
    s.readU64 (s.readU64 (ctx + 0) + (2 + i * 18 + 10)) ≤ s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0))
/-- The statement of one loop step (see `settleMatcherOffersLoop_leg_step`). -/
def MatcherLoopStep (dData takerData lpData ctx : Ptr) (i : UInt64) (s post : SvmState) : Prop :=
  ((i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → MatcherLegFacts s ctx i ∧ ∃ sNext : SvmState,
        (let argsBuf := s.readU64 (ctx + 32)
         let ixPtr := s.readU64 (ctx + 0)
         let mode := s.readU8 (ixPtr + (2 + i * 18))
         let takerIsLong := s.readU8 (ixPtr + (2 + i * 18 + 1))
         let limitPrice := s.readU64 (ixPtr + (2 + i * 18 + 10))
         let mkt := s.readU64 (s.readU64 (ctx + 8) + i * 8)
         let execPrice := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 0)
         let fillQty := s.readU64 (s.readU64 (ctx + 16) + 16 + i * 16 + 8)
         let sA := ((((s.writeU64 (argsBuf + 0) (AccountView.keyPtr mkt)).writeU64 (argsBuf + 8)
           mode.toUInt64).writeU8 (argsBuf + 9) (if limitPrice != 0 then 1 else 0)).writeU64
           (argsBuf + 16) fillQty).writeU64 (argsBuf + 24) execPrice
         (mode = 4 ∧ tradeNettedCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext) ∨
         (mode ≠ 4 ∧ tradeCore dData (AccountView.dataPtr mkt)
            (if takerIsLong != 0 then takerData else lpData)
            (if takerIsLong != 0 then lpData else takerData) argsBuf sA = .ok () sNext)) ∧
        settleMatcherOffersLoop dData takerData lpData ctx (i + 1) sNext = .ok () post) ∧
    (¬ (i < MAX_LEGS ∧ i < s.readU64 (ctx + 24)) → post = s)
/-- **One step of the Op 23 settlement loop.** If the loop runs from visit state `s` and leg `i` is
inside the loop guard, then leg `i`'s matcher quote satisfies `MatcherLegFacts`, and `tradeCore`
(`tradeNettedCore` for `mode = 4`) is called on the exact argument buffer
`[mktKey, mode, allowWideClose = (limitPrice ≠ 0), qty = fillQty, execPrice]`; the rest of the loop
runs from the state that call produced. -/
theorem settleMatcherOffersLoop_leg_step {dData takerData lpData ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dData takerData lpData ctx i s = .ok () post) :
    MatcherLoopStep dData takerData lpData ctx i s post := by
  unfold MatcherLoopStep
  rw [settleMatcherOffersLoop] at h
  svm_symexec +split h using [TypedTradeAndLiqSpecs.matcherLeg_valid]
  rotate_left 2
  · exact ⟨fun hh => absurd hh.2 hc_1, fun _ => hpost⟩
  · exact ⟨fun hh => absurd hh.1 hc, fun _ => hpost⟩
  all_goals
    obtain ⟨⟨⟩, sN, hT, hN⟩ := (bind_ok_iff ..).mp h
    subst hs₆ hs₅ hs₄ hs₃ hs₂ s₁
    obtain ⟨rfl, rfl⟩ : execPrice = _ ∧ fillQty = _ := ⟨hvalidateMatcherLeg_1, hvalidateMatcherLeg_2⟩
    refine ⟨fun _ => ⟨⟨UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_3, hvalidateMatcherLeg_4,
      UInt64.lt_iff_toNat_lt.mp hvalidateMatcherLeg_5, hvalidateMatcherLeg_6, by simpa using hvalidateMatcherLeg_7,
      by simpa using hvalidateMatcherLeg_8⟩, sN, ?_, hN⟩, fun hn => absurd ⟨hc, hc_1⟩ hn⟩
    first | exact Or.inl ⟨hc_2, hT⟩ | exact Or.inr ⟨hc_2, hT⟩
private theorem cc_twmUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := ⟨PureM.bind (PeelFrameAuto.instUnpack6 input _).pureM fun _ => PureM.pure _⟩) h
private theorem cc_clock {β : Type} {f : UInt64 → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.getClockSlot >>= f) s = .ok r s') : (LeanSVM.getClockSlot >>= f) s = .ok r s' := by
  obtain ⟨v, t, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (bind_ok_iff ..).mpr ⟨v, t, (kernClock_iff v s t).mp h1, h2⟩
private theorem cc_prep {β : Type} {a b i : Ptr} {f : Ptr → SolanaM β} {s s' : SvmState} {r : β}
    (h : (prepMatcherOffersLoop a b i >>= f) s = .ok r s') :
    ∃ x t, prepMatcherOffersLoop a b i s = .ok x t ∧ f x t = .ok r s' := (bind_ok_iff ..).mp h
/-- **F-12 (Op 23 binds `limit` and `buy`).** A successful compiled `handleTradeWithMatcher` unpacks its
accounts, bounds `k` by the instruction byte, validates the matcher header (`afterCpi`, the state after the
matcher CPI, is tied through `validateMatcherHeader`), writes the settlement context
`ctxBuf = s.stackSp − 40 − 64 − 416 − 56` (`+0 = ix.ptr`, `+16 = matcher data`, `+24 = k`) and runs the
loop from `settlePre`. Because `settlePre.readU64 (ctxBuf + 24) = k ≥ 1`, leg `0` runs, and
`MatcherLoopStep` (proved by `settleMatcherOffersLoop_leg_step` for *every* visit state of the loop)
gives, per leg, the instruction-byte-derived `buy` direction, `execPrice` respecting `limitPrice`
(`buy → execPrice ≤ limitPrice`, `¬buy → execPrice ≥ limitPrice`, when `limitPrice ≠ 0`),
`0 < fillQty ≤ maxQty`, `0 < execPrice ≤ MAX_PRICE`, and the exact `tradeCore` argument buffer. -/
theorem handleTradeWithMatcher_binds_limit_and_buy {input : Ptr} {s post : SvmState}
    (hLo : 700 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : handleTradeWithMatcher input s = .ok () post) :
    ∃ (dex taker owner lp prog mctx : AccountView) (n first : UInt64) (ix : LeanSVM.ByteSlice)
      (pid : Ptr) (oix : LeanSVM.ByteSlice) (oprog : Ptr) (k : UInt64) (ctxBuf : Ptr)
      (afterCpi hdrSt settlePre : SvmState), Input.parseIxOnly input s = .ok (n, first, ix, pid) s ∧
      k = (s.readU8 (ix.ptr + 1)).toUInt64 ∧ 1 ≤ k ∧ k ≤ MAX_LEGS ∧
      Percolator.Core.TradeAndLiqOps.TradeWithMatcherPrefixAccs.unpack input s =
        .ok (dex, taker, owner, lp, prog, mctx, oix, oprog) s ∧ validateMatcherHeader (AccountView.dataPtr mctx)
        (s.readU64 (AccountView.dataPtr mctx + MatcherRetHeader.seqOff) + 1) afterCpi = .ok () hdrSt ∧
      ctxBuf = s.stackSp - 40 - 64 - 416 - 56 ∧ settlePre.readU64 (ctxBuf + 0) = ix.ptr ∧
      settlePre.readU64 (ctxBuf + 16) = AccountView.dataPtr mctx ∧
      settlePre.readU64 (ctxBuf + 24) = k ∧ (0 : UInt64) < settlePre.readU64 (ctxBuf + 24) ∧
      MatcherLoopStep (AccountView.dataPtr dex) (AccountView.dataPtr taker) (AccountView.dataPtr lp)
        ctxBuf 0 settlePre post ∧ settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) ctxBuf 0 settlePre = .ok () post := by
  unfold handleTradeWithMatcher at h
  svm_symexec +split h using [cc_twmUnpack, Percolator.Core.Kernels.pubkeyIsZero, cc_clock, cc_prep,
    LeanSVM.Verify.isNonDupAcc]
  all_goals
    peel h with _ afterCpi hCpi
    peel h with _ hdrSt hHeader
    iterate 8 psk h
    svm_symexec h
    obtain ⟨-, hSpCk, -⟩ := getClockSlot_ok_spec _ s _ (by omega) hNe hgetClockSlot
    have hCtx : ctxBuf = s.stackSp - 40 - 64 - 416 - 56 := by simp only [*, withStackSp_stackSp]
    have hNW : ctxBuf.toNat + 40 ≤ 2 ^ 64 := hCtx ▸ by u64_arith
    have rb : w₅.readU64 (ctxBuf + 24) = (s.readU8 (ix.ptr + 1)).toUInt64 := by svm_frame_close
    refine ⟨_, _, _, _, _, _, n, _, ix, progId, _, _, _, ctxBuf, afterCpi, hdrSt, w₅, hparse, rfl, hreq_1.1, hreq_1.2,
      hunpack, hHeader, hCtx, ?_, ?_, rb, rb ▸ UInt64.lt_of_lt_of_le (by decide) hreq_1.1,
      settleMatcherOffersLoop_leg_step h, h⟩
    all_goals svm_frame_close
/-- Exact compiled trade-fee formula (`computeMarginReq`): `⌈⌈qty·mark / POS_SCALE⌉ · bps / BPS_DEN⌉`
(and `0` for a zero quantity). -/
theorem computeMarginReq_exact (effQty markPrice bps r : UInt64) (s s' : SvmState)
    (hsp : 16 ≤ s.stackSp.toNat) (h : computeMarginReq effQty markPrice bps s = .ok r s') : (effQty = 0 ∧ r = 0) ∨
    (effQty ≠ 0 ∧ r.toNat = (((effQty.toNat * markPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat) * bps.toNat +
        BPS_DEN.toNat - 1) / BPS_DEN.toNat) := by
  unfold computeMarginReq at h
  svm_symexec +split h
  · exact Or.inl ⟨hc, hret⟩
  · exact Or.inr ⟨hc, by rw [hret, hmulDiv_2_1, hmulDiv_2]⟩
/-- Exact compiled spread clamp (`applyExecSpread` with `clampSpread = true`): a successful call with a
non-zero `execPrice ≠ markPrice` satisfies `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`,
with `markP`, `imBps`, `mmBps` read from the market at the call state `s`. -/
theorem applyExecSpread_clamp_band (mData fL fS qty execPrice : UInt64) (s s' : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (h : applyExecSpread mData fL fS qty execPrice true s = .ok () s') :
    execPrice = 0 ∨ execPrice = (Market.read s mData).markPrice ∨
    (if execPrice > (Market.read s mData).markPrice then execPrice - (Market.read s mData).markPrice
      else (Market.read s mData).markPrice - execPrice).toNat ≤ (Market.read s mData).markPrice.toNat *
        ((Market.read s mData).imBps - (Market.read s mData).mmBps).toNat / BPS_DEN.toNat := by
  unfold applyExecSpread at h
  by_cases h0 : execPrice = 0
  · exact Or.inl h0
  by_cases h2 : execPrice = (Market.read s mData).markPrice
  · exact Or.inr (Or.inl h2)
  simp only [beq_iff_eq, h0, ↓reduceIte] at h
  read_step h by Market.get_markPrice_ok_iff .. as markP rfl
  simp only [h2, ↓reduceIte] at h
  read_step h by Market.get_imBps_ok_iff .. as imB rfl
  read_step h by Market.get_mmBps_ok_iff .. as mmB rfl
  peel h with maxSlip s4 h5
  obtain ⟨-, hq, _, _⟩ := mulDiv64_lift hsp h5
  exact Or.inr (Or.inr (hq ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true (bind_require_ok h).1)))
private theorem cc_tradeUnpack {input : Ptr} {β : Type} {f : _ → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input >>= f) s = .ok r s') :
    ∃ n, Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s = .ok n s ∧ f n s = .ok r s' := by
  refine SvmPeel.bind_pureM_ok (hm := ⟨?_⟩) h
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack
  refine PureM.bind (PureM.parse6 input) fun ⟨_, _, _, _, _, _, _, _⟩ => ?_
  exact PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.requireNonDup _ _) fun _ =>
    PureM.bind (PureM.requireNonDup _ _) fun _ => PureM.bind (PureM.resolveDup _ _ _ _) fun _ => PureM.pure _
/-- **F-12 (Op 11, argument wiring only — no band, no fee bound).** A successful compiled `handleTrade` reads
`mode`, `qty`
and `execPrice` from the instruction bytes (`execPrice = 0` when the instruction is shorter than 18 bytes,
which disables the spread), rejects `execPrice > MAX_PRICE`, and calls `tradeCore`
(`tradeNettedCore` for `mode = 4`) on an argument buffer carrying `allowWideClose = 1`,
`qty` and `execPrice`. Hence `applyExecSpread` is invoked with `clampSpread = false` in mode 1
(`allowWideClose ≠ 0`), and with the default clamp (`applyExecSpread_clamp_band`) in the open and
hand-off arms; the fee is `computeMarginReq` (`computeMarginReq_exact`). This theorem itself states only the
argument buffer wiring and the dispatch to `tradeCore` / `tradeNettedCore`; the band and fee facts are the
separate theorems named above. -/
theorem handleTrade_arg_wiring {input : Ptr} {s post : SvmState}
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧ 10 ≤ ix.len.toNat ∧ args = s.stackSp - 8 - 40 - 40 ∧
      (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ≤ MAX_PRICE ∧
      sA.stackSp = args ∧ sA.readU8 (args + 8) = s.readU8 (ix.ptr + 1) ∧
      sA.readU8 (args + 9) = 1 ∧ sA.readU64 (args + 16) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + 24) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧ ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨ (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) := by
  unfold handleTrade at h
  svm_symexec +split h using [cc_tradeUnpack]
  all_goals
    have hB : args = s.stackSp - 8 - 40 - 40 := by simp only [*, writeU64_stackSp, withStackSp_stackSp]
    have hNW : args.toNat + 40 ≤ 2 ^ 64 := hB ▸ by u64_arith
    have hM : s₁₁.readU8 (args + 8) = s.readU8 (ix.ptr + 1) := by
      simp [hs₁₁, SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        UInt64.add_assoc]
    refine ⟨_, _, _, _, _, _, _, _, args, s₁₅, hunpack, UInt64.le_iff_toNat_le.mp hreq, hB,
      by simpa only [hc, ↓reduceIte] using hreq_1, by simp only [*, writeU64_stackSp, writeU8_stackSp,
        withStackSp_stackSp], hM ▸ by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_, ?_⟩
    · simp only [hc, ↓reduceIte]
      svm_frame_close
    · first | exact Or.inl ⟨hc_2, h⟩ | exact Or.inr ⟨hc_2, h⟩
/-! ### `tradeCore` open arm (`mode = 0`): the exec-price spread clamp -/
/-- The open-arm (`mode = 0`) spread facts of `tradeCore`, in terms of the compiled chain: the clock read,
the two leg allocations, the two settles (named by their execution equations), then the exec-price spread
step `applyExecSpread` (default clamp) on the market at the call state `s15`: either `execPrice = 0`
(no spread), `execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
def Mode0Spread (d m pL pS args : Ptr) (s : SvmState) : Prop :=
  ∃ (curSlot : UInt64) (sCk s12 s13 s14 s15 sS' : SvmState) (slotL slotS r1 r2 : UInt64),
    Percolator.Core.Kernels.getClockSlot s = .ok curSlot sCk ∧
    findOrAllocLegSlot pL (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId sCk = .ok slotL s12 ∧
    findOrAllocLegSlot pS (s.readU64 (args + TradeArgs.mktKeyOff)) (Market.read sCk m).marketId s12 = .ok slotS s13 ∧
    settleAndRefreshLeg d m pL slotL curSlot false s13 = .ok r1 s14 ∧
    settleAndRefreshLeg d m pS slotS curSlot false s14 = .ok r2 s15 ∧ StackRoom s15 16 ∧
    applyExecSpread m pL pS (s.readU64 (args + TradeArgs.qtyOff))
      (s.readU64 (args + TradeArgs.execPriceOff)) true s15 = .ok () sS' ∧
    (s.readU64 (args + TradeArgs.execPriceOff) = 0 ∨
      s.readU64 (args + TradeArgs.execPriceOff) = (Market.read s15 m).markPrice ∨
      (if s.readU64 (args + TradeArgs.execPriceOff) > (Market.read s15 m).markPrice then
          s.readU64 (args + TradeArgs.execPriceOff) - (Market.read s15 m).markPrice
        else (Market.read s15 m).markPrice - s.readU64 (args + TradeArgs.execPriceOff)).toNat ≤
        (Market.read s15 m).markPrice.toNat *
          ((Market.read s15 m).imBps - (Market.read s15 m).mmBps).toNat / BPS_DEN.toNat)
/-- **F-12 (open arm of `tradeCore`).** For a successful compiled `tradeCore` with `mode = 0` on valid
accounts, the exec-price spread step is the default-clamped `applyExecSpread` on the market at the
call state `sS` (after both legs were allocated and settled): either `execPrice = 0` (no spread),
`execPrice = markP`, or `|execPrice − markP| ≤ ⌊markP · (imBps − mmBps) / BPS_DEN⌋`. -/
theorem tradeCore_mode0_spread_band {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 800) (hMode : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () s') : Mode0Spread d m pL pS args s := by
  unfold Mode0Spread
  unfold tradeCore at h
  svm_symexec h using [cc_clock, checkOracleFresh]
  have hSpClk : StackRoom s₁ 760 := hstack.room_after (need := 760) hSp
  peel h with slotL s12 hAllocL
  obtain ⟨hiL, hActL, -, -, -, -, sp12, -⟩ := findOrAllocLegSlot_pres qf.pfL _ _ hAllocL
  peel h with slotS s13 hAllocS
  obtain ⟨hiS, hActS, -, -, -, hMS, sp13, -⟩ := findOrAllocLegSlot_pres qf.pfS _ _ hAllocS
  have hSp13 : StackRoom s13 760 := InvMkt.sr_of_sp (InvMkt.sr_of_sp hSpClk sp12) sp13
  have hL13 := pfl_unchanged_of_memBelowSpOr qf.swap (InvMkt.sr_of_sp hSpClk sp12).2
    (hMS.weaken (Nat.le_refl _) fun _ hm => Or.inr (Or.inr hm))
  svm_symexec h
  peel h with r1 s14 hSetL
  obtain ⟨-, -, -, -, -, hM14, hSt14, -⟩ :=
    settleAndRefreshLeg_pres qf.pfL hiL _ (by rwa [hL13.2.1 _ hiL]) (hSp13.mono (by omega)) hSetL
  have hSp14 : StackRoom s14 704 := hSt14.room_after (need := 704) (k := 56) (hSp13.mono (by omega))
  peel h with r2 s15 hSetS
  obtain ⟨-, -, -, -, -, -, hSt15, -⟩ := settleAndRefreshLeg_pres qf.pfS hiS _
    (by rwa [(pfl_unchanged_of_memBelowSpOr qf hSp13.2 hM14).2.1 _ hiS]) (hSp14.mono (by omega)) hSetS
  have hRoom : StackRoom s15 16 := (hSt15.room_after (need := 648) (k := 56) (hSp14.mono (by omega))).mono (by omega)
  peel h with ⟨⟩ s16 hSpr
  exact ⟨_, _, s12, s13, s14, s15, s16, slotL, slotS, r1, r2, (kernClock_iff _ _ _).mpr hgetClockSlot, hAllocL,
    hAllocS, hSetL, hSetS, hRoom, hSpr,
    applyExecSpread_clamp_band _ _ _ _ _ _ _ (Nat.le_trans (by decide) hRoom.1) hSpr⟩
/-- **F-12 (Op 11, open arm end-to-end).** The arguments used by the selected Core call to produce
`post` carry the instruction mode, quantity, and execution price. In mode `0`, `Mode0Spread` identifies
the successful `applyExecSpread` call on that execution prefix and gives the price band at its call state. -/
theorem handleTrade_open_arm_spread_band {input : Ptr} {s post : SvmState}
    (hLo : 1000 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hQF : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s →
      QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
        (AccountView.dataPtr pflS)) (h : Percolator.Core.TradeAndLiqOps.handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (ix : LeanSVM.ByteSlice) (pid args : Ptr) (sA : SvmState),
      Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input s =
        .ok (dex, mkt, pflL, ownerL, pflS, ownerS, ix, pid) s ∧
      args = s.stackSp - 8 - 40 - 40 ∧
      sA.readU8 (args + TradeArgs.modeOff) = s.readU8 (ix.ptr + 1) ∧
      sA.readU64 (args + TradeArgs.qtyOff) = s.readU64 (ix.ptr + 2) ∧
      sA.readU64 (args + TradeArgs.execPriceOff) = (if ix.len ≥ 18 then s.readU64 (ix.ptr + 10) else 0) ∧
      ((s.readU8 (ix.ptr + 1) = 4 ∧
          tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post) ∨
        (s.readU8 (ix.ptr + 1) ≠ 4 ∧
          tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
            (AccountView.dataPtr pflS) args sA = .ok () post)) ∧
      (s.readU8 (ix.ptr + 1) = 0 →
        Mode0Spread (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL)
          (AccountView.dataPtr pflS) args sA) := by
  obtain ⟨_, _, _, _, _, _, _, _, args, sA, hU, -, hargs, -, hSpA, hM8, -, hQty, hPrice, hCore⟩ :=
    handleTrade_arg_wiring (by omega) hHi h
  refine ⟨_, _, _, _, _, _, _, _, args, sA, hU, hargs, hM8, hQty, hPrice, hCore, fun hmode => ?_⟩
  have hSp800 : StackRoom sA 800 := ⟨hSpA ▸ hargs ▸ by u64_arith, hSpA ▸ hargs ▸ by u64_arith⟩
  rcases hCore with ⟨h4, -⟩ | ⟨-, hTC⟩
  · exact absurd (hmode.symm.trans h4) (by decide)
  · exact tradeCore_mode0_spread_band (hQF _ _ _ _ _ _ _ _ hU) hSp800 (hM8.trans hmode) hTC
end Percolator.Verify.TypedCoreExactRules
/-! Hygiene (no unconstrained existentials, strictly standard axioms) for this file's namespace. -/
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCoreExactRules."
#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee
#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_rejects_healthy_victim
#print axioms Percolator.Verify.TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown
#print axioms Percolator.Verify.TypedCoreExactRules.op12_anti_selective_sibling_fresh
#print axioms Percolator.Verify.TypedCoreExactRules.handleCreateMarket_birth_rules
#print axioms Percolator.Verify.TypedCoreExactRules.handleUpdateOracle_funding_and_snap
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_reduced_bound
#print axioms Percolator.Verify.TypedCoreExactRules.compiled_applySidePay_reduced_bound_short
#print axioms Percolator.Verify.TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy
#print axioms Percolator.Verify.TypedCoreExactRules.settleMatcherOffersLoop_leg_step
#print axioms Percolator.Verify.TypedCoreExactRules.handleTrade_arg_wiring
#print axioms Percolator.Verify.TypedCoreExactRules.applyExecSpread_clamp_band
#print axioms Percolator.Verify.TypedCoreExactRules.computeMarginReq_exact
#print axioms Percolator.Verify.TypedCoreExactRules.tradeCore_mode0_spread_band
#print axioms Percolator.Verify.TypedCoreExactRules.handleTrade_open_arm_spread_band
