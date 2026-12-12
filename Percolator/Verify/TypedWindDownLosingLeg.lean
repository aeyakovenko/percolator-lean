/-
  Percolator.Verify.TypedWindDownLosingLeg -- Issue #102:
  Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` sibling sequences),
  constructive `ClearDeadLeg` (`Op 13`) for losing / bankrupt-marked legs (`sf > 0`, `OI > 0`),
  inductive OI-to-zero drain over mixed winning/solvent and losing/bankrupt legs,
  and end-to-end composition with `TypedWindDownComplete` (`ResolveMarket` -> `ClaimResolved`)
  and `TypedOutageExit` (`WithdrawCollateral`).
-/
import Percolator.Verify.TypedWindDownComplete
import Percolator.Verify.TypedWindDownMulti
import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedLiquidationExists
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedWindDownLosingLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open TypedWindDownAndLiveness TypedWindDownTrace TypedOutageExit TypedWindDownComplete TypedWindDownMulti
open TypedGeneralLiveness TypedMultiMarketOutageExit TypedLiqForwardHelpers Percolator.Core.Kernels.Specs

/-! ### 1. Exact Pure Models for Losing-Leg Shortfall, Waterfall, and Wind-Down Side Close -/

/-- Exact saturating gross loss `min(2^64 - 1, ceil(rawBasis * (entryK - kSide) / (POS_SCALE * K_SCALE)))`. -/
def lossOf (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
      (POS_SCALE * K_SCALE).toNat))

/-- Exact shortfall after burning `L.posPnl` and draining `H.capital` and `L.lockedMm`. -/
def shortfallOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  ((loss - pb) - fd) - ld

/-- Buffer charge `min(shortfall, M.buffer)` in `writeOffShortfall`. -/
def bufChargeOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  minU (shortfallOf L M H) M.buffer

/-- Total portfolio capital + locked margin debited from loser (`H.capital + L.lockedMm` when `sf > 0`). -/
def capDebOf (L : Leg) (M : Market) (H : PortfolioHeader) : UInt64 :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  fd + ld

/-- Market update from `creditMarketFromLoser` (`insFronted` repaid senior before `realizedPool`). -/
def creditedM (M : Market) (amt : UInt64) : Market :=
  let repay := minU amt M.insFronted
  let toR := amt - repay
  { M with
    insFronted := M.insFronted - repay
    insurance := M.insurance + repay
    cumRepaid := M.cumRepaid + repay
    realizedPool := M.realizedPool + toR }

/-- Dex update from `creditMarketFromLoser`. -/
def creditedD (D : Dex) (M : Market) (amt : UInt64) : Dex :=
  let repay := minU amt M.insFronted
  let toR := amt - repay
  { D with
    totalInsurance := D.totalInsurance + repay
    totalResidual := D.totalResidual + toR }

/-- Market state after `settleFirewallLoss` waterfall (burning `pb`, charging `bufCharge`, crediting `capDeb`). -/
def waterfallM (M : Market) (pb bufCharge capDeb : UInt64) : Market :=
  let M1 := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - bufCharge
    cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
  creditedM (creditedM M1 bufCharge) capDeb

/-- Dex state after `settleFirewallLoss` waterfall. -/
def waterfallD (D : Dex) (M : Market) (pb bufCharge capDeb : UInt64) : Dex :=
  let M1 := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - bufCharge
    cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
  let D1 := { D with
    totalBuffer := D.totalBuffer - bufCharge
    totalCapital := D.totalCapital - capDeb }
  creditedD (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) capDeb

/-- Market state after `ClearDeadLeg` of a losing leg (`sf > 0`) in wind-down. -/
def losingClearedM (M : Market) (L : Leg) (H : PortfolioHeader) : Market :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  let Mwf := waterfallM M pb (bufChargeOf L M H) (capDebOf L M H)
  { closeWdM Mwf L.side L.rawBasis with activeLegs := M.activeLegs - 1 }

/-- Dex state after `ClearDeadLeg` of a losing leg (`sf > 0`) in wind-down. -/
def losingClearedD (D : Dex) (M : Market) (L : Leg) (H : PortfolioHeader) : Dex :=
  let loss := lossOf L M
  let pb := minU loss L.posPnl
  waterfallD D M pb (bufChargeOf L M H) (capDebOf L M H)

/-- Portfolio header after `ClearDeadLeg` of a losing leg (`sf > 0`). -/
def losingClearedH (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with
    totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
    totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
    capital := 0
    totalLockedMm := H.totalLockedMm - L.lockedMm }

theorem shortfall_pos_of_lt {L : Leg} {M : Market} {H : PortfolioHeader}
    (hlt : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat) :
    0 < (shortfallOf L M H).toNat ∧
    minU (lossOf L M) L.posPnl = L.posPnl ∧
    minU (lossOf L M - L.posPnl) H.capital = H.capital ∧
    minU ((lossOf L M - L.posPnl) - H.capital) L.lockedMm = L.lockedMm ∧
    capDebOf L M H = H.capital + L.lockedMm ∧
    (shortfallOf L M H).toNat = (lossOf L M).toNat - (L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat) := by
  unfold shortfallOf capDebOf minU
  have ePb : (if lossOf L M < L.posPnl then lossOf L M else L.posPnl) = L.posPnl := by
    rw [ite_eq_right]
    intro h
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  have hsub1 : (lossOf L M - L.posPnl).toNat = (lossOf L M).toNat - L.posPnl.toNat :=
    u64_sub_toNat (by omega)
  have eFd : (if lossOf L M - L.posPnl < H.capital then lossOf L M - L.posPnl else H.capital) = H.capital := by
    rw [ite_eq_right]
    intro h
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  have hsub2 : ((lossOf L M - L.posPnl) - H.capital).toNat =
      (lossOf L M).toNat - L.posPnl.toNat - H.capital.toNat := by
    rw [u64_sub_toNat (by omega), hsub1]
  have eLd : (if (lossOf L M - L.posPnl) - H.capital < L.lockedMm then
      (lossOf L M - L.posPnl) - H.capital else L.lockedMm) = L.lockedMm := by
    rw [ite_eq_right]
    intro h
    have := UInt64.lt_iff_toNat_lt.mp h
    omega
  have hsub3 : (((lossOf L M - L.posPnl) - H.capital) - L.lockedMm).toNat =
      (lossOf L M).toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
    rw [u64_sub_toNat (by omega), hsub2]
  have hsfNat : (shortfallOf L M H).toNat =
      (lossOf L M).toNat - L.posPnl.toNat - H.capital.toNat - L.lockedMm.toNat := by
    dsimp only [shortfallOf, minU]
    rw [ePb, eFd, eLd]
    exact hsub3
  refine ⟨hsfNat ▸ (by omega), ePb, eFd, eLd, ?_, ?_⟩
  · dsimp only [capDebOf, minU]
    rw [ePb, eFd, eLd]
  · change (shortfallOf L M H).toNat = _
    rw [hsfNat]
    omega

theorem waterfallM_unchanged_fields (M : Market) (pb buf capDeb : UInt64) :
    (waterfallM M pb buf capDeb).magic = M.magic ∧
    (waterfallM M pb buf capDeb).status = M.status ∧
    (waterfallM M pb buf capDeb).marketId = M.marketId ∧
    (waterfallM M pb buf capDeb).dex = M.dex ∧
    (waterfallM M pb buf capDeb).markPrice = M.markPrice ∧
    (waterfallM M pb buf capDeb).lastOracleSlot = M.lastOracleSlot ∧
    (waterfallM M pb buf capDeb).imBps = M.imBps ∧
    (waterfallM M pb buf capDeb).mmBps = M.mmBps ∧
    (waterfallM M pb buf capDeb).minMm = M.minMm ∧
    (waterfallM M pb buf capDeb).oiLong = M.oiLong ∧
    (waterfallM M pb buf capDeb).oiShort = M.oiShort ∧
    (waterfallM M pb buf capDeb).rawBasisLong = M.rawBasisLong ∧
    (waterfallM M pb buf capDeb).rawBasisShort = M.rawBasisShort ∧
    (waterfallM M pb buf capDeb).kLong = M.kLong ∧
    (waterfallM M pb buf capDeb).kShort = M.kShort ∧
    (waterfallM M pb buf capDeb).activeLegs = M.activeLegs ∧
    (waterfallM M pb buf capDeb).insuranceAuth = M.insuranceAuth ∧
    (waterfallM M pb buf capDeb).bufferAuth = M.bufferAuth :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem closeWdM_unchanged_fields (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeWdM M side rawB).magic = M.magic ∧
    (closeWdM M side rawB).status = M.status ∧
    (closeWdM M side rawB).marketId = M.marketId ∧
    (closeWdM M side rawB).dex = M.dex ∧
    (closeWdM M side rawB).markPrice = M.markPrice ∧
    (closeWdM M side rawB).lastOracleSlot = M.lastOracleSlot ∧
    (closeWdM M side rawB).imBps = M.imBps ∧
    (closeWdM M side rawB).mmBps = M.mmBps ∧
    (closeWdM M side rawB).minMm = M.minMm ∧
    (closeWdM M side rawB).kLong = M.kLong ∧
    (closeWdM M side rawB).kShort = M.kShort ∧
    (closeWdM M side rawB).activeLegs = M.activeLegs ∧
    (closeWdM M side rawB).totalPosPnl = M.totalPosPnl ∧
    (closeWdM M side rawB).realizedPool = M.realizedPool ∧
    (closeWdM M side rawB).insurance = M.insurance ∧
    (closeWdM M side rawB).insFronted = M.insFronted ∧
    (closeWdM M side rawB).buffer = M.buffer ∧
    (closeWdM M side rawB).insuranceAuth = M.insuranceAuth ∧
    (closeWdM M side rawB).bufferAuth = M.bufferAuth := by
  unfold closeWdM
  split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem losingClearedM_rawBasis_lt {M : Market} {L : Leg} {H : PortfolioHeader}
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).rawBasisLong
      else (losingClearedM M L H).rawBasisShort).toNat <
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  unfold losingClearedM closeWdM
  by_cases hs : L.side = SIDE_LONG
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.2.1] at hrFit ⊢
    rw [u64_sub_toNat hrFit]
    omega
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hrFit ⊢
    rw [u64_sub_toNat hrFit]
    omega

theorem wdOiRed_le (oi r rawB : UInt64) (hr : rawB.toNat ≤ r.toNat) :
    (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  unfold wdOiRed
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  rename_i h1 h2
  have hb : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have hlt : rawB.toNat * oi.toNat / r.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hb oi.toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  exact hb

theorem wdOiRed_pos {oi r rawB : UInt64} (hoi : 0 < oi.toNat) (hrPos : 0 < r.toNat) (hr : rawB.toNat ≤ r.toNat)
    (hstr : rawB = r ∨ r.toNat ≤ rawB.toNat * oi.toNat) :
    0 < (wdOiRed oi r rawB).toNat := by
  unfold wdOiRed
  have hoiNe : oi ≠ 0 := fun e => Nat.ne_of_gt hoi (congrArg UInt64.toNat e)
  have hrNe : r ≠ 0 := fun e => Nat.ne_of_gt hrPos (congrArg UInt64.toNat e)
  split
  · rename_i h
    rcases h with h | h
    · exact absurd h hoiNe
    · exact absurd h hrNe
  split
  · exact hoi
  rename_i h1 h2
  rcases hstr with hEq | hMul
  · exact absurd hEq h2
  have hge1 : 1 ≤ rawB.toNat * oi.toNat / r.toNat := (Nat.le_div_iff_mul_le hrPos).mpr (by simpa using hMul)
  have hb : rawB.toNat * oi.toNat / r.toNat ≤ oi.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have hlt : rawB.toNat * oi.toNat / r.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hb oi.toNat_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  exact hge1

theorem wdOiRed_eq_self_of_raw_eq {oi r : UInt64} (hrPos : 0 < r.toNat) :
    oi - wdOiRed oi r r = 0 := by
  unfold wdOiRed
  by_cases hoi : oi = 0
  · subst hoi
    simp
  have hrNe : r ≠ 0 := fun e => Nat.ne_of_gt hrPos (congrArg UInt64.toNat e)
  simp [hoi, hrNe]

theorem losingClearedM_oi_lt {M : Market} {L : Leg} {H : PortfolioHeader}
    (hoi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
    (hrPos : 0 < L.rawBasis.toNat)
    (hrFit : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hstr : L.rawBasis = (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) ∨
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat ≤
        L.rawBasis.toNat * (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat) :
    (if L.side = SIDE_LONG then (losingClearedM M L H).oiLong
      else (losingClearedM M L H).oiShort).toNat <
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat := by
  have wf := waterfallM_unchanged_fields M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H)
  unfold losingClearedM closeWdM
  by_cases hs : L.side = SIDE_LONG
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1] at hoi hrFit hstr ⊢
    have hle := wdOiRed_le M.oiLong M.rawBasisLong L.rawBasis hrFit
    have hpos := wdOiRed_pos hoi (Nat.lt_of_lt_of_le hrPos hrFit) hrFit hstr
    rw [u64_sub_toNat hle]
    omega
  · simp only [hs, ↓reduceIte, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1] at hoi hrFit hstr ⊢
    have hle := wdOiRed_le M.oiShort M.rawBasisShort L.rawBasis hrFit
    have hpos := wdOiRed_pos hoi (Nat.lt_of_lt_of_le hrPos hrFit) hrFit hstr
    rw [u64_sub_toNat hle]
    omega

theorem closeWdM_oi_zero_of_raw_zero {M : Market} {side : UInt8} {rawB : UInt64}
    (hrPos : 0 < rawB.toNat) (hrFit : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (hz : (if side = SIDE_LONG then (closeWdM M side rawB).rawBasisLong
      else (closeWdM M side rawB).rawBasisShort) = 0) :
    (if side = SIDE_LONG then (closeWdM M side rawB).oiLong else (closeWdM M side rawB).oiShort) = 0 := by
  unfold closeWdM at hz ⊢
  by_cases hs : side = SIDE_LONG
  · simp only [hs, ↓reduceIte] at hrFit hz ⊢
    have heq : rawB = M.rawBasisLong := UInt64.toNat_inj.mp (by
      have := congrArg UInt64.toNat hz
      rw [u64_sub_toNat hrFit, UInt64.toNat_zero] at this
      omega)
    subst heq
    exact wdOiRed_eq_self_of_raw_eq hrPos
  · simp only [hs, ↓reduceIte] at hrFit hz ⊢
    have heq : rawB = M.rawBasisShort := UInt64.toNat_inj.mp (by
      have := congrArg UInt64.toNat hz
      rw [u64_sub_toNat hrFit, UInt64.toNat_zero] at this
      omega)
    subst heq
    exact wdOiRed_eq_self_of_raw_eq hrPos

theorem creditedD_bucketSum {D : Dex} {M : Market} {amt : UInt64}
    (hTIns : D.totalInsurance.toNat + (minU amt M.insFronted).toNat < 2 ^ 64)
    (hTRes : D.totalResidual.toNat + (amt - minU amt M.insFronted).toNat < 2 ^ 64) :
    let D' := creditedD D M amt
    D'.totalInsurance.toNat + D'.totalResidual.toNat =
      D.totalInsurance.toNat + D.totalResidual.toNat + amt.toNat ∧
    D'.totalCapital = D.totalCapital ∧ D'.totalBuffer = D.totalBuffer ∧
    D'.totalRewards = D.totalRewards ∧ D'.vaultBalance = D.vaultBalance := by
  dsimp only [creditedD]
  have hm : (minU amt M.insFronted).toNat ≤ amt.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_left _ _
  have hsub := u64_sub_toNat hm
  rw [u64_add_toNat hTIns, u64_add_toNat hTRes, hsub]
  refine ⟨by omega, rfl, rfl, rfl, rfl⟩

/-! ### 2. Kernel Building Blocks (Waterfall, Margin Sync, Trailing Market Lookup, Freshness Loop) -/

private theorem ctx_sub_Market_insFronted {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.insFronted.toNat) :
    ∃ r s', Market.sub_insFronted m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insFronted := M.insFronted - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.insFrontedOff)
    (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_insFronted _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Market_insurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : M.insurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_insurance m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with insurance := M.insurance + v } H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.insuranceOff)
    (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_insurance _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Dex_totalInsurance {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : D.totalInsurance.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalInsurance d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalInsurance := D.totalInsurance + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalInsuranceOff)
    (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_set_Market_cumRepaid {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_cumRepaid m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with cumRepaid := v } H L := by
  obtain ⟨rd, w⟩ := Market.read_after_set_cumRepaid m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Market_realizedPool {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : M.realizedPool.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Market.add_realizedPool m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with realizedPool := M.realizedPool + v } H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.realizedPoolOff)
    (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_realizedPool _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_add_Dex_totalResidual {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : D.totalResidual.toNat + v.toNat < 2 ^ 64) :
    ∃ r s', Dex.add_totalResidual d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual + v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalResidualOff)
    (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_add_totalResidual _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((addU64AtErr_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_sub_Market_totalPosPnl {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.totalPosPnl.toNat) :
    ∃ r s', Market.sub_totalPosPnl m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with totalPosPnl := M.totalPosPnl - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.totalPosPnlOff)
    (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_totalPosPnl _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_sub_Market_buffer {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ M.buffer.toNat) :
    ∃ r s', Market.sub_buffer m v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with buffer := M.buffer - v } H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.bufferOff)
    (delta := v) (s := s) (by rwa [← c.rm] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Market.read_after_sub_buffer _ _ _ _ _ _ f.vm hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_sub_Dex_totalBuffer {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ D.totalBuffer.toNat) :
    ∃ r s', Dex.sub_totalBuffer d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalBuffer := D.totalBuffer - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalBufferOff)
    (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

private theorem ctx_set_Market_cumBadDebtPaid {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64) :
    ∃ s', Market.set_cumBadDebtPaid m v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp D { M with cumBadDebtPaid := v } H L := by
  obtain ⟨rd, w⟩ := Market.read_after_set_cumBadDebtPaid m v s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) w⟩

private theorem ctx_sub_Dex_totalCapital {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (v : UInt64) (hv : v.toNat ≤ D.totalCapital.toNat) :
    ∃ r s', Dex.sub_totalCapital d v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp { D with totalCapital := D.totalCapital - v } M H L := by
  obtain ⟨r, s', hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := Dex.totalCapitalOff)
    (delta := v) (s := s) (by rwa [← c.rd] at hv)
  obtain ⟨rd, -, -, -, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
  exact ⟨r, s', hk, ((subU64At_ok_iff ..).mp hk).2.2.2 ▸ rfl, c.wD f (by decide) (by decide) (c.rd ▸ rd) w⟩

theorem creditMarketFromLoser_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (capDeb : UInt64)
    (hIns : M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (capDeb - minU capDeb M.insFronted).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.creditMarketFromLoser d m capDeb s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L := by
  let repay := minU capDeb M.insFronted
  let toR := capDeb - repay
  have hRepayLe : repay.toNat ≤ M.insFronted.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_right _ _
  have repEq : (if capDeb < M.insFronted then capDeb else M.insFronted) = repay := rfl
  obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1, (if repay > 0 then (do
        let _ ← Market.sub_insFronted m repay
        let _ ← Market.add_insurance m repay
        let _ ← Dex.add_totalInsurance d repay
        Market.set_cumRepaid m ((← Market.get_cumRepaid m) + repay)) else pure ()) s = .ok () s1 ∧
      s1.stackSp = s.stackSp ∧ Ctx s0 s1 d m p lp
        { D with totalInsurance := D.totalInsurance + repay }
        { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
                 cumRepaid := M.cumRepaid + repay } H L := by
    by_cases hp : repay > 0
    · rw [ite_eq_left hp]
      obtain ⟨r1, sA, hA, spA, cA⟩ := ctx_sub_Market_insFronted f c repay hRepayLe
      obtain ⟨r2, sB, hB, spB, cB⟩ := ctx_add_Market_insurance f cA repay hIns
      obtain ⟨r3, sC, hC, spC, cC⟩ := ctx_add_Dex_totalInsurance f cB repay hTIns
      obtain ⟨sD, hD, spD, cD⟩ := ctx_set_Market_cumRepaid f cC (M.cumRepaid + repay)
      refine ⟨sD, bind_step hA (bind_step hB (bind_step hC (bind_step (fieldRun Market.cumRepaid cC.rm) hD))),
        spD.trans (spC.trans (spB.trans spA)), cD⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      refine ⟨s, rfl, rfl, c.cc (by simp [hz]) (by
        cases M
        simp [hz]) rfl rfl⟩
  obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2, (if toR > 0 then (do
        let _ ← Market.add_realizedPool m toR
        let _ ← Dex.add_totalResidual d toR
        pure ()) else pure ()) s1 = .ok () s2 ∧
      s2.stackSp = s1.stackSp ∧ Ctx s0 s2 d m p lp (creditedD D M capDeb) (creditedM M capDeb) H L := by
    by_cases hq : toR > 0
    · rw [ite_eq_left hq]
      obtain ⟨r1, sA, hA, spA, cA⟩ := ctx_add_Market_realizedPool f c1 toR hPool
      obtain ⟨r2, sB, hB, spB, cB⟩ := ctx_add_Dex_totalResidual f cA toR hRes
      exact ⟨sB, bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
    · rw [ite_eq_right hq]
      have hz := u64_eq_zero_of_not_pos hq
      exact ⟨s1, rfl, rfl, c1.cc (by simp [creditedD, hz, repay, toR]) (by
        simp [creditedM, hz, repay, toR]) rfl rfl⟩
  refine ⟨s2, ?_, sp2.trans sp1, c2⟩
  unfold Core.Kernels.creditMarketFromLoser
  refine bind_step (fieldRun Market.insFronted c.rm) ?_
  dsimp only
  rw [repEq]
  have h1' : (if repay > 0 then (do
      let _ ← Market.sub_insFronted m repay
      let _ ← Market.add_insurance m repay
      let _ ← Dex.add_totalInsurance d repay
      let __do_lift ← Market.get_cumRepaid m
      Market.set_cumRepaid m (__do_lift + repay)) else pure ()) s = .ok () s1 := h1
  have h2' : (if toR > 0 then (do
      let _ ← Market.add_realizedPool m toR
      let _ ← Dex.add_totalResidual d toR) else pure ()) s1 = .ok () s2 := by
    by_cases hq : toR > 0
    · rw [ite_eq_left hq] at h2 ⊢
      obtain ⟨r1, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨r2, sB, hB1, hB2⟩ := (bind_ok_iff ..).mp hA2
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hB2
      exact bind_step hA1 (bind_step hB1 rfl)
    · rw [ite_eq_right hq] at h2 ⊢
      exact h2
  by_cases hp : repay > 0
  · rw [ite_eq_left hp] at h1' ⊢
    obtain ⟨r1, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp h1'
    obtain ⟨r2, sB, hB1, hB2⟩ := (bind_ok_iff ..).mp hA2
    obtain ⟨r3, sC, hC1, hC2⟩ := (bind_ok_iff ..).mp hB2
    obtain ⟨v4, sD, hD1, hD2⟩ := (bind_ok_iff ..).mp hC2
    exact bind_step hA1 (bind_step hB1 (bind_step hC1 (bind_step hD1 (bind_step hD2 h2'))))
  · rw [ite_eq_right hp] at h1' ⊢
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1'
    exact h2'

theorem writeOffShortfall_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (sf : UInt64)
    (allowBankrupt : Bool) (hab : sf ≠ 0 → allowBankrupt = true)
    (hTBuf : (minU sf M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64) :
    let bufCharge := minU sf M.buffer
    let M1 := { M with buffer := M.buffer - bufCharge, cumBadDebtPaid := M.cumBadDebtPaid + bufCharge }
    let D1 := { D with totalBuffer := D.totalBuffer - bufCharge }
    ∃ s', Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok sf s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (creditedD D1 M1 bufCharge) (creditedM M1 bufCharge) H L := by
  by_cases hsf : sf = 0
  · subst hsf
    simp only [minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
    refine ⟨s, by simp [Core.Kernels.writeOffShortfall], rfl, c.cc ?_ ?_ rfl rfl⟩
    · cases D
      simp [creditedD, minU_zero_left]
    · cases M
      simp [creditedM, minU_zero_left]
  have habT := hab hsf
  subst habT
  let bufCharge := minU sf M.buffer
  have hBufLe : bufCharge.toNat ≤ M.buffer.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_right _ _
  by_cases hc : bufCharge > 0
  · obtain ⟨r1, s1, h1, sp1, c1⟩ := ctx_sub_Market_buffer f c bufCharge hBufLe
    obtain ⟨r2, s2, h2, sp2, c2⟩ := ctx_sub_Dex_totalBuffer f c1 bufCharge hTBuf
    obtain ⟨s3, h3, sp3, c3⟩ := ctx_set_Market_cumBadDebtPaid f c2 (M.cumBadDebtPaid + bufCharge)
    obtain ⟨s4, h4, sp4, c4⟩ := creditMarketFromLoser_exists f c3 bufCharge hIns hTIns hPool hRes
    refine ⟨s4, ?_, sp4.trans (sp3.trans (sp2.trans sp1)), c4⟩
    unfold Core.Kernels.writeOffShortfall
    rw [ite_eq_right (by simpa using hsf), ite_eq_right (by decide)]
    refine bind_step (fieldRun Market.buffer c.rm) ?_
    have eB : (if sf < M.buffer then sf else M.buffer) = bufCharge := rfl
    dsimp only
    rw [eB, ite_eq_left hc]
    exact bind_step h1 (bind_step h2 (bind_step (fieldRun Market.cumBadDebtPaid c2.rm)
      (bind_step h3 (bind_step h4 rfl))))
  · have hc0 := u64_eq_zero_of_not_pos hc
    have eBuf0 : minU sf M.buffer = 0 := hc0
    refine ⟨s, ?_, rfl, c.cc ?_ ?_ rfl rfl⟩
    · unfold Core.Kernels.writeOffShortfall
      rw [ite_eq_right (by simpa using hsf), ite_eq_right (by decide)]
      refine bind_step (fieldRun Market.buffer c.rm) ?_
      have eB : (if sf < M.buffer then sf else M.buffer) = bufCharge := rfl
      dsimp only
      rw [eB, ite_eq_right hc]
      rfl
    · simp only [eBuf0, UInt64.sub_zero, creditedD, minU_zero_left, UInt64.add_zero]
    · simp only [eBuf0, UInt64.sub_zero, UInt64.add_zero, creditedM, minU_zero_left]

/-- Constructive `settleFirewallLoss` matching the exact waterfall (`waterfallD`, `waterfallM`). -/
theorem settleFirewallLoss_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (loss : UInt64) (allowBankrupt : Bool)
    (hab : ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm ≠ 0 →
      allowBankrupt = true)
    (hPbLe : (minU loss L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
      L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (_hCapDebFit : (minU (loss - minU loss L.posPnl) H.capital).toNat +
      (minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat < 2 ^ 64)
    (hCapDebLe : (minU (loss - minU loss L.posPnl) H.capital +
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
        L.lockedMm).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
        M.buffer).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat +
      (minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm)
          M.buffer).toNat +
      (minU (loss - minU loss L.posPnl) H.capital +
        minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital)
          L.lockedMm).toNat < 2 ^ 64) :
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := ((loss - pb) - fd) - ld
    let buf := minU sf M.buffer
    let capDeb := fd + ld
    ∃ s', Core.Kernels.settleFirewallLoss d m p lp L.posPnl loss allowBankrupt s =
        .ok (L.posPnl - pb, sf) s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
  let pb := minU loss L.posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  let sf := ((loss - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hBufLeBuf : (minU buf M.insFronted).toNat ≤ buf.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_left _ _
  have hBufSub : (buf - minU buf M.insFronted).toNat ≤ buf.toNat := by
    rw [u64_sub_toNat hBufLeBuf]
    exact Nat.sub_le _ _
  obtain ⟨s1, h1, sp1, c1⟩ : ∃ s1, (if pb > 0 then (do let _ ← Market.sub_totalPosPnl m pb) else pure ()) s =
      .ok () s1 ∧ s1.stackSp = s.stackSp ∧
      Ctx s0 s1 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } H L := by
    by_cases hp : pb > 0
    · rw [ite_eq_left hp]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_Market_totalPosPnl f c pb hPbLe
      exact ⟨sA, bind_step hA rfl, spA, cA⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s, rfl, rfl, c.cc rfl (by simp [hz]) rfl rfl⟩
  obtain ⟨s2, h2, sp2, c2⟩ : ∃ s2, (if fd > 0 then PortfolioHeader.set_capital p (H.capital - fd) else pure ()) s1 =
      .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb } { H with capital := H.capital - fd } L := by
    by_cases hp : fd > 0
    · rw [ite_eq_left hp]
      exact ctx_set_PortfolioHeader_capital f c1 (H.capital - fd)
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s1, rfl, rfl, c1.cc rfl rfl (by simp [hz]) rfl⟩
  obtain ⟨s3, h3, sp3, c3⟩ : ∃ s3, (if ld > 0 then (do
        Leg.set_lockedMm lp (L.lockedMm - ld)
        let _ ← PortfolioHeader.sub_totalLockedMm p ld) else pure ()) s2 = .ok () s3 ∧
      s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p lp D { M with totalPosPnl := M.totalPosPnl - pb }
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : ld > 0
    · rw [ite_eq_left hp]
      obtain ⟨sA, hA, spA, cA⟩ := ctx_set_Leg_lockedMm f c2 (L.lockedMm - ld)
      obtain ⟨_, sB, hB, spB, cB⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cA ld hLdLe
      exact ⟨sB, bind_step hA (bind_step hB rfl), spB.trans spA, cB⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      exact ⟨s2, rfl, rfl, c2.cc rfl rfl (by simp [hz]) (by simp [hz])⟩
  have hBufEq : buf = minU (((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) -
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm) M.buffer := rfl
  have hCapEq : capDeb = minU (loss - minU loss L.posPnl) H.capital +
      minU ((loss - minU loss L.posPnl) - minU (loss - minU loss L.posPnl) H.capital) L.lockedMm := rfl
  rw [← hBufEq, ← hCapEq] at hIns hTIns hPool hRes
  obtain ⟨s4, h4, sp4, c4⟩ := writeOffShortfall_exists f c3 sf allowBankrupt hab hTBuf
    (by
      change M.insurance.toNat + (minU buf M.insFronted).toNat < 2 ^ 64
      have hmin : (minU buf M.insFronted).toNat ≤ buf.toNat := by
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      omega)
    (by
      change D.totalInsurance.toNat + (minU buf M.insFronted).toNat < 2 ^ 64
      have hmin : (minU buf M.insFronted).toNat ≤ buf.toNat := by
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      omega)
    (by
      change M.realizedPool.toNat + (buf - minU buf M.insFronted).toNat < 2 ^ 64
      have hmin : (minU buf M.insFronted).toNat ≤ buf.toNat := by
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      have hsub := u64_sub_toNat hmin
      omega)
    (by
      change D.totalResidual.toNat + (buf - minU buf M.insFronted).toNat < 2 ^ 64
      have hmin : (minU buf M.insFronted).toNat ≤ buf.toNat := by
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      have hsub := u64_sub_toNat hmin
      omega)
  let M1 := { M with
    totalPosPnl := M.totalPosPnl - pb
    buffer := M.buffer - buf
    cumBadDebtPaid := M.cumBadDebtPaid + buf }
  let M2 := creditedM M1 buf
  let D1 := { D with totalBuffer := D.totalBuffer - buf }
  let D2 := creditedD D1 M1 buf
  have hBuf1 : (minU buf M1.insFronted).toNat ≤ buf.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_left _ _
  have hBuf2 : (buf - minU buf M1.insFronted).toNat ≤ buf.toNat := by
    rw [u64_sub_toNat hBuf1]
    exact Nat.sub_le _ _
  have hM2Ins : M2.insurance.toNat ≤ M.insurance.toNat + buf.toNat := by
    have hlt : M.insurance.toNat + (minU buf M1.insFronted).toNat < 2 ^ 64 := by
      have := hIns
      omega
    have hadd := u64_add_toNat hlt
    dsimp only [M2, creditedM, M1] at hadd ⊢
    omega
  have hD2Ins : D2.totalInsurance.toNat ≤ D.totalInsurance.toNat + buf.toNat := by
    have hlt : D.totalInsurance.toNat + (minU buf M1.insFronted).toNat < 2 ^ 64 := by
      have := hTIns
      omega
    have hadd := u64_add_toNat hlt
    dsimp only [D2, creditedD, D1, M1] at hadd ⊢
    omega
  have hM2Pool : M2.realizedPool.toNat ≤ M.realizedPool.toNat + buf.toNat := by
    have hlt : M.realizedPool.toNat + (buf - minU buf M1.insFronted).toNat < 2 ^ 64 := by
      have := hPool
      omega
    have hadd := u64_add_toNat hlt
    dsimp only [M2, creditedM, M1] at hadd ⊢
    omega
  have hD2Res : D2.totalResidual.toNat ≤ D.totalResidual.toNat + buf.toNat := by
    have hlt : D.totalResidual.toNat + (buf - minU buf M1.insFronted).toNat < 2 ^ 64 := by
      have := hRes
      omega
    have hadd := u64_add_toNat hlt
    dsimp only [D2, creditedD, D1, M1] at hadd ⊢
    omega
  obtain ⟨s5, h5, sp5, c5⟩ : ∃ s5, (if capDeb > 0 then (do
        let _ ← Dex.sub_totalCapital d capDeb
        Core.Kernels.creditMarketFromLoser d m capDeb) else pure ()) s4 = .ok () s5 ∧
      s5.stackSp = s4.stackSp ∧
      Ctx s0 s5 d m p lp (waterfallD D M pb buf capDeb) (waterfallM M pb buf capDeb)
        { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
        { L with lockedMm := L.lockedMm - ld } := by
    by_cases hp : capDeb > 0
    · rw [ite_eq_left hp]
      obtain ⟨_, sA, hA, spA, cA⟩ := ctx_sub_Dex_totalCapital f c4 capDeb hCapDebLe
      have hC1 : (minU capDeb M2.insFronted).toNat ≤ capDeb.toNat := by
        rw [minU_toNat]
        exact Nat.min_le_left _ _
      have hC2 : (capDeb - minU capDeb M2.insFronted).toNat ≤ capDeb.toNat := by
        rw [u64_sub_toNat hC1]
        exact Nat.sub_le _ _
      obtain ⟨sB, hB, spB, cB⟩ := creditMarketFromLoser_exists f cA capDeb
        (Nat.lt_of_le_of_lt (Nat.add_le_add hM2Ins hC1) (by omega))
        (Nat.lt_of_le_of_lt (Nat.add_le_add hD2Ins hC1) (by omega))
        (Nat.lt_of_le_of_lt (Nat.add_le_add hM2Pool hC2) (by omega))
        (Nat.lt_of_le_of_lt (Nat.add_le_add hD2Res hC2) (by omega))
      exact ⟨sB, bind_step hA hB, spB.trans spA, cB⟩
    · rw [ite_eq_right hp]
      have hz := u64_eq_zero_of_not_pos hp
      have eCap0 : capDeb = 0 := hz
      refine ⟨s4, rfl, rfl, c4.cc ?_ ?_ rfl rfl⟩
      · simp only [waterfallD, creditedD, eCap0, UInt64.sub_zero, minU_zero_left, UInt64.add_zero]
        cases D
        rfl
      · simp only [waterfallM, creditedM, eCap0, minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
        cases M
        rfl
  refine ⟨s5, ?_, sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))), c5⟩
  unfold Core.Kernels.settleFirewallLoss
  have ePb : (if loss < L.posPnl then loss else L.posPnl) = pb := rfl
  have eFd : (if loss - pb < H.capital then loss - pb else H.capital) = fd := rfl
  have eLd : (if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm) = ld := rfl
  have k1 : (do
      let rem1 := loss - pb
      let freeCap ← PortfolioHeader.get_capital p
      let freeDeb := if rem1 < freeCap then rem1 else freeCap
      if freeDeb > 0 then PortfolioHeader.set_capital p (freeCap - freeDeb)
      let rem2 := rem1 - freeDeb
      let legLock ← Leg.get_lockedMm lp
      let lockDeb := if rem2 < legLock then rem2 else legLock
      if lockDeb > 0 then
        Leg.set_lockedMm lp (legLock - lockDeb)
        let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
      let sf ← Core.Kernels.writeOffShortfall d m (rem2 - lockDeb) allowBankrupt
      let capDeb := freeDeb + lockDeb
      if capDeb > 0 then
        let _ ← Dex.sub_totalCapital d capDeb
        Core.Kernels.creditMarketFromLoser d m capDeb
      return (L.posPnl - pb, sf)) s1 = .ok (L.posPnl - pb, sf) s5 := by
    refine bind_step (fieldRun PortfolioHeader.capital c1.rh) ?_
    dsimp only
    rw [eFd]
    have k2 : (do
        let rem2 := (loss - pb) - fd
        let legLock ← Leg.get_lockedMm lp
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then
          Leg.set_lockedMm lp (legLock - lockDeb)
          let _ ← PortfolioHeader.sub_totalLockedMm p lockDeb
        let sf ← Core.Kernels.writeOffShortfall d m (rem2 - lockDeb) allowBankrupt
        let capDeb := fd + lockDeb
        if capDeb > 0 then
          let _ ← Dex.sub_totalCapital d capDeb
          Core.Kernels.creditMarketFromLoser d m capDeb
        return (L.posPnl - pb, sf)) s2 = .ok (L.posPnl - pb, sf) s5 := by
      refine bind_step (fieldRun Leg.lockedMm c2.rl) ?_
      dsimp only
      rw [eLd]
      have k3 : (do
          let sf ← Core.Kernels.writeOffShortfall d m sf allowBankrupt
          if capDeb > 0 then
            let _ ← Dex.sub_totalCapital d capDeb
            Core.Kernels.creditMarketFromLoser d m capDeb
          return (L.posPnl - pb, sf)) s3 = .ok (L.posPnl - pb, sf) s5 := by
        refine bind_step h4 ?_
        by_cases hp : capDeb > 0
        · rw [ite_eq_left hp] at h5 ⊢
          obtain ⟨r1, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp h5
          exact bind_step hA1 (bind_step hA2 rfl)
        · rw [ite_eq_right hp] at h5 ⊢
          obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h5
          rfl
      by_cases hp : ld > 0
      · rw [ite_eq_left hp] at h3 ⊢
        obtain ⟨_, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp h3
        obtain ⟨_, sB, hB1, hB2⟩ := (bind_ok_iff ..).mp hA2
        obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hB2
        exact bind_step hA1 (bind_step hB1 k3)
      · rw [ite_eq_right hp] at h3 ⊢
        obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h3
        exact k3
    by_cases hp : fd > 0
    · rw [ite_eq_left hp] at h2 ⊢
      exact bind_step h2 k2
    · rw [ite_eq_right hp] at h2 ⊢
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h2
      exact k2
  dsimp only
  rw [ePb]
  by_cases hp : pb > 0
  · rw [ite_eq_left hp] at h1 ⊢
    obtain ⟨_, sA, hA1, hA2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hA2
    exact bind_step hA1 k1
  · rw [ite_eq_right hp] at h1 ⊢
    obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h1
    exact k1

/-! ### 3. General `syncLegMargins` and `settleAndRefreshLeg` Existence -/

/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }

/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (hs1.trans hs2).mono (by omega),
    (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩

private theorem openMargins_clean {L : Leg} {M : Market} {s : SvmState} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 40)
    (notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      Core.Kernels.effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA
  obtain ⟨nM, b, runM, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stA.trans stB)
  obtain ⟨nI, t, runI, stC, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((stA.trans stB).trans stC).mono (by omega),
    (memA.trans_same memB).trans_same memC, newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩

theorem syncLegMargins_act_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL L M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, stC, memC, mm, im⟩ :=
    openMargins_clean hs hr hSp hE1 hDm hDi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have stA := (effQtyCeil_spec (hSp.mono (by omega)) hEffRun).2
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA.1
  have stB := (computeMarginWithAdlFloor_spec roomA hCm1).2
  have roomB := StackStep.room_after (need := 16) (k := 24) hSp (stA.1.trans stB.1)
  have stB2 := (computeMarginWithAdlFloor_spec roomB hCm2).2
  have runBody : ∃ (b : Unit) (t : SvmState), Core.Kernels.syncLegMargins m p i curSlot s = .ok b t ∧ True := by
    unfold Core.Kernels.syncLegMargins
    refine bind_totP _ ((Leg.get_cachedMm_ok_iff ..).mpr ⟨congrArg Leg.cachedMm c.rl.symm, rfl⟩) ?_
    refine bind_totP _ ((Leg.get_cachedIm_ok_iff ..).mpr ⟨congrArg Leg.cachedIm c.rl.symm, rfl⟩) ?_
    refine bind_totP _ ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
    refine bind_totP _ ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
    refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
      (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
    refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
      M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
    refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
    have cA := c.stackOnly f stA.2.1
    refine bind_totP _ ((Market.get_markPrice_ok_iff ..).mpr ⟨congrArg Market.markPrice cA.rm.symm, rfl⟩) ?_
    refine bind_totP _ ((Market.get_minMm_ok_iff ..).mpr ⟨congrArg Market.minMm cA.rm.symm, rfl⟩) ?_
    refine bind_totP _ ((Market.get_mmBps_ok_iff ..).mpr ⟨congrArg Market.mmBps cA.rm.symm, rfl⟩) ?_
    refine bind_totP n0 hCm1 ?_
    have cB := cA.stackOnly f stB.2.1
    refine bind_totP _ ((Market.get_imBps_ok_iff ..).mpr ⟨congrArg Market.imBps cB.rm.symm, rfl⟩) ?_
    refine bind_totP n1 hCm2 ?_
    have cC := cB.stackOnly f stB2.2.1
    refine bind_totP _ ((PortfolioHeader.get_totalMm_ok_iff ..).mpr
      ⟨congrArg PortfolioHeader.totalMm cC.rh.symm, rfl⟩) ?_
    refine bind_totP _ ((PortfolioHeader.get_totalIm_ok_iff ..).mpr
      ⟨congrArg PortfolioHeader.totalIm cC.rh.symm, rfl⟩) ?_
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
      then M.minMm else n0) = nM at mm ⊢
    generalize (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
      then M.minMm else n1) = nI at im ⊢
    refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
    refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
    obtain ⟨_, hM1, _, cC⟩ := ctx_set_PortfolioHeader_totalMm f cC _
    obtain ⟨_, hI1, _, cC⟩ := ctx_set_PortfolioHeader_totalIm f cC _
    obtain ⟨_, hCM, _, cC⟩ := ctx_set_Leg_cachedMm f cC nM
    obtain ⟨_, hCI, _, cC⟩ := ctx_set_Leg_cachedIm f cC nI
    obtain ⟨_, hLR, _, cC⟩ := ctx_set_Leg_lastRefreshSlot f cC curSlot
    obtain ⟨_, hBM, _, cC⟩ := ctx_set_Leg_bankruptMark f cC 0
    refine bind_totP () hM1 (bind_totP () hI1 (bind_totP () hCM (bind_totP () hCI
      (bind_totP () hLR (bind_totP () hBM (bind_totP _ ((Market.get_lastOracleSlot_ok_iff ..).mpr
        ⟨congrArg Market.lastOracleSlot cC.rm.symm, rfl⟩) ?_))))))
    obtain ⟨_, hPO, _, cC⟩ := ctx_set_Leg_postOracle f cC (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
    refine bind_totP () hPO (bind_totP _ ((Leg.get_lockedMm_ok_iff ..).mpr
      ⟨congrArg Leg.lockedMm cC.rl.symm, rfl⟩) ?_)
    by_cases hA : L.lockedMm > nM
    · rw [ite_eq_left hA]
      have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
      obtain ⟨_, hLk, _, cC⟩ := ctx_set_Leg_lockedMm f cC nM
      obtain ⟨r1, _, h9, _, cC⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cC (L.lockedMm - nM)
        (show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat by omega)
      obtain ⟨r2, s10, h10, _, _⟩ := ctx_add_PortfolioHeader_capital f cC (L.lockedMm - nM)
        (show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64 by omega)
      exact bind_totP () hLk (bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩))
    · rw [ite_eq_right hA]
      by_cases hB : nM > L.lockedMm
      · rw [ite_eq_left hB]
        refine bind_totP _ ((PortfolioHeader.get_capital_ok_iff ..).mpr
          ⟨congrArg PortfolioHeader.capital cC.rh.symm, rfl⟩) ?_
        generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
        have htu : tu.toNat ≤ H.capital.toNat := by
          subst hTU
          split
          all_goals simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]
        by_cases hT : tu > 0
        · rw [ite_eq_left hT]
          obtain ⟨_, hCp, _, cC⟩ := ctx_set_PortfolioHeader_capital f cC (H.capital - tu)
          obtain ⟨r1, _, h9, _, cC⟩ := ctx_add_PortfolioHeader_totalLockedMm f cC tu
            (show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64 by omega)
          obtain ⟨s10, h10, _, _⟩ := ctx_set_Leg_lockedMm f cC (L.lockedMm + tu)
          exact bind_totP () hCp (bind_totP r1 h9 ⟨(), s10, h10, trivial⟩)
        · rw [ite_eq_right hT]
          exact ⟨(), _, rfl, trivial⟩
      · rw [ite_eq_right hB]
        exact ⟨(), _, rfl, trivial⟩
  obtain ⟨_, t, run, _⟩ := runBody
  obtain ⟨nM, nI, vM, vI, ct, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s t c.rd c.rm c.rh c.rl hSp run
  exact ⟨t, nM, nI, run, vM, vI, c.trans ct,
    Percolator.Verify.TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot s t hSp run, hLF⟩

/-! ### 4. Losing / Non-Losing `settleAndRefreshLeg`, Mixed-Leg `checkAllLegsFreshLoop`, and `closeWd` -/

theorem realizeWinner_winddown_clean (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  by_cases hp : pp = 0
  · subst pp
    rfl
  have different : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := by
    have h1 : (Market.read s m).status = STATUS_WINDDOWN := hM.symm ▸ hSt
    exact bne_iff_ne.mpr (fun e => by cases h1.symm.trans e)
  unfold Core.Kernels.realizeWinnerPnl
  rw [ite_eq_right (by simpa using hp)]
  refine bind_step rfl (bind_step rfl (bind_step rfl ?_))
  rw [ite_eq_left different]
  rfl

private theorem margin_congr_losing (L : Leg) (M : Market) (kS pp' lk pb buf capDeb bps : UInt64) :
    newMarginNat { { { L with entryK := kS } with posPnl := pp' } with lockedMm := lk }
      (waterfallM M pb buf capDeb) bps = newMarginNat L M bps := rfl

private theorem mulDiv64Sat_ok_clean (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' ∧ StackStep s s' 8 ∧ MemStackOr s s' (fun _ => False) := by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  obtain ⟨q, t, run, _, _, step, mem, -⟩ := mulDiv64_succeeds_full a b d s hd
    (mulHi_lt (UInt64.not_le.mp ‹_›)) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem StackStep.of_sp_eq_left {a b c : SvmState} {k : Nat}
    (h : b.stackSp = a.stackSp) (st : StackStep b c k) : StackStep a c k :=
  ⟨h ▸ st.1, h ▸ st.2⟩

private theorem finK_win_tail {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot kS pp sf : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      finK d m p i curSlot kS pp sf s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 40 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, hE, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  have hRw := realizeWinner_winddown_clean d m p pp s1 c1.rm hSt
  obtain ⟨s2, hP, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have hSp2 : StackRoom s2 40 := hSp.of_sp_eq (sp2.trans sp1)
  have hF2 : SyncFits { { L with entryK := kS } with posPnl := pp } M H := hF
  obtain ⟨s', nM, nI, hSync, hnM, hnI, cFin, stSync, hLF⟩ :=
    syncLegMargins_act_exists pf hi curSlot c2 hSp2 hs hr hF2
  exact ⟨s', nM, nI, by
    unfold finK tailK
    exact bind_step hE (bind_step hRw (bind_step hP (bind_step hSync rfl))),
    hnM, hnI, cFin, StackStep.of_sp_eq_left (sp2.trans sp1) stSync, hLF⟩

/-- `settleAndRefreshLeg` on a losing open leg (`kSideOf L M < L.entryK`) in `STATUS_WINDDOWN`. -/
theorem settle_losing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hLt : kSideOf L M < L.entryK)
    (hab : shortfallOf L M H ≠ 0 → allowBankrupt = true)
    (hPbLe : (minU (lossOf L M) L.posPnl).toNat ≤ M.totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
      minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm).toNat ≤ H.totalLockedMm.toNat)
    (hCapDebLe : (capDebOf L M H).toNat ≤ D.totalCapital.toNat)
    (hTBuf : (bufChargeOf L M H).toNat ≤ D.totalBuffer.toNat)
    (hIns : M.insurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hTIns : D.totalInsurance.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hPool : M.realizedPool.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hRes : D.totalResidual.toNat + (bufChargeOf L M H).toNat + (capDebOf L M H).toNat < 2 ^ 64)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hQm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hQi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64)
    (hDi : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
      newMarginNat L M M.mmBps < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
      newMarginNat L M M.imBps < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    let loss := lossOf L M
    let pb := minU loss L.posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let sf := shortfallOf L M H
    let buf := bufChargeOf L M H
    let capDeb := capDebOf L M H
    let D1 := waterfallD D M pb buf capDeb
    let M1 := waterfallM M pb buf capDeb
    let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
    let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
      lockedMm := L.lockedMm - ld }
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok sf s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D1 M1 (syncH H1 L1 nM nI)
        (syncL L1 M.lastOracleSlot H1 curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L1.lockedMm nM H1.capital H1.totalLockedMm := by
  have f := pf.leg hi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  have hNotGt : ¬ (kSideOf L M > L.entryK) := UInt64.not_lt.mpr (UInt64.le_of_lt hLt)
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M := by
    refine (UInt64.ofNat_toNat (x := lossV)).symm.trans ?_
    exact congrArg UInt64.ofNat hLossNat
  have cA := c.stackOnly f hLossMem
  rw [← hLossEq] at hPbLe hLdLe
  have hFdLe : (minU (lossV - minU lossV L.posPnl) H.capital).toNat ≤ H.capital.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_right _ _
  have hLdLeL : (minU ((lossV - minU lossV L.posPnl) -
      minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm).toNat ≤ L.lockedMm.toNat := by
    rw [minU_toNat]
    exact Nat.min_le_right _ _
  have hCapDebFit : (minU (lossV - minU lossV L.posPnl) H.capital).toNat +
      (minU ((lossV - minU lossV L.posPnl) - minU (lossV - minU lossV L.posPnl) H.capital) L.lockedMm).toNat <
      2 ^ 64 := by
    omega
  let pb := minU lossV L.posPnl
  let fd := minU (lossV - pb) H.capital
  let ld := minU ((lossV - pb) - fd) L.lockedMm
  let sf := ((lossV - pb) - fd) - ld
  let buf := minU sf M.buffer
  let capDeb := fd + ld
  have hSfEq : sf = shortfallOf L M H := by simp only [sf, fd, ld, pb, hLossEq, shortfallOf]
  have hBufEq : buf = bufChargeOf L M H := by simp only [buf, bufChargeOf, hSfEq]
  have hCapEq : capDeb = capDebOf L M H := by simp only [capDeb, fd, ld, pb, hLossEq, capDebOf]
  have hab' : sf ≠ 0 → allowBankrupt = true := hSfEq ▸ hab
  rw [← hCapEq] at hCapDebLe hIns hTIns hPool hRes
  rw [← hBufEq] at hTBuf hIns hTIns hPool hRes
  obtain ⟨sB, hSfl, spB, cB⟩ := settleFirewallLoss_exists f cA lossV allowBankrupt hab' hPbLe hLdLe hCapDebFit
    hCapDebLe hTBuf hIns hTIns hPool hRes
  have wf := waterfallM_unchanged_fields M pb buf capDeb
  let Mwf := waterfallM M pb buf capDeb
  let H1 := { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld }
  let L1 := { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - pb } with
    lockedMm := L.lockedMm - ld }
  have hStWf : Mwf.status = STATUS_WINDDOWN := wf.2.1.trans hSt
  have cB' : Ctx s0 sB d m p (Core.Kernels.legPtrAt p i) (waterfallD D M pb buf capDeb) Mwf H1
      { L with lockedMm := L1.lockedMm } := cB.cc rfl rfl rfl rfl
  have hSpB : StackRoom sB 40 :=
    (StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hLossStep.1).of_sp_eq spB
  have hL1lock : L1.lockedMm.toNat ≤ H1.totalLockedMm.toNat := by
    dsimp only [L1, H1]
    rw [u64_sub_toNat hLdLeL, u64_sub_toNat hLdLe]
    omega
  have hH1cap : H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    dsimp only [H1]
    rw [u64_sub_toNat hFdLe, u64_sub_toNat hLdLe]
    omega
  have hSyncFits : SyncFits { L with lockedMm := L1.lockedMm } Mwf H1 := by
    refine ⟨hE1, hQm, hDm, hQi, hDi, ?_, ?_, hL1lock, hH1cap⟩
    · simp only [H1]
      exact hMm
    · simp only [H1]
      exact hIm
  obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
    finK_win_tail pf hi curSlot (kSideOf L M) (L.posPnl - pb) sf
      cB' hSpB hStWf hs hr hSyncFits
  have hStepTot : StackStep s s' 48 := (hLossStep.1.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega)
  have hRun : Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok sf s' := by
    unfold Core.Kernels.settleAndRefreshLeg
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
    rw [ite_eq_left hact]
    refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
      (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
    refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
    rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
    rw [ite_eq_right (by simpa using hNotGt), ite_eq_left (by simpa using hLt)]
    refine bind_step hCeil (bind_step hSfl ?_)
    dsimp only
    by_cases hsfPos : sf > 0
    · rw [ite_eq_left hsfPos]
      refine bind_step ((Market.get_status_ok_iff ..).mpr ⟨congrArg Market.status cB.rm.symm, rfl⟩) ?_
      refine bind_step ((Market.get_buffer_ok_iff ..).mpr ⟨congrArg Market.buffer cB.rm.symm, rfl⟩) ?_
      have hne : (Mwf.status == STATUS_ACTIVE) = false := beq_false_of_ne (by
        rw [hStWf]
        decide)
      rw [hne, Bool.false_and, ite_eq_right (by decide)]
      exact hTail
    · rw [ite_eq_right hsfPos]
      exact hTail
  have hDwf : waterfallD D M pb buf capDeb =
      waterfallD D M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H) := by
    simp only [pb, hLossEq, hBufEq, hCapEq]
  have hMwf : Mwf =
      waterfallM M (minU (lossOf L M) L.posPnl) (bufChargeOf L M H) (capDebOf L M H) := by
    simp only [Mwf, pb, hLossEq, hBufEq, hCapEq]
  have hHEq : syncH H1 { L with lockedMm := L1.lockedMm } nM nI =
      syncH { H with
          capital := H.capital - minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital
          totalLockedMm := H.totalLockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
            minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm }
        { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - minU (lossOf L M) L.posPnl } with
          lockedMm := L.lockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
            minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm }
        nM nI := by
    unfold syncH
    dsimp only [H1, L1]
    simp only [pb, fd, ld, hLossEq]
  have hLEq : syncL { { L with lockedMm := L1.lockedMm } with entryK := kSideOf L M, posPnl := L.posPnl - pb }
      Mwf.lastOracleSlot H1 curSlot nM nI =
      syncL { { { L with entryK := kSideOf L M } with posPnl := L.posPnl - minU (lossOf L M) L.posPnl } with
          lockedMm := L.lockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
            minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm }
        M.lastOracleSlot
        { H with
          capital := H.capital - minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital
          totalLockedMm := H.totalLockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
            minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm }
        curSlot nM nI := by
    unfold syncL
    rw [wf.2.2.2.2.2.1]
    dsimp only [H1, L1]
    simp only [pb, fd, ld, hLossEq]
  have hLF' : LockFacts (L.lockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
      minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm) nM
      (H.capital - minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital)
      (H.totalLockedMm - minU ((lossOf L M - minU (lossOf L M) L.posPnl) -
        minU (lossOf L M - minU (lossOf L M) L.posPnl) H.capital) L.lockedMm) := by
    simpa only [L1, H1, pb, fd, ld, hLossEq] using hLF
  exact ⟨s', nM, nI, hSfEq ▸ hRun, hnM.trans (margin_congr_losing ..), hnI.trans (margin_congr_losing ..),
    cFin.cc hDwf hMwf hHEq hLEq, hStepTot, hLF'⟩

/-- `settleAndRefreshLeg` on a non-losing open leg (`L.entryK ≤ kSideOf L M`) in `STATUS_WINDDOWN`. -/
theorem settle_nonlosing_win_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) (allowBankrupt : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : StackRoom s 48)
    (hSt : M.status = STATUS_WINDDOWN) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M }
        (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M }
          M.lastOracleSlot H curSlot nM nI) ∧
      StackStep s s' 48 ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  by_cases hg : kSideOf L M > L.entryK
  · obtain ⟨rg, sA, hrg, stA, memA⟩ := mulDiv64Sat_ok_clean L.rawBasis (kSideOf L M - L.entryK)
      (POS_SCALE * K_SCALE) s (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, _⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly f memA
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, Core.Kernels.creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = Core.Kernels.satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    have cAB : Ctx s0 sB d m p (Core.Kernels.legPtrAt p i) D
        { M with totalPosPnl := M.totalPosPnl + winGain L M } H L :=
      (cA.trans cB).cc rfl (by rw [hwin]) rfl rfl
    have hSpB : StackRoom sB 40 :=
      (StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) stA).of_sp_eq spB
    have hFB : SyncFits L { M with totalPosPnl := M.totalPosPnl + winGain L M } H := hF
    obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      finK_win_tail pf hi curSlot (kSideOf L M) (L.posPnl + winGain L M) 0
        cAB hSpB hSt hs hr hFB
    have hStep : StackStep s s' 48 := (stA.trans (StackStep.of_sp_eq_left spB stTail)).mono (by omega)
    have hRun : Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok 0 s' := by
      unfold Core.Kernels.settleAndRefreshLeg
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
      rw [ite_eq_left hact]
      refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
        (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
      refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
      rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
      rw [ite_eq_left hg]
      refine bind_step hrg (bind_step (hwin ▸ hcs) ?_)
      exact hTail
    exact ⟨s', nM, nI, hRun, hnM, hnI, cFin, hStep, hLF⟩
  · have hNotGt : ¬ (L.entryK > kSideOf L M) := UInt64.not_lt.mpr hk
    have hw0 : winGain L M = 0 := by rw [winGain, ite_eq_right hg]
    obtain ⟨s', nM, nI, hTail, hnM, hnI, cFin, stTail, hLF⟩ :=
      finK_win_tail pf hi curSlot (kSideOf L M) L.posPnl 0 c (hSp.mono (by omega)) hSt hs hr hF
    have hRun : Core.Kernels.settleAndRefreshLeg d m p i curSlot allowBankrupt s = .ok 0 s' := by
      unfold Core.Kernels.settleAndRefreshLeg
      refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
      refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨congrArg Leg.posPnl c.rl.symm, rfl⟩) ?_
      rw [ite_eq_left hact]
      refine bind_step (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
        (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
      refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨congrArg Leg.entryK c.rl.symm, rfl⟩) ?_
      rw [show (if L.side = SIDE_LONG then M.kLong else M.kShort) = kSideOf L M from rfl]
      rw [ite_eq_right hg, ite_eq_right hNotGt]
      exact hTail
    refine ⟨s', nM, nI, hRun, hnM, hnI, ?_, stTail.mono (by omega), hLF⟩
    rw [hw0, UInt64.add_zero, UInt64.add_zero]
    exact cFin

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a solvent/refreshed leg
    (`bk = 0`, `entryK = kSide`, `lastOracleSlot ≠ curSlot ∨ postOracle = 1`, `cachedMm = expMm`),
    even on an arbitrarily stale oracle in `STATUS_WINDDOWN`. -/
theorem verifyLegFreshAgainstMkt_solvent_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size) (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hbk : L.bankruptMark = 0)
    (hK : L.entryK = kSideOf L M) (hOrac : M.lastOracleSlot ≠ curSlot ∨ L.postOracle = 1)
    (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (hSp : StackRoom s 24)
    (hE1 : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hDm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, sA, hEffRun, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (hSp.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (hSp.mono (by omega)) hEffRun
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (hSp.mono (by omega)) stA
  obtain ⟨nM, sB, hCmRun, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ hE1) (value ▸ hDm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA hCmRun
  have mmNat := newMargin_toNat value mVal rfl
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmNat
  have mmOk : (L.cachedMm == if (decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true then M.minMm else nM) =
      true := by
    apply beq_iff_eq.mpr
    apply UInt64.toNat_inj.mp
    rw [hCm, ← mmNat]
  have hLB := (Leg.read_eq_of_memStackOr hvL memA (by simp)).trans hL
  have hLC := (Leg.read_eq_of_memStackOr hvL memB (by simp)).trans hLB
  subst hL hM
  have kRun := load_sideSel s (AccountView.dataPtr mkt) (Leg.read s lp).side
    Market.kLongOff Market.kShortOff _ _ rfl rfl
  have oiRun := load_sideSel s (AccountView.dataPtr mkt) (Leg.read s lp).side
    Market.oiLongOff Market.oiShortOff _ _ rfl rfl
  have rawRun := load_sideSel s (AccountView.dataPtr mkt) (Leg.read s lp).side
    Market.rawBasisLongOff Market.rawBasisShortOff _ _ rfl rfl
  refine ⟨sB, ?_, (stA.trans stB).mono (by omega), memA.trans_same memB⟩
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  refine bind_step (rfl : AccountView.dataLen mkt s = .ok (s.readU64 (mkt + ABI.accDataLenOffset)) s) ?_
  refine bind_step (guard (beq_iff_eq.mpr hLen)) ?_
  refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (beq_iff_eq.mpr hMagic)) ?_)
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step kRun ?_)
  refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
  rw [ite_eq_left (by simp [hbk])]
  refine bind_step (guard (beq_iff_eq.mpr hbk)) (bind_step (guard (beq_iff_eq.mpr hK)) ?_)
  refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Leg.get_postOracle_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
  have hOrB : (((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != curSlot) ||
      ((Leg.read s lp).postOracle == 1)) = true := by
    rcases hOrac with hNe | hPo
    · exact (Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hNe))
    · exact (Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr hPo))
  refine bind_step (guard hOrB) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step oiRun (bind_step rawRun ?_))
  refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Market.get_imBps_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)))
  refine bind_step hEffRun (bind_step hCmRun (bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_))
  have hGuardMm : ((Leg.read sB lp).cachedMm ==
      (if (decide ((Leg.read s lp).rawBasis > 0) &&
          decide (nM < (Market.read s (AccountView.dataPtr mkt)).minMm)) = true
        then (Market.read s (AccountView.dataPtr mkt)).minMm else nM)) = true := by
    rw [show (Leg.read sB lp).cachedMm = (Leg.read s lp).cachedMm from congrArg Leg.cachedMm hLC]
    exact mmOk
  refine bind_step (guard hGuardMm) ?_
  rfl

/-- `verifyLegFreshAgainstMkt` with `requireLocked = false` succeeds for a bankrupt-marked leg
    (`bk ≠ 0`, `entryK > kSide`, `loss > posPnl + capital + lockedMm`). -/
theorem verifyLegFreshAgainstMkt_bankrupt_exists (pflData lp mkt progId curSlot : UInt64)
    {s : SvmState} {L : Leg} {M : Market} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid pflData PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hM : Market.read s (AccountView.dataPtr mkt) = M)
    (hH : PortfolioHeader.read s pflData = H)
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hbk : L.bankruptMark ≠ 0) (hLt : kSideOf L M < L.entryK)
    (hAvail : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M).toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot false s = .ok () s' ∧
      StackStep s s' 24 ∧ MemStackOr s s' (fun _ => False) := by
  obtain ⟨lossV, sA, hCeil, hLossNat, hLossMem⟩ := ceil_sat_run (a := L.rawBasis)
    (b := L.entryK - kSideOf L M) (d := POS_SCALE * K_SCALE) (by decide) (hSp.mono (by omega))
  have hLossStep := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hCeil).2
  have hLossEq : lossV = lossOf L M :=
    (UInt64.ofNat_toNat (x := lossV)).symm.trans (congrArg UInt64.ofNat hLossNat)
  have hLA := (Leg.read_eq_of_memStackOr hvL hLossMem (by simp)).trans hL
  have hHA := (PortfolioHeader.read_eq_of_memStackOr hvH hLossMem (by simp)).trans hH
  have hAvailV : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < lossV.toNat := hLossEq ▸ hAvail
  have hFit1 : L.posPnl.toNat + H.capital.toNat < 2 ^ 64 := by
    have := lossV.toNat_lt
    omega
  have hFit2 : (L.posPnl + H.capital).toNat + L.lockedMm.toNat < 2 ^ 64 := by
    rw [u64_add_toNat hFit1]
    have := lossV.toNat_lt
    omega
  have hGt : L.posPnl + H.capital + L.lockedMm < lossV := UInt64.lt_iff_toNat_lt.mpr (by
    rw [u64_add_toNat hFit2, u64_add_toNat hFit1]
    exact hAvailV)
  subst hL hM hH
  have kRun := load_sideSel s (AccountView.dataPtr mkt) (Leg.read s lp).side
    Market.kLongOff Market.kShortOff _ _ rfl rfl
  refine ⟨sA, ?_, hLossStep.1.mono (by omega), hLossMem⟩
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  refine bind_step (rfl : AccountView.dataLen mkt s = .ok (s.readU64 (mkt + ABI.accDataLenOffset)) s) ?_
  refine bind_step (guard (beq_iff_eq.mpr hLen)) ?_
  refine bind_step ((Market.get_magic_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step (guard (beq_iff_eq.mpr hMagic)) ?_)
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step kRun ?_)
  refine bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨rfl, rfl⟩)
    (bind_step ((Leg.get_bankruptMark_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_)
  rw [ite_eq_right (by simpa [beq_iff_eq] using hbk)]
  refine bind_step (guard (decide_eq_true hLt))
    (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) (bind_step hCeil ?_))
  refine bind_step (fieldRun Leg.posPnl hLA) (bind_step (fieldRun PortfolioHeader.capital hHA) ?_)
  refine bind_step (checkedAdd64_succeeds _ _ sA hFit1) ?_
  refine bind_step (fieldRun Leg.lockedMm hLA) ?_
  refine bind_step (checkedAdd64_succeeds _ _ sA hFit2) ?_
  exact guard (decide_eq_true hGt)

theorem nextCursor_of_hdrUnchanged {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} {i : Fin n}
    (hi : i.val < metas.length) (hnd : b.nonDup i = true) (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    AccountView.nextCursor (b.slotPtr i.val) s = .ok (b.slotPtr (i.val + 1)) s := by
  have hPre := b.nextCursor_at hi
  have hInfo := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h2_1 := hInfo.2.1
  have hSv : SpanValid (b.slotPtr i.val) 88 :=
    ⟨Nat.le_trans hSt hInfo.1, Nat.lt_of_le_of_lt (by
      rw [h88]
      omega) h2_1⟩
  have hU8 : s.readU8 (b.slotPtr i.val) = b.sPre.readU8 (b.slotPtr i.val) := by
    have h0 := (hHdr.readU8 hSv (off := 0) (by decide)).symm
    simpa only [u64_add_0] using h0
  have hU64 : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) :=
    (hHdr.readU64 hSv (by decide)).symm
  have hNd : s.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := hU8.trans hInfo.2.2.1
  have hPreNd : b.sPre.readU8 (b.slotPtr i.val) = ABI.nonDupMarker := hInfo.2.2.1
  unfold AccountView.nextCursor at hPre ⊢
  obtain ⟨w1, s1, hr1, hr1k⟩ := (bind_ok_iff ..).mp hPre
  obtain ⟨hw1, rfl⟩ := (rawLoadU8_ok_iff ..).mp hr1
  subst hw1
  rw [ite_eq_left (beq_iff_eq.mpr hPreNd)] at hr1k
  obtain ⟨dlen, s2, hr2, hr2k⟩ := (bind_ok_iff ..).mp hr1k
  obtain ⟨hdlen, rfl⟩ := (rawLoadU64_ok_iff ..).mp hr2
  obtain ⟨hRes, _⟩ := (pure_ok_iff ..).mp hr2k
  refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨hNd.symm, rfl⟩) ?_
  rw [ite_eq_left (by decide)]
  refine bind_step ((rawLoadU64_ok_iff ..).mpr ⟨(hU64.trans hdlen.symm).symm, rfl⟩) ?_
  rw [hRes]
  rfl

private theorem findMktInTrailLoop_step {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    ∀ rem k : Nat, k + rem = trailing.length → k ≤ r.val →
      Core.Kernels.findMktInTrailLoop (b.slotPtr (3 + k)) lpKey (UInt64.ofNat rem) s =
        .ok (b.slotPtr (3 + r.val)) s := by
  intro rem
  induction rem with
  | zero =>
    intro k hSum hLe
    omega
  | succ rem' ih =>
    intro k hSum hLe
    have hkLt : k < trailing.length := by omega
    have hSpecsLen : b.specs.length = 3 + trailing.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length, hmLen] using hLen
    have h64 : 3 + trailing.length < 2 ^ 64 := hSpecsLen ▸ b.validInput.lenLt64
    have hrk : (UInt64.ofNat (rem' + 1) > 0) := UInt64.lt_iff_toNat_lt.mpr (by
      have hfit : rem' + 1 < 2 ^ 64 := by omega
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit, UInt64.toNat_zero]
      omega)
    have hremSub : UInt64.ofNat (rem' + 1) - 1 = UInt64.ofNat rem' := by
      apply UInt64.toNat_inj.mp
      have hfit1 : rem' + 1 < 2 ^ 64 := by omega
      have hfit0 : rem' < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hfit1
      rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit1]
        exact by
          show 1 ≤ rem' + 1
          omega))]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit0]
      rfl
    let idxFin : Fin n := ⟨3 + k, by omega⟩
    have hSlot := b.slot_hdr_info_of_unchanged (hNd idxFin) (hHdr idxFin)
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have h2_2 : (b.slotPtr (3 + k)).toNat + 88 +
        (s.readU64 (b.slotPtr (3 + k) + ABI.accDataLenOffset)).toNat < 2 ^ 64 := hSlot.2.2.2.2
    have hSv88 : SpanValid (b.slotPtr (3 + k)) 88 :=
      ⟨Nat.le_trans hSt hSlot.2.2.2.1, Nat.lt_of_le_of_lt (by
        rw [h88]
        omega) h2_2⟩
    have hMark : s.readU8 (b.slotPtr (3 + k)) = ABI.nonDupMarker := by
      have h0 := ((hHdr idxFin).readU8 hSv88 (off := 0) (by decide)).symm
      rw [u64_add_0] at h0
      exact h0.trans (b.slot_info (hNd idxFin)).2.2.1
    have hKeyAt : readPubkey s (AccountView.keyPtr (b.slotPtr (3 + k))) = trailing[k] :=
      hSlot.1.trans (hKeys ⟨k, hkLt⟩)
    rw [Core.Kernels.findMktInTrailLoop, dite_eq_left hrk]
    refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hMark)]
    by_cases heq : k = r.val
    · have hMatchK : readPubkey s (AccountView.keyPtr (b.slotPtr (3 + k))) = readPubkey s lpKey := by
        rw [hKeyAt, hMatch]
        simp only [heq]
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (3 + k))) lpKey s = .ok true s :=
        (pubkeyEq_ok_iff _ _ _ _ _).mpr ⟨(decide_eq_true hMatchK).symm, rfl⟩
      exact bind_step hPk (by simp [heq])
    · have hNePk : trailing[k] ≠ trailing[r.val] :=
        (List.pairwise_iff_getElem.mp hTrailNd) k r.val hkLt r.isLt (Nat.lt_of_le_of_ne hLe heq)
      have hPk : pubkeyEq (AccountView.keyPtr (b.slotPtr (3 + k))) lpKey s = .ok false s :=
        (pubkeyEq_ok_iff _ _ _ _ _).mpr
          ⟨(decide_eq_false (fun (e : readPubkey s (AccountView.keyPtr (b.slotPtr (3 + k))) = readPubkey s lpKey) =>
            hNePk (hKeyAt.symm.trans (e.trans hMatch)))).symm, rfl⟩
      have hNext := nextCursor_of_hdrUnchanged (i := idxFin) (by omega) (hNd idxFin) (hHdr idxFin)
      have hIh := ih (k + 1) (by omega) (by omega)
      rw [show (3 + k) + 1 = 3 + (k + 1) from by omega] at hNext
      rw [hremSub]
      exact bind_step hPk (by
        rw [ite_eq_right (by decide)]
        exact bind_step hNext hIh)

/-- `findMktInTrailLoop` resolves any market key present in `trailing` to its exact slot pointer. -/
theorem findMktInTrailLoop_mem {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    Core.Kernels.findMktInTrailLoop (b.slotPtr 3) lpKey (UInt64.ofNat trailing.length) s =
      .ok (b.slotPtr (3 + r.val)) s := by
  simpa only [Nat.add_zero] using findMktInTrailLoop_step trailing hLen hmLen hNd hHdr hKeys hTrailNd
    lpKey r hMatch trailing.length 0 (Nat.zero_add _) (Nat.zero_le _)

private theorem close_floor_run {a b d : UInt64} {s : SvmState} (room : StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩

private theorem close_deriveAdl_run (oi r : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) := by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
  have product := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
  obtain ⟨t, run, mem, _⟩ := close_floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩

private theorem close_oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := close_floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩

/-- Wind-down `closeSingleLegSide` succeeds for any `rawB ≤ rawSide`, updating `oiSide`, `rawBasisSide`,
    and `adlSide` via `closeWdM`. -/
theorem close_wd_run_clean {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := close_oiRed_run oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _ (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)
  have readRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisLong f c₁ (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisShort f c₁ (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp₂.trans sp₁)
    obtain ⟨_, adl, fw⟩ := close_deriveAdl_run (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c₂.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post

/-! ### 5. Req 1: Constructive `RefreshLeg` (`optFlag = 0` & `optFlag = 2` `probeBankrupt` Sibling Sequences) -/

def refreshSolIx : ByteArray := ⟨#[IxOp.refreshLeg, 0]⟩

private theorem freeLegIfEmpty_open_noop {s : SvmState} {p idx : UInt64}
    (hSide : (Leg.read s (Core.Kernels.legPtrAt p idx)).side ≠ SIDE_FLAT) :
    Core.Kernels.freeLegIfEmpty p idx s = .ok () s := by
  unfold Core.Kernels.freeLegIfEmpty
  refine bind_step ((Leg.get_active_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
  by_cases hA : ((Leg.read s (Core.Kernels.legPtrAt p idx)).active != 0) = true
  · rw [ite_eq_left hA]
    refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [beq_false_of_ne hSide, Bool.false_and, Bool.false_and, Bool.false_and, ite_eq_right (by decide)]
    rfl
  · rw [ite_eq_right hA]
    rfl

private theorem optFlag_byte_read {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c metas [] ix pid) {clk : SvmState} (hLen : 2 ≤ ix.size)
    (clockFrame : MemStackOr S.slots.sPre clk (fun _ => False)) (hByte : byteArrayRead ix 1 = v) :
    loadU8 (ixSlice S.slots).ptr 1 clk = .ok v clk := by
  refine (loadU8_ok_iff ..).mpr ⟨?_, rfl⟩
  have hLen' : (1 : UInt64).toNat + 1 ≤ (ixSlice S.slots).len.toNat := by
    change (1 : UInt64).toNat + 1 ≤ S.slots.ixSlice.len.toNat
    rw [S.slots.ixSlice_len_toNat]
    exact hLen
  exact ((clockFrame.readU8_outside S.slots.ixSpanValid hLen' (by simp)).trans
    ((S.ixByte 1 hLen).trans hByte)).symm

private theorem syncL_losing_preserved (L : Leg) (k pp lk lo : UInt64) (H : PortfolioHeader)
    (slot nM nI : UInt64) :
    let L' := syncL { { { L with entryK := k } with posPnl := pp } with lockedMm := lk } lo H slot nM nI
    L'.side = L.side ∧ L'.rawBasis = L.rawBasis ∧ L'.cachedMm = nM ∧ L'.entryK = k ∧
    L'.postOracle = (if (lo == slot) = true then 1 else 0) ∧
    L'.active = L.active ∧ L'.market = L.market ∧ L'.posPnl = pp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem flat_zero_fields (L : Leg) (b0 : UInt64) (c0 : UInt8) (d0 e0 : UInt64) :
    let Lf := { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
      cachedMm := 0, cachedIm := 0, lastRefreshSlot := b0, bankruptMark := 0, postOracle := c0 }
    let Lf2 := { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
      cachedMm := d0, cachedIm := e0, lastRefreshSlot := b0, bankruptMark := 0, postOracle := c0 }
    Lf.active = L.active ∧ Lf.side = SIDE_FLAT ∧ Lf.rawBasis = 0 ∧ Lf.posPnl = L.posPnl ∧
    Lf2.active = L.active :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem with_totalPosPnl_preserved (M : Market) (tp : UInt64) :
    ({ M with totalPosPnl := tp }).lastOracleSlot = M.lastOracleSlot ∧
    ({ M with totalPosPnl := tp }).kLong = M.kLong ∧
    ({ M with totalPosPnl := tp }).kShort = M.kShort ∧
    ({ M with totalPosPnl := tp }).oiLong = M.oiLong ∧
    ({ M with totalPosPnl := tp }).oiShort = M.oiShort ∧
    ({ M with totalPosPnl := tp }).rawBasisLong = M.rawBasisLong ∧
    ({ M with totalPosPnl := tp }).rawBasisShort = M.rawBasisShort ∧
    ({ M with totalPosPnl := tp }).markPrice = M.markPrice ∧
    ({ M with totalPosPnl := tp }).mmBps = M.mmBps :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem syncL_fields (L : Leg) (lo : UInt64) (H : PortfolioHeader) (slot nM nI : UInt64) :
    (syncL L lo H slot nM nI).active = L.active ∧
    (syncL L lo H slot nM nI).side = L.side ∧
    (syncL L lo H slot nM nI).marketId = L.marketId :=
  ⟨rfl, rfl, rfl⟩

private theorem with_entryK_fields (L : Leg) (k : UInt64) :
    ({ L with entryK := k }).active = L.active ∧
    ({ L with entryK := k }).side = L.side ∧
    ({ L with entryK := k }).marketId = L.marketId :=
  ⟨rfl, rfl, rfl⟩

private theorem with_posPnl_fields (L : Leg) (pp : UInt64) :
    ({ L with posPnl := pp }).active = L.active ∧
    ({ L with posPnl := pp }).side = L.side ∧
    ({ L with posPnl := pp }).marketId = L.marketId :=
  ⟨rfl, rfl, rfl⟩

private theorem with_lockedMm_fields (L : Leg) (lk : UInt64) :
    ({ L with lockedMm := lk }).active = L.active ∧
    ({ L with lockedMm := lk }).side = L.side ∧
    ({ L with lockedMm := lk }).marketId = L.marketId :=
  ⟨rfl, rfl, rfl⟩

private theorem stampL_fields (L : Leg) (slot : UInt64) :
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).active = L.active ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).marketId = L.marketId :=
  ⟨rfl, rfl⟩

/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for any non-losing open leg,
    regardless of open interest (`oiLong`/`oiShort ≥ 0`) or oracle staleness. -/
theorem op10_refreshLeg_winddown_nonlosing_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (notLosing : (portfolioLayout.readSlotBytes f.data idx.toNat).entryK ≤
      kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        PortfolioHeader.readBytes f'.data = syncH H0 L0 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let S := exitSetup (ix := refreshSolIx) pid (by decide) distinct hd hm hf size
  let b : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid 3 := S.slots
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨active, marketId, marketKey⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 48 := by
    rw [StackRoom, hspv]
    decide
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_nonlosing_win_run pf idxLt c.slot false c0 room winddown openLeg positive notLosing syncFits
  have hSideFin : (Leg.read sFin (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).side ≠ SIDE_FLAT := by
    rw [congrArg Leg.side cFin.rl, (syncL_fields _ _ _ _ _ _).2.1, (with_posPnl_fields _ _).2.1,
      (with_entryK_fields _ _).2.1]
    exact openLeg
  have hFree := freeLegIfEmpty_open_noop (p := b.dataPtr 2) (idx := idx) hSideFin
  have hOpt := optFlag_byte_read S (v := 0) (by decide) clockFrame rfl
  have hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sFin := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) <|
      bind_step clock <| scan _ _ ?_
    rw [ite_eq_left (show UInt64.ofNat refreshSolIx.size ≥ 2 by decide)]
    refine bind_step hOpt ?_
    dsimp only
    rw [ite_eq_right (by decide)]
    exact bind_step (guard (by decide)) (bind_step hSettle hFree)
  refine ⟨sFin, nM, nI, hRun, (route_serialized bounds (by decide)).trans hRun, hnM, hnI, ?_⟩
  apply epi clk sFin clockFrame (op17_wall_of_ctx (pf.leg idxLt) cFin)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans cFin.rd, eM.trans cFin.rm, eH.trans cFin.rh, eL.trans cFin.rl, eO⟩

/-- Constructive `RefreshLeg` (`optFlag = 0`) in `STATUS_WINDDOWN` for a small-loss open leg whose loss
    is fully absorbed by `posPnl + capital + lockedMm` (`shortfallOf = 0`). -/
theorem op10_refreshLeg_winddown_zero_shortfall_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (d m f : ChainAcct) (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] refreshSolIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
    (hsf0 : shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0)
    (hPbLe : (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
      (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl).toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLdLe : (minU ((lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
        (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl) -
      minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) -
        minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
          (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
        (PortfolioHeader.readBytes f.data).capital)
      (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hCapDebLe : (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)).toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hTIns : (Dex.readBytes d.data).totalInsurance.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hPool : (Market.readBytes m.data).realizedPool.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (hRes : (Dex.readBytes d.data).totalResidual.toNat + (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat < 2 ^ 64)
    (syncFits : SyncFits (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data)) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
    let loss := lossOf L0 M0
    let pb := minU loss L0.posPnl
    let fd := minU (loss - pb) H0.capital
    let ld := minU ((loss - pb) - fd) L0.lockedMm
    let capDeb := capDebOf L0 M0 H0
    let H1 := { H0 with capital := H0.capital - fd, totalLockedMm := H0.totalLockedMm - ld }
    let L1 := { { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl - pb } with
      lockedMm := L0.lockedMm - ld }
    ∃ t nM nI, Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO
        (serializeTx c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid) = .ok () t ∧
      nM.toNat = newMarginNat L0 M0 M0.mmBps ∧ nI.toNat = newMarginNat L0 M0 M0.imBps ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = waterfallD D0 M0 pb 0 capDeb ∧
        Market.readBytes m'.data = waterfallM M0 pb 0 capDeb ∧
        PortfolioHeader.readBytes f'.data = syncH H1 L1 nM nI ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat =
          syncL L1 M0.lastOracleSlot H1 c.slot nM nI ∧
        (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let S := exitSetup (ix := refreshSolIx) pid (by decide) distinct hd hm hf size
  let b : TxSlotBundle c (op17Metas dexKey mktKey pflKey) [] refreshSolIx pid 3 := S.slots
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨active, marketId, marketKey⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 48 := by
    rw [StackRoom, hspv]
    decide
  have hBuf0 : bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
      (PortfolioHeader.readBytes f.data) = 0 := by
    simp [bufChargeOf, hsf0, minU]
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm, hlock, hcap⟩ := syncFits
  obtain ⟨sFin, nM, nI, hSettle, hnM, hnI, cFin, -, -⟩ :=
    settle_losing_win_run pf idxLt c.slot false c0 room winddown openLeg positive hLt
      (fun h => absurd hsf0 h) hPbLe hLdLe hCapDebLe (by simp [hBuf0])
      (by simpa [hBuf0] using hIns) (by simpa [hBuf0] using hTIns)
      (by simpa [hBuf0] using hPool) (by simpa [hBuf0] using hRes)
      hE1 hQm hDm hQi hDi hMm hIm hlock hcap
  have hSideFin : (Leg.read sFin (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).side ≠ SIDE_FLAT := by
    rw [congrArg Leg.side cFin.rl, (syncL_fields _ _ _ _ _ _).2.1, (with_lockedMm_fields _ _).2.1,
      (with_posPnl_fields _ _).2.1, (with_entryK_fields _ _).2.1]
    exact openLeg
  have hFree := freeLegIfEmpty_open_noop (p := b.dataPtr 2) (idx := idx) hSideFin
  have hOpt := optFlag_byte_read S (v := 0) (by decide) clockFrame rfl
  have hRun : Core.TradeAndLiqOps.handleRefreshLeg ACC_MEM_LO b.sPre = .ok () sFin := by
    unfold Core.TradeAndLiqOps.handleRefreshLeg
    refine bind_step (dexMarketPortfolio_unpack b rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) <|
      bind_step clock <| scan _ _ ?_
    rw [ite_eq_left (show UInt64.ofNat refreshSolIx.size ≥ 2 by decide)]
    refine bind_step hOpt ?_
    dsimp only
    rw [ite_eq_right (by decide)]
    exact bind_step (guard (by decide)) (bind_step hSettle hFree)
  refine ⟨sFin, nM, nI, hRun, (route_serialized bounds (by decide)).trans hRun, hnM, hnI, ?_⟩
  apply epi clk sFin clockFrame (op17_wall_of_ctx (pf.leg idxLt) cFin)
  intro d' m' f' eD eM eH eL eO
  exact ⟨eD.trans (hBuf0 ▸ cFin.rd), eM.trans (hBuf0 ▸ cFin.rm), eH.trans cFin.rh, eL.trans cFin.rl, eO⟩

/-- Constructive `RefreshLeg(optFlag = 2, probeBankrupt)` in `STATUS_WINDDOWN`: marks the losing
    bankrupt leg (`bankruptMark := 1`, `lastRefreshSlot := c.slot`) via `Core.dispatch` without mutating
    dex, market, header, or sibling slots. -/
theorem op10_probeBankrupt_winddown_constructive (E : Pr) {dexKey mktKey pflKey : Pubkey}
    {c : Chain} {d m f : ChainAcct} {idx : UInt64}
    (cdb : ChainDataBounded c) (nd : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (da : Acc E.pid dexKey d f) (ma : MAcc E.pid dexKey m)
    (_winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (po : Pk mktKey (Market.readBytes m.data) (PortfolioHeader.readBytes f.data) (VW f) idx) :
    ∃ c' d' m' f', StpOp E IxOp.refreshLeg c c' ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts mktKey = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data = Market.readBytes m.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      portfolioLayout.readSlotBytes f'.data idx.toNat =
        { portfolioLayout.readSlotBytes f.data idx.toNat with bankruptMark := 1, lastRefreshSlot := c.slot } ∧
      (∀ j, j < 8 → j ≠ idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey → c'.accts k = c.accts k :=
by
  obtain ⟨c', d', m', f', st, rest⟩ := op10_probeBankrupt_marks_leg E cdb nd hd hm hf da ma po
  exact ⟨c', d', m', f', st.1, rest⟩

/-- One solvent sibling leg refresh target for `RefreshLeg(optFlag = 0)`. -/
structure RefreshSol where
  mkt : Pubkey
  macct : ChainAcct
  idx : UInt64

/-- Header update after `RefreshLeg(optFlag = 0)` on `L` against `M`. -/
def nextSolH (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  syncH H L (UInt64.ofNat (newMarginNat L M M.mmBps)) (UInt64.ofNat (newMarginNat L M M.imBps))

/-- Single-step preconditions for refreshing a non-losing solvent sibling leg in `STATUS_WINDDOWN`. -/
structure SolOk (pid dexKey : Pubkey) (c : Chain) (H : PortfolioHeader) (f : ChainAcct)
    (sol : RefreshSol) : Prop where
  hm : c.accts sol.mkt = some sol.macct
  ma : MAcc pid dexKey sol.macct
  wind : (Market.readBytes sol.macct.data).status = STATUS_WINDDOWN
  lt : sol.idx.toNat < 8
  first : ∀ j < sol.idx.toNat, (portfolioLayout.readSlotBytes f.data j).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j).marketId ≠ (Market.readBytes sol.macct.data).marketId
  target : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.active ≠ 0 ∧ L.marketId = M.marketId ∧ L.market = sol.mkt ∧ L.side ≠ SIDE_FLAT ∧
      0 < L.rawBasis.toNat
  notLosing : let L := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    let M := Market.readBytes sol.macct.data
    L.entryK ≤ kSideOf L M
  fits : SyncFits (portfolioLayout.readSlotBytes f.data sol.idx.toNat) (Market.readBytes sol.macct.data) H

/-- Recursive preconditions over a sequence of solvent sibling `RefreshLeg(optFlag = 0)` steps. -/
def SolAllFit (pid dexKey : Pubkey) (c : Chain) (f : ChainAcct) : List RefreshSol → PortfolioHeader → Prop
  | [], _ => True
  | s :: ss, H =>
    SolOk pid dexKey c H f s ∧
      SolAllFit pid dexKey c f ss (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
        (Market.readBytes s.macct.data))

/-- Deterministic portfolio header after refreshing `sols` sequentially. -/
def foldSolH (f : ChainAcct) (H : PortfolioHeader) : List RefreshSol → PortfolioHeader
  | [] => H
  | s :: ss => foldSolH f (nextSolH H (portfolioLayout.readSlotBytes f.data s.idx.toNat)
      (Market.readBytes s.macct.data)) ss

theorem stepsNOp_slot_eq {E : Pr} {op : UInt8} :
    ∀ {k : Nat} {a b : Chain}, StepsNOp E op k a b → b.slot = a.slot
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨_, h1, h2⟩ =>
    (stepsNOp_slot_eq h2).trans (by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h1
      rfl)

private theorem stepsN_append (E : Pr) (op : UInt8) :
    ∀ n m a b c, StepsNOp E op n a b → StepsNOp E op m b c → StepsNOp E op (n + m) a c
  | 0, _, _, _, _, rfl, h2 => by simpa using h2
  | n + 1, m, _, _, _, ⟨x, hx, h1⟩, h2 => by
    rw [Nat.add_right_comm]
    exact ⟨x, hx, stepsN_append E op n m x _ _ h1 h2⟩

/-- One `RefreshLeg(optFlag = 0)` step on a non-losing solvent sibling leg. -/
theorem refresh_sol_step (E : Pr) {dexKey pflKey : Pubkey} {c : Chain} {d f : ChainAcct}
    (sol : RefreshSol) (cdb : ChainDataBounded c) (nd : [dexKey, sol.mkt, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hs : SolOk E.pid dexKey c (PortfolioHeader.readBytes f.data) f sol) :
    let M0 := Market.readBytes sol.macct.data
    let H0 := PortfolioHeader.readBytes f.data
    let L0 := portfolioLayout.readSlotBytes f.data sol.idx.toNat
    ∃ c' d' m' f', (StpOp E IxOp.refreshLeg c c' ∧
      ExactTx E (op17Metas dexKey sol.mkt pflKey) refreshSolIx c c') ∧ ChainDataBounded c' ∧
      c'.accts dexKey = some d' ∧ c'.accts sol.mkt = some m' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ MAcc E.pid dexKey m' ∧
      Dex.readBytes d'.data = Dex.readBytes d.data ∧
      Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
      PortfolioHeader.readBytes f'.data = nextSolH H0 L0 M0 ∧
      (∃ nM nI : UInt64, nM.toNat = newMarginNat L0 M0 M0.mmBps ∧
        nI.toNat = newMarginNat L0 M0 M0.imBps ∧
        portfolioLayout.readSlotBytes f'.data sol.idx.toNat =
          syncL { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl + winGain L0 M0 }
            M0.lastOracleSlot H0 c.slot nM nI) ∧
      (∀ j, j < 8 → j ≠ sol.idx.toNat →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧ ∀ k, k ≠ dexKey → k ≠ sol.mkt → k ≠ pflKey → c'.accts k = c.accts k := by
  have bd : AgaveTxBounds c (op17Metas dexKey sol.mkt pflKey) [] refreshSolIx :=
    bounds_of_cdb _ _ _ cdb (by simp [op17Metas]) (by decide)
  obtain ⟨t, nM, nI, ok, disp, hnM, hnI,
      ⟨d', m', f', hd', hm', hf', od, om, ofp, sd, sm, sf, rd, rm, rh, rs, sib⟩, fr⟩ :=
    op10_refreshLeg_winddown_nonlosing_constructive c E.pid dexKey sol.mkt pflKey d sol.macct f bd nd
      hd hs.hm hf ⟨da.dOwn, hs.ma.own, da.fOwn⟩ ⟨da.dSize, hs.ma.size, da.fSize⟩
      ⟨da.dMagic, hs.ma.magic, da.fMagic⟩ ⟨hs.ma.dex, da.fDex⟩ hs.wind sol.idx hs.lt hs.first
      hs.target hs.notLosing hs.fits
  have eNm : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).mmBps) = nM :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnM ▸ nM.toNat_lt), hnM])
  have eNi : UInt64.ofNat (newMarginNat (portfolioLayout.readSlotBytes f.data sol.idx.toNat)
      (Market.readBytes sol.macct.data) (Market.readBytes sol.macct.data).imBps) = nI :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hnI ▸ nI.toNat_lt), hnI])
  refine ⟨_, d', m', f', ⟨⟨agaveStep_of_dispatch_ok bd disp (by simp), _, _, t, bd, by decide, by decide,
      disp, rfl⟩, ⟨t, bd, disp, rfl⟩⟩, cdb_update3 cdb hd hs.hm hf hd' hm' hf' sd sm sf fr, hd', hm', hf',
    ⟨od, ofp, sd.trans da.dSize, sf.trans da.fSize, rd ▸ da.dMagic, rh ▸ da.fMagic, rh ▸ da.fDex⟩,
    ⟨om, sm.trans hs.ma.size, rm ▸ hs.ma.magic, rm ▸ hs.ma.dex, rm ▸ hs.wind ▸ Or.inr rfl⟩,
    rd, rm, ?_, ⟨nM, nI, hnM, hnI, rs⟩, sib, rfl, fr⟩
  rw [rh, nextSolH, eNm, eNi]

private theorem SyncFits.congr_L {L L' : Leg} {M : Market} {H : PortfolioHeader}
    (h : L' = L) (hf : SyncFits L M H) : SyncFits L' M H := by
  subst h
  exact hf

private theorem SolOk.congr {pid dexKey : Pubkey} {c c' : Chain} {H : PortfolioHeader} {f f' : ChainAcct}
    {sol : RefreshSol} (hs : SolOk pid dexKey c H f sol) (hm : c'.accts sol.mkt = c.accts sol.mkt)
    (hsame : portfolioLayout.readSlotBytes f'.data sol.idx.toNat = portfolioLayout.readSlotBytes f.data sol.idx.toNat)
    (hact : ∀ j < 8,
        (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) :
    SolOk pid dexKey c' H f' sol := by
  have hlt := hs.lt
  refine ⟨hm.trans hs.hm, hs.ma, hs.wind, hlt, fun j hj => ?_, ?_, ?_, SyncFits.congr_L hsame hs.fits⟩
  · rcases hs.first j hj with h0 | hne
    · exact Or.inl ((hact j (by omega)).1.trans h0)
    · exact Or.inr ((hact j (by omega)).2.symm ▸ hne)
  · rw [hsame]
    exact hs.target
  · rw [hsame]
    exact hs.notLosing

private theorem SolAllFit.lt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H → ∀ s ∈ sols, s.idx.toNat < 8
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: ss, _, ⟨h0, hRest⟩, s', hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact h0.lt
    · exact SolAllFit.lt_of_mem hRest s' h'

private theorem SolAllFit.hm_mkt_of_mem {pid dexKey : Pubkey} {c : Chain} {f : ChainAcct} :
    ∀ {sols : List RefreshSol} {H : PortfolioHeader},
      SolAllFit pid dexKey c f sols H →
      ∀ s ∈ sols, c.accts s.mkt = some s.macct ∧
        (portfolioLayout.readSlotBytes f.data s.idx.toNat).market = s.mkt
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | _ :: ss, _, ⟨h0, hRest⟩, s', hm => by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact ⟨h0.hm, h0.target.2.2.1⟩
    · exact SolAllFit.hm_mkt_of_mem hRest s' h'

private theorem SolAllFit.congr {pid dexKey : Pubkey} {c c' : Chain} {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      SolAllFit pid dexKey c f sols H →
      (∀ s ∈ sols, s.idx.toNat < 8 →
        c'.accts s.mkt = c.accts s.mkt ∧
        portfolioLayout.readSlotBytes f'.data s.idx.toNat = portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      (∀ j < 8, (portfolioLayout.readSlotBytes f'.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f'.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId) →
      SolAllFit pid dexKey c' f' sols H
  | [], _, _, _, _ => trivial
  | s :: ss, H, ⟨h0, hRest⟩, hMems, hAct => by
    have hPair := hMems s (List.mem_cons_self ..) h0.lt
    refine ⟨SolOk.congr h0 hPair.1 hPair.2 hAct, ?_⟩
    rw [hPair.2]
    exact SolAllFit.congr ss _ hRest (fun s' hs' => hMems s' (List.mem_cons_of_mem _ hs')) hAct

private theorem foldSolH_congr {f f' : ChainAcct} :
    ∀ (sols : List RefreshSol) (H : PortfolioHeader),
      (∀ s ∈ sols, portfolioLayout.readSlotBytes f'.data s.idx.toNat =
        portfolioLayout.readSlotBytes f.data s.idx.toNat) →
      foldSolH f' H sols = foldSolH f H sols
  | [], _, _ => rfl
  | s :: ss, H, hSame => by
    dsimp only [foldSolH]
    rw [hSame s (List.mem_cons_self ..)]
    exact foldSolH_congr ss _ (fun s' hs' => hSame s' (List.mem_cons_of_mem _ hs'))

/-- Permissionless `sols.length`-step `RefreshLeg(optFlag = 0)` sequence refreshing all non-losing
    solvent sibling legs in distinct markets of one portfolio. -/
theorem refresh_solvent_sequence (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (sols : List RefreshSol) {c : Chain} {d f : ChainAcct},
      ChainDataBounded c → (dexKey :: pflKey :: sols.map RefreshSol.mkt).Nodup →
      c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f →
      (sols.map (·.idx.toNat)).Nodup →
      SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data) →
      ∃ c' d' f', (StepsNOp E IxOp.refreshLeg sols.length c c' ∧
        ExactTxs E (sols.map fun s => (op17Metas dexKey s.mkt pflKey, refreshSolIx)) c c') ∧ ChainDataBounded c' ∧
        c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧
        Dex.readBytes d'.data = Dex.readBytes d.data ∧
        PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
        (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
          let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
          let M0 := Market.readBytes s.macct.data
          let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
          Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
          L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
          L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
          L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
          L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
          L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
        (∀ j, j < 8 → (∀ s ∈ sols, s.idx.toNat ≠ j) →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
        c'.slot = c.slot ∧
        ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ sols.map RefreshSol.mkt → c'.accts k = c.accts k := by
  intro sols
  induction sols with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩
  | cons sol ss ih =>
    intro c d f cdb nd hf0 hf1 da hidx ⟨h0, hRest⟩
    have nd1 := List.nodup_cons.mp nd
    have nd2' := List.nodup_cons.mp nd1.2
    have nd3' := List.nodup_cons.mp nd2'.2
    have hdp : dexKey ≠ pflKey := fun e => nd1.1 (e ▸ List.mem_cons_self ..)
    have hdm : dexKey ≠ sol.mkt := fun e => nd1.1 (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self ..))
    have hpm : pflKey ≠ sol.mkt := fun e => nd2'.1 (e ▸ List.mem_cons_self ..)
    have nd3 : [dexKey, sol.mkt, pflKey].Nodup := by
      simp [hdm, hdp, hpm, Ne.symm]
    obtain ⟨c1, d1, m1, f1, st1, cdb1, hd1, hm1, hf1', da1, ma1, rdx1, rm1, rh1,
        ⟨nM, nI, hnM, hnI, rs1⟩, sib1, rslot1, fr1⟩ :=
      refresh_sol_step E sol cdb nd3 hf0 hf1 da h0
    have nd2 : (dexKey :: pflKey :: ss.map RefreshSol.mkt).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    have neMkt (s' : RefreshSol) (hs' : s' ∈ ss) : s'.mkt ≠ dexKey ∧ s'.mkt ≠ pflKey ∧ s'.mkt ≠ sol.mkt := by
      have hm := List.mem_map_of_mem (f := RefreshSol.mkt) hs'
      exact ⟨fun e => nd1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ hm))),
        fun e => nd2'.1 (List.mem_cons_of_mem _ (e ▸ hm)),
        fun e => nd3'.1 (e ▸ hm)⟩
    have hIdx1 := List.nodup_cons.mp hidx
    have neIdx (s' : RefreshSol) (hs' : s' ∈ ss) : s'.idx.toNat ≠ sol.idx.toNat :=
      fun e => hIdx1.1 (List.mem_map.mpr ⟨s', hs', e⟩)
    have hActNat (j : Nat) (hj : j < 8) :
        (portfolioLayout.readSlotBytes f1.data j).active = (portfolioLayout.readSlotBytes f.data j).active ∧
        (portfolioLayout.readSlotBytes f1.data j).marketId = (portfolioLayout.readSlotBytes f.data j).marketId := by
      by_cases e : j = sol.idx.toNat
      · subst e
        exact ⟨(congrArg Leg.active rs1).trans ((syncL_fields _ _ _ _ _ _).1.trans
            ((with_posPnl_fields _ _).1.trans (with_entryK_fields _ _).1)),
          (congrArg Leg.marketId rs1).trans ((syncL_fields _ _ _ _ _ _).2.2.trans
            ((with_posPnl_fields _ _).2.2.trans (with_entryK_fields _ _).2.2))⟩
      · rw [sib1 j hj e]
        exact ⟨rfl, rfl⟩
    have hFit1 : SolAllFit E.pid dexKey c1 f1 ss (PortfolioHeader.readBytes f1.data) := by
      rw [rh1]
      exact SolAllFit.congr ss _ hRest (fun s' hs' hlt =>
        ⟨fr1 s'.mkt (neMkt s' hs').1 (neMkt s' hs').2.2 (neMkt s' hs').2.1,
         sib1 s'.idx.toNat hlt (neIdx s' hs')⟩) hActNat
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hSols2, sib2, rslot2, fr2⟩ :=
      ih cdb1 nd2 hd1 hf1' da1 hIdx1.2 hFit1
    refine ⟨c2, d2, f2, ⟨⟨c1, st1.1, st2.1⟩, ⟨c1, st1.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx1, ?_, fun s' hs' => ?_,
      fun j hj hne => ?_, rslot2.trans rslot1, fun k h1 h2 h3 => ?_⟩
    · rw [rhd2, rh1]
      exact foldSolH_congr ss _ (fun s' hs' => sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' hs') (neIdx s' hs'))
    · rcases List.mem_cons.mp hs' with rfl | h'
      · have hfr := fr2 s'.mkt
          (fun e => nd1.1 (e.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (fun e => nd2'.1 (e.symm ▸ List.mem_cons_self ..)) nd3'.1
        refine ⟨m1, hfr.trans hm1, ma1, rm1, ?_⟩
        rw [sib2 s'.idx.toNat h0.lt (fun s'' hs'' e => hIdx1.1 (List.mem_map.mpr ⟨s'', hs'', e⟩)), rs1]
        simp [syncL, hnM]
      · have hsib := sib1 s'.idx.toNat (SolAllFit.lt_of_mem hRest s' h') (neIdx s' h')
        obtain ⟨m', hm', ma', rm', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hSols2 s' h'
        refine ⟨m', hm', ma', ?_⟩
        rw [hsib] at rm' r1 r2 r3 r4 r5 r8 r10
        rw [rslot1] at r7 r9
        exact ⟨rm', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    · exact (sib2 j hj fun s' hs' => hne s' (List.mem_cons_of_mem _ hs')).trans
        (sib1 j hj fun e => hne sol (List.mem_cons_self ..) e.symm)
    · have h3' : k ≠ sol.mkt ∧ k ∉ ss.map RefreshSol.mkt := by simpa using h3
      exact (fr2 k h1 h2 h3'.2).trans (fr1 k h1 h3'.1 h2)

/-- Combined permissionless `RefreshLeg` sequence (`bs.length + sols.length` steps of `IxOp.refreshLeg`):
    first runs `probeBankrupt` (`optFlag = 2`) on all bankrupt legs `bs`, then runs `RefreshLeg(optFlag = 0)`
    on all non-losing solvent sibling legs `sols`. Leaves every bankrupt leg marked (`bankruptMark = 1,
    lastRefreshSlot = c.slot`), every solvent leg freshly stamped (`lastRefreshSlot = c.slot,
    bankruptMark = 0, entryK = kSide, postOracle, cachedMm`), and all other slots untouched. -/
theorem refresh_and_probe_siblings_sequence (E : Pr) {dexKey pflKey : Pubkey}
    (bs : List Pb) (sols : List RefreshSol) {c : Chain} {d f : ChainAcct}
    (cdb : ChainDataBounded c)
    (nd : (dexKey :: pflKey :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (da : Acc E.pid dexKey d f)
    (hidx : (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat)).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx)
    (hsol : SolAllFit E.pid dexKey c f sols (PortfolioHeader.readBytes f.data)) :
    ∃ c' d' f', StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c' ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧ c'.accts pflKey = some f' ∧
      Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = foldSolH f (PortfolioHeader.readBytes f.data) sols ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat =
        { portfolioLayout.readSlotBytes f.data b.idx.toNat with
          bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ s ∈ sols, ∃ m', c'.accts s.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        let L0 := portfolioLayout.readSlotBytes f.data s.idx.toNat
        let M0 := Market.readBytes s.macct.data
        let L1 := portfolioLayout.readSlotBytes f'.data s.idx.toNat
        Market.readBytes m'.data = { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } ∧
        L1.active = L0.active ∧ L1.marketId = L0.marketId ∧ L1.market = L0.market ∧
        L1.side = L0.side ∧ L1.rawBasis = L0.rawBasis ∧ L1.bankruptMark = 0 ∧
        L1.lastRefreshSlot = c.slot ∧ L1.entryK = kSideOf L0 M0 ∧
        L1.postOracle = (if (M0.lastOracleSlot == c.slot) = true then 1 else 0) ∧
        L1.cachedMm.toNat = newMarginNat L0 M0 M0.mmBps) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → (∀ s ∈ sols, s.idx.toNat ≠ j) →
        portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c'.accts k = c.accts k := by
  have ndBs : (dexKey :: pflKey :: bs.map Pb.mkt).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..)))
  have ndSols : (dexKey :: pflKey :: sols.map RefreshSol.mkt).Nodup :=
    nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..)))
  have hidxBs : (bs.map (·.idx.toNat)).Nodup := hidx.sublist (List.sublist_append_left ..)
  have hidxSols : (sols.map (·.idx.toNat)).Nodup := hidx.sublist (List.sublist_append_right ..)
  obtain ⟨c1, d1, f1, st1, cdb1, hd1, hf1, da1, rdx1, rh1, hbs1, sib1, fr1⟩ :=
    probeBankrupt_sequence_marks_all_bankrupt_legs E bs cdb ndBs hd hf da hidxBs hb
  have hSolsDisj : ∀ s ∈ sols, s.idx.toNat ∉ bs.map (·.idx.toNat) := by
    intro s hs hmem
    exact (List.nodup_append.mp hidx).2.2 _ hmem _ (List.mem_map_of_mem hs) rfl
  have hMktDisj : ∀ s ∈ sols, s.mkt ≠ dexKey ∧ s.mkt ≠ pflKey ∧ s.mkt ∉ bs.map Pb.mkt := by
    intro s hs
    have hmem := List.mem_map_of_mem (f := RefreshSol.mkt) hs
    have tl := List.nodup_cons.mp (List.nodup_cons.mp nd).2
    exact ⟨fun e => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ hmem))),
      fun e => tl.1 (List.mem_append_right _ (e ▸ hmem)),
      fun e => (List.nodup_append.mp tl.2).2.2 _ e _ hmem rfl⟩
  have hAct1 : ∀ j < 8, (portfolioLayout.readSlotBytes f1.data j).active =
      (portfolioLayout.readSlotBytes f.data j).active ∧
      (portfolioLayout.readSlotBytes f1.data j).marketId =
      (portfolioLayout.readSlotBytes f.data j).marketId := by
    intro j hj
    by_cases hex : ∃ b ∈ bs, b.idx.toNat = j
    · obtain ⟨b, hbMem, rfl⟩ := hex
      have hs := hbs1 b hbMem
      exact ⟨(congrArg Leg.active hs).trans (stampL_fields _ _).1,
        (congrArg Leg.marketId hs).trans (stampL_fields _ _).2⟩
    · have hne : ∀ b ∈ bs, b.idx.toNat ≠ j := fun b hbMem e => hex ⟨b, hbMem, e⟩
      rw [sib1 j hj hne]
      exact ⟨rfl, rfl⟩
  have hFit1 : SolAllFit E.pid dexKey c1 f1 sols (PortfolioHeader.readBytes f1.data) := by
    rw [rh1]
    exact SolAllFit.congr sols _ hsol (fun s hs hlt =>
      ⟨fr1 s.mkt (hMktDisj s hs).1 (hMktDisj s hs).2.1 (hMktDisj s hs).2.2,
       sib1 s.idx.toNat hlt fun b hbMem e => hSolsDisj s hs (List.mem_map.mpr ⟨b, hbMem, e⟩)⟩) hAct1
  have hSlot1 : c1.slot = c.slot := stepsNOp_slot_eq st1
  obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rh2, hSols2, sib2, rslot2, fr2⟩ :=
    refresh_solvent_sequence E sols cdb1 ndSols hd1 hf1 da1 hidxSols hFit1
  have hFoldEq : foldSolH f1 (PortfolioHeader.readBytes f1.data) sols =
      foldSolH f (PortfolioHeader.readBytes f.data) sols := by
    rw [rh1]
    exact foldSolH_congr sols _ fun s hs =>
      sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem e =>
        hSolsDisj s hs (List.mem_map.mpr ⟨b, hbMem, e⟩)
  refine ⟨c2, d2, f2, stepsN_append E IxOp.refreshLeg bs.length sols.length c c1 c2 st1 st2.1,
    cdb2, hd2, hf2, da2, rdx2.trans rdx1, rh2.trans hFoldEq, fun b hbMem => ?_, fun s hs => ?_,
    fun j hj hnb hns => ?_, rslot2.trans hSlot1, fun k h1 h2 h3 h4 => ?_⟩
  · have hbNotSols : ∀ s ∈ sols, s.idx.toNat ≠ b.idx.toNat := fun s hs e =>
      (List.nodup_append.mp hidx).2.2 b.idx.toNat (List.mem_map.mpr ⟨b, hbMem, rfl⟩)
        s.idx.toNat (List.mem_map.mpr ⟨s, hs, rfl⟩) e.symm
    rw [sib2 b.idx.toNat (hb b hbMem).2.2.lt hbNotSols, hbs1 b hbMem]
  · have hsib := sib1 s.idx.toNat (SolAllFit.lt_of_mem hsol s hs) fun b hbMem e =>
      hSolsDisj s hs (List.mem_map.mpr ⟨b, hbMem, e⟩)
    obtain ⟨m', hm', ma', rm', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hSols2 s hs
    refine ⟨m', hm', ma', ?_⟩
    rw [hsib] at rm' r1 r2 r3 r4 r5 r8 r10
    rw [hSlot1] at r7 r9
    exact ⟨rm', r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
  · exact (sib2 j hj hns).trans (sib1 j hj hnb)
  · exact (fr2 k h1 h2 h4).trans (fr1 k h1 h2 h3)

/-! ### 6. Req 2: Constructive `ClearDeadLeg` (`Op 13`) for Losing / Bankrupt Legs (`sf > 0`, `OI > 0`) -/

/-- Transaction account metas for `ClearDeadLeg` with read-only trailing sibling market accounts. -/
def trailMetas (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) : List TxAccMeta :=
  op17Metas dexKey mktKey pflKey ++ trailing.map (fun k => ⟨k, false⟩)

@[simp] theorem trailMetas_length (dexKey mktKey pflKey : Pubkey) (trailing : List Pubkey) :
    (trailMetas dexKey mktKey pflKey trailing).length = 3 + trailing.length := by
  simp [trailMetas, op17Metas]
  omega

/-- Constructive transaction setup with trailing read-only market accounts (`trailing.length ≤ 8`). -/
theorem trailExitSetup {c : Chain} {dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct} (pid : Pubkey) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (htrLen : trailing.length ≤ 8) (keys : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (hTr : ∀ k ∈ trailing, ∃ a, c.accts k = some a ∧ a.data.size = Market.size.toNat) :
    LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid := by
  have hBound : (trailMetas dexKey mktKey pflKey trailing).length ≤ MAX_TX_ACCOUNTS :=
    Nat.le_trans (by
      simp [trailMetas_length]
      omega) (by decide : 11 ≤ MAX_TX_ACCOUNTS)
  refine LocalTxSetup.ofLookups (fun mMeta hmem a ha => ?_) hBound packet (by
    simpa [trailMetas, op17Metas, List.map_map, Function.comp_def] using keys)
  simp only [trailMetas, op17Metas, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map] at hmem
  rcases hmem with ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
  · rw [hd] at ha
    cases ha
    rw [size.1]
    decide
  · rw [hm] at ha
    cases ha
    rw [size.2.1]
    decide
  · rw [hf] at ha
    cases ha
    rw [size.2.2]
    decide
  · obtain ⟨a', ha', hsa⟩ := hTr k hk
    rw [ha'] at ha
    cases ha
    rw [hsa]
    decide

private theorem leg_in_pfl {p : Ptr} (fspan : SpanValid p portfolioLayout.totalSize) {idx : UInt64}
    (hi : idx.toNat < 8) {x : Ptr} (hx : inSpan (Core.Kernels.legPtrAt p idx) Leg.size x) :
    inSpan p portfolioLayout.totalSize x := by
  have hf := portfolioLayout.frame_of_spanValid fspan
  have hNW := hf.noWrap
  have hBH : (portfolioLayout.arrBase p).toNat = p.toNat + portfolioLayout.hdr.size.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hxA := (portfolioLayout.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (portfolioLayout.slotPtr p idx) portfolioLayout.stride x at hx
    rwa [portfolioLayout.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢
  rw [hBH, (portfolioLayout.tailFrame hf).totalBytes_toNat, portfolioLayout.totalSize_toNat] at *
  exact ⟨by omega, by omega⟩

theorem trail_wall_slots {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    (ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size)
    (ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size)
    {idx : UInt64} (idxLt : idx.toNat < 8) (fspan : SpanValid (b.dataPtr 2) portfolioLayout.totalSize)
    {x : UInt64} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  let d012 : List (Fin n) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  have hd : dirtyData b d012 x := by
    rcases hx with h | h | h | h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨0, by omega⟩) (by simp [d012]) ndD
        (Nat.le_trans ds (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨1, by omega⟩) (by simp [d012]) ndM
        (Nat.le_trans ms (Nat.le_add_right ..)) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨2, by omega⟩) (by simp [d012]) ndF
        (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) h
    · exact in_dirtyData_base (dirty := d012) (i := ⟨2, by omega⟩) (by simp [d012]) ndF
        (Nat.le_trans fs (Nat.le_add_right ..)) (leg_in_pfl fspan idxLt h)
  rcases hd with ⟨i, hi, ndI, hxI⟩
  refine ⟨i, ?_, ndI, hxI⟩
  simpa only [d012, List.map_cons, List.map_nil] using hi

/-- Trailing market metadata for `trailExitFacts`. -/
structure TrailMktInfo (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop where
  acct : ∃ a, c.accts k = some a ∧ a.owner = pid ∧ a.data.size = Market.size.toNat ∧
    (Market.readBytes a.data).magic = MAGIC_MARKET

private theorem parseNumAccounts_of_bundle {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : metas.length = n) :
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n := by
  have hP := TxBuilderAuto.parseIxOnly_ok b
  unfold LeanSVM.Input.parseIxOnly LeanSVM.Input.numAccounts at hP
  obtain ⟨r, s1, h1, h2⟩ := (bind_ok_iff ..).mp hP
  obtain ⟨hr, rfl⟩ := (rawLoadU64_ok_iff ..).mp h1
  unfold LeanSVM.Input.skipAccounts at h2
  have hR : r = UInt64.ofNat metas.length := by
    obtain ⟨_, s2, _, h3⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨_, s3, _, h4⟩ := (bind_ok_iff ..).mp h3
    obtain ⟨hp, _⟩ := (pure_ok_iff ..).mp h4
    exact (Prod.mk.inj hp).1.symm
  rw [← hr, hR, hn]

private theorem accMem_readU64_outside_dirty012 {c : Chain} {metas : List TxAccMeta} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas [] ix pid n) (hn : 3 ≤ n)
    (hmLen : metas.length = n)
    (ndD : b.nonDup ⟨0, by omega⟩ = true) (ndM : b.nonDup ⟨1, by omega⟩ = true)
    (ndF : b.nonDup ⟨2, by omega⟩ = true)
    {s : SvmState} (fr : MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2])) :
    s.readU64 ACC_MEM_LO = b.sPre.readU64 ACC_MEM_LO := by
  have hvSpan : SpanValid ACC_MEM_LO 8 := ⟨by decide, by decide⟩
  have hOut := fr.readU64_outside hvSpan (off := 0) (by decide) (fun x hx hw => by
    rcases hw with ⟨i, hi, _, hxI⟩
    have hi2 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      exact hi
    have hNdI : b.nonDup i = true := by
      rcases hi2 with h | h | h
      · exact (Fin.ext h : i = ⟨0, by omega⟩) ▸ ndD
      · exact (Fin.ext h : i = ⟨1, by omega⟩) ▸ ndM
      · exact (Fin.ext h : i = ⟨2, by omega⟩) ▸ ndF
    have hInfo := b.slot_info hNdI
    have hILt : i.val ≤ b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length, hmLen]
      omega
    have hSlotEq : (b.slotPtr i.val).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs i.val :=
      b.validInput.accPtr_toNat hILt
    have h88 : ABI.accDataOffset.toNat = 88 := by decide
    have hDa : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
      rw [TxSlotBundle.dataPtr, AccountView.dataPtr,
        u64_add_toNat_noWrap (by
          rw [h88]
          have := hInfo.2.1
          omega), h88]
    rcases hx with ⟨hxLo, hxHi⟩
    rw [u64_add_0] at hxLo hxHi
    have h8 : (8 : UInt64).toNat = 8 := by decide
    rw [h8] at hxHi
    have hxDa := hxI.1
    rw [hDa, hSlotEq] at hxDa
    omega)
  simpa only [u64_add_0] using hOut

/-- Pre-state reads, handler checks, trailing slot readbacks, and commit epilogue for `trailMetas`. -/
theorem trailExitFacts {c : Chain} {pid dexKey mktKey pflKey : Pubkey} {trailing : List Pubkey}
    {ix : ByteArray} {d m f : ChainAcct}
    (S : LocalTxSetup c (trailMetas dexKey mktKey pflKey trailing) [] ix pid)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    {idx : UInt64} (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey)
    (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k) :
    let n := (trailMetas dexKey mktKey pflKey trailing).length
    let b : TxSlotBundle c (trailMetas dexKey mktKey pflKey trailing) [] ix pid n := S.slots
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) ∧
    (∀ i : Fin n, b.nonDup i = true) ∧
    (∀ r : Fin trailing.length, b.key ⟨3 + r.val, by simp [n]⟩ = trailing[r.val]) ∧
    b.sPre.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
    (∀ (next : SolanaM Unit) t, next b.sPre = .ok () t →
      ((do AccountView.requireWritable (b.slotPtr 0)
           AccountView.requireWritable (b.slotPtr 1)
           AccountView.requireWritable (b.slotPtr 2)
           checkOwnedMagic (b.slotPtr 0) b.progIdPtr Dex.size MAGIC_DEX PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 1) b.progIdPtr Market.size MAGIC_MARKET PErr.invalidMagic
           checkOwnedMagic (b.slotPtr 2) b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic) >>= fun _ =>
        Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch >>= fun _ =>
        next) b.sPre = .ok () t) ∧
    (∀ s, MemStackOr b.sPre s (fun _ => False) →
      Ctx s s (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
        (Dex.readBytes d.data) (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)
        (portfolioLayout.readSlotBytes f.data idx.toNat) ∧
      (∀ (next : UInt64 → SolanaM Unit) t, next idx s = .ok () t →
        withExitLeg (b.slotPtr 1) (b.slotPtr 2) next s = .ok () t)) ∧
    (∀ s, MemStackOr b.sPre s (b.inDirtyDataSlots [0, 1, 2]) →
      s.readU64 ACC_MEM_LO = UInt64.ofNat n ∧
      (∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) ∧
      (∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
        Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
        readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
        s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size) ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
      readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey) ∧
    ∀ s t, MemStackOr b.sPre s (fun _ => False) →
      MemStackOr s t (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)) →
      ∀ {Q : ChainAcct → ChainAcct → ChainAcct → Prop}, (∀ d' m' f' : ChainAcct,
        Dex.readBytes d'.data = Dex.read t (b.dataPtr 0) → Market.readBytes m'.data = Market.read t (b.dataPtr 1) →
        PortfolioHeader.readBytes f'.data = PortfolioHeader.read t (b.dataPtr 2) →
        portfolioLayout.readSlotBytes f'.data idx.toNat = Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx) →
        (∀ j < 8, j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) →
        Q d' m' f') → let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧ Q d' m' f') ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro n b
  have hn3 : 3 ≤ n := by simp [n, trailMetas_length]
  have hNd : ∀ i : Fin n, b.nonDup i = true := fun i => S.nonDup i
  have hKeysTr : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by simp [n]⟩ = trailing[r.val] := by
    intro r
    have hidx : 3 + r.val < (op17Metas dexKey mktKey pflKey ++
        trailing.map (fun k => ({ key := k, isWritable := false } : TxAccMeta))).length := by
      simp [op17Metas]
      omega
    change ((op17Metas dexKey mktKey pflKey ++
      trailing.map (fun k => ({ key := k, isWritable := false } : TxAccMeta)))[3 + r.val]'hidx).key = trailing[r.val]
    rw [List.getElem_append_right (by simp [op17Metas])]
    simp [op17Metas]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hk0 : b.key i0 = dexKey := rfl
  have hk1 : b.key i1 = mktKey := rfl
  have hk2 : b.key i2 = pflKey := rfl
  have wr0 : metaIsWritable (trailMetas dexKey mktKey pflKey trailing) (b.key i0) = true :=
    S.metaWritable i0 rfl
  have wr1 : metaIsWritable (trailMetas dexKey mktKey pflKey trailing) (b.key i1) = true :=
    S.metaWritable i1 rfl
  have wr2 : metaIsWritable (trailMetas dexKey mktKey pflKey trailing) (b.key i2) = true :=
    S.metaWritable i2 rfl
  have ownD := owned_magic b (i := i0) (hNd i0) (by
    rw [hk0]
    exact hd) owner.1 size.1 (by decide) magic.1
    (err := PErr.invalidMagic)
  have ownM := owned_magic b (i := i1) (hNd i1) (by
    rw [hk1]
    exact hm) owner.2.1 size.2.1 (by decide) magic.2.1
    (err := PErr.invalidMagic)
  have ownF := owned_magic b (i := i2) (hNd i2) (by
    rw [hk2]
    exact hf) owner.2.2 size.2.2 (by decide) magic.2.2
    (err := PErr.invalidMagic)
  have ha0 : b.acct i0 = d := slot_acct b (i := i0) (by
    rw [hk0]
    exact hd)
  have ha1 : b.acct i1 = m := slot_acct b (i := i1) (by
    rw [hk1]
    exact hm)
  have ha2 : b.acct i2 = f := slot_acct b (i := i2) (by
    rw [hk2]
    exact hf)
  have facts (i : Fin n) := S.facts i i.isLt
  have ds : Dex.size.toNat ≤ (b.acct i0).data.size := ha0 ▸ Nat.le_of_eq size.1.symm
  have ms : Market.size.toNat ≤ (b.acct i1).data.size := ha1 ▸ Nat.le_of_eq size.2.1.symm
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct i2).data.size := ha2 ▸ Nat.le_of_eq size.2.2.symm
  have preD := (facts i0).readStruct (svm_codec Dex) ds
  have preM := (facts i1).readStruct (svm_codec Market) ms
  have preF := (facts i2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨(facts i0).spanValid ds, (facts i1).spanValid ms, (facts i2).spanValid fs,
      b.lift_disj_data (i := i0) (j := i1) (by simp [Fin.ext_iff, i0, i1]) (hNd i0) (hNd i1) ds ms,
      b.lift_disj_data (i := i0) (j := i2) (by simp [Fin.ext_iff, i0, i2]) (hNd i0) (hNd i2) ds fs,
      b.lift_disj_data (i := i1) (j := i2) (by simp [Fin.ext_iff, i1, i2]) (hNd i1) (hNd i2) ms fs⟩
  have hNumPre := parseNumAccounts_of_bundle b rfl
  have leg {s : SvmState} (fr : MemStackOr b.sPre s (fun _ => False)) (j : UInt64) (hj : j.toNat < 8) :
      portfolioLayout.readSlot s (b.dataPtr 2) j = portfolioLayout.readSlotBytes f.data j.toNat := by
    refine (leg_read_of_frame pf.vp hj fr).trans ?_
    rw [← ha2]
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat] using!
      S.readArray i2 legLayout portfolioLayout.elem fs (by decide) (j := j.toNat) hj
  refine ⟨pf, hNd, hKeysTr, hNumPre, ?_, ?_, ?_, fun s t fr wall Q finish => ?_⟩
  · intro next t tail
    refine bind_step (a := ()) (t := b.sPre) ?_ (bind_step (a := ()) (t := b.sPre) ?_
      (bind_step (a := ()) (t := b.sPre) ?_ tail))
    · exact bind_step (writable b (i := i0) (hNd i0) wr0)
        (bind_step (writable b (i := i1) (hNd i1) wr1)
          (bind_step (writable b (i := i2) (hNd i2) wr2)
            (bind_step ownD (bind_step ownM ownF))))
    · exact (Market.require_dex_ok_iff ..).mpr ⟨(congrArg Market.dex (by
          rw [← ha1]
          exact preM)).trans
        (linked.1.trans ((facts i0).key.trans hk0).symm), rfl⟩
    · exact (PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex (by
            rw [← ha2]
            exact preF)).trans
        (linked.2.trans ((facts i0).key.trans hk0).symm), rfl⟩
  · intro s fr
    have mkey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey := by
      have eq := fr.readPubkey_outside (facts i1).keySpan (off := 0) (by decide) (by simp)
      rw [u64_add_0] at eq
      exact eq.trans ((facts i1).key.trans hk1)
    have preD' : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes d.data := by
      rw [← ha0]
      exact preD
    have preM' : Market.read b.sPre (b.dataPtr 1) = Market.readBytes m.data := by
      rw [← ha1]
      exact preM
    have preF' : PortfolioHeader.read b.sPre (b.dataPtr 2) = PortfolioHeader.readBytes f.data := by
      rw [← ha2]
      exact preF
    have stable := Ctx.stackOnly (s0 := b.sPre)
      ⟨preD', preM', preF', leg (MemStackOr.refl _ _) idx idxLt, MemStackOr.refl _ _⟩ (pf.leg idxLt) fr
    refine ⟨⟨stable.rd, stable.rm, stable.rh, stable.rl, MemStackOr.refl _ _⟩, fun next t tail => ?_⟩
    unfold withExitLeg
    refine bind_step (fieldRun Market.marketId stable.rm) (bind_step (find_leg_from_slots idxLt (leg fr) first
      ⟨target.1, target.2.1⟩) (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr idxLt))) ?_))
    exact bind_step ((Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market stable.rl).trans (target.2.2.trans mkey.symm), rfl⟩) tail
  · intro s fr
    have hNumS := (accMem_readU64_outside_dirty012 b hn3 rfl (hNd i0) (hNd i1) (hNd i2) fr).trans hNumPre
    have hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := fun i =>
      b.hdr_unchanged_of_inDirtyDataSlots (dirty := [0, 1, 2]) fr (hNd i)
    have hD0 := serializeTx_nonDup_disj_progId c (trailMetas dexKey mktKey pflKey trailing) [] ix pid
      S.bounds (j := 0) (by omega) (b.hNonDup i0 (hNd i0))
    have hEqSlot0 : b.slotPtr 0 =
        accPtr ACC_MEM_LO (txAccSpecs c (trailMetas dexKey mktKey pflKey trailing) []) 0 := rfl
    have hEqProg : b.progIdPtr = afterAccsPtr ACC_MEM_LO (txAccSpecs c (trailMetas dexKey mktKey pflKey trailing) []) +
        8 + UInt64.ofNat ix.size := rfl
    have hProgSpan : SpanValid b.progIdPtr 32 := by
      refine ⟨?_, by
        rw [hEqProg]
        exact hD0.2⟩
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hSl0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (hNd i0)).1
      have hD0a := hD0.1
      rw [← hEqSlot0, ← hEqProg] at hD0a
      omega
    have hPidS : readPubkey s b.progIdPtr = pid := by
      have eq := fr.readPubkey_outside hProgSpan (off := 0) (by decide) (by
        rintro x hx ⟨i, _, ndI, hxI⟩
        rw [u64_add_0] at hx
        have hDi := serializeTx_nonDup_disj_progId c (trailMetas dexKey mktKey pflKey trailing) [] ix pid
          S.bounds (j := i.val) i.isLt (b.hNonDup i ndI)
        have hEqSlotI : b.slotPtr i.val =
            accPtr ACC_MEM_LO (txAccSpecs c (trailMetas dexKey mktKey pflKey trailing) []) i.val := rfl
        have hEqSzI : (b.acct i).data.size =
            (c.acctOrEmpty (trailMetas dexKey mktKey pflKey trailing)[i.val].key).data.size := rfl
        have h88 : ABI.accDataOffset.toNat = 88 := by decide
        have hDa : (b.dataPtr i.val).toNat + (b.acct i).data.size +
            ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat := by
          have hInf := b.slot_info ndI
          rw [TxSlotBundle.dataPtr, AccountView.dataPtr,
            u64_add_toNat_noWrap (by
              rw [h88]
              have := hInf.2.1
              omega), h88]
          have hDi1 := hDi.1
          rw [← hEqSlotI, ← hEqProg, ← hEqSzI] at hDi1
          omega
        rcases hx with ⟨hx0, _⟩
        rcases hxI with ⟨_, hxHi⟩
        omega)
      rw [u64_add_0] at eq
      exact eq.trans b.lift_progId
    have h1Info := b.slot_hdr_info_of_unchanged (hNd i1) (hHdr i1)
    refine ⟨hNumS, hHdr, fun r a ha => ?_, ?_, h1Info.2.2.1.trans (by
        rw [ha1, size.2.1]
        rfl),
      h1Info.1.trans hk1⟩
    · let ir : Fin n := ⟨3 + r.val, by simp [n]⟩
      have hTrInfo := hTr trailing[r.val] (List.getElem_mem r.isLt)
      obtain ⟨a', ha', haOwn, haSz, -⟩ := hTrInfo.acct
      rw [ha'] at ha
      cases ha
      have hKeyR : b.key ir = trailing[r.val] := hKeysTr r
      have hAcctR : b.acct ir = a := slot_acct b (i := ir) (by
        rw [hKeyR]
        exact ha')
      have hNotIn : ir.val ∉ [0, 1, 2] := by
        simp [ir]
        omega
      have hUnch := b.slot_unchanged_of_memStackOr (fr.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
        (hNd ir) hNotIn
      have hSlInfo := b.slot_hdr_info_of_unchanged (hNd ir) (hHdr ir)
      have hDataR : Market.read s (b.dataPtr (3 + r.val)) = Market.read b.sPre (b.dataPtr (3 + r.val)) := by
        refine Market.read_eq_of_mem_agree (facts ir |>.spanValid (by
          rw [hAcctR, haSz]
          exact Nat.le_refl _))
          fun x hx => ?_
        exact hUnch.2 x (by simpa [hAcctR, haSz] using hx)
      have hPreMkt : Market.read b.sPre (b.dataPtr (3 + r.val)) = Market.readBytes a.data := by
        have hSt := (facts ir).readStruct (svm_codec Market) (by
          rw [hAcctR, haSz]
          exact Nat.le_refl _)
        change Market.read b.sPre (b.dataPtr (3 + r.val)) = Market.readBytes (b.acct ir).data at hSt
        rwa [hAcctR] at hSt
      refine ⟨hDataR.trans hPreMkt, ?_, ?_⟩
      · exact hSlInfo.2.1.trans (by rw [hAcctR, haOwn, hPidS])
      · exact hSlInfo.2.2.1.trans (by
          rw [hAcctR, haSz]
          rfl)
    · exact h1Info.2.1.trans (by rw [ha1, owner.2.1, hPidS])
  · have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
      WireAuto.MemStackOr.stack_then fr (wall.weaken fun _ =>
        trail_wall_slots b hn3 (hNd i0) (hNd i1) (hNd i2) ds ms fs idxLt pf.vp)
    have r0 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes
      (S.writableSlot (i := i0) wr0)
    have r1 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes
      (S.writableSlot (i := i1) wr1)
    have r2 := fwd_commitTx_readback (b := b) (written := [i0, i1, i2]) writes
      (S.writableSlot (i := i2) wr2)
    let post := commitTx c (trailMetas dexKey mktKey pflKey trailing) [] t
    have fSlots (j : Nat) (hj : j < 8) : portfolioLayout.readSlotBytes (post.acctOrEmpty (b.key i2)).data j =
        Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) :=
      (TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem r2 fs
        (by decide) hj).symm
    refine ⟨⟨_, _, _, r0.lookup, r1.lookup, r2.lookup,
      r0.owner_eq.trans (by
        rw [ha0]
        exact owner.1),
      r1.owner_eq.trans (by
        rw [ha1]
        exact owner.2.1),
      r2.owner_eq.trans (by
        rw [ha2]
        exact owner.2.2),
      r0.data_size_eq.trans (by rw [ha0]),
      r1.data_size_eq.trans (by rw [ha1]),
      r2.data_size_eq.trans (by rw [ha2]),
      finish _ _ _ (r0.readStruct (svm_codec Dex) ds) (r1.readStruct (svm_codec Market) ms)
        (r2.readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)) ?_ (fun j hj hne => ?_)⟩,
      fun key h1 h2 h3 => commitTx_readOnly_eq _ _ _ _ ?_⟩
    · rw [fSlots idx.toNat idxLt, UInt64.ofNat_toNat]
    · have hjn := legLayout.ofNat_toNat_of_lt hj
      have hjne : UInt64.ofNat j ≠ idx := fun e => hne (hjn.symm.trans (congrArg UInt64.toNat e))
      rw [fSlots j hj, op17_other_leg pf idxLt (by omega) hjne wall]
      simpa only [hjn] using! leg fr (UInt64.ofNat j) (by omega)
    · simp only [trailMetas, op17Metas, metaIsWritable, List.any_append, List.any_cons, List.any_nil,
        List.any_map, Bool.or_false, Function.comp_def]
      simp [beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2), beq_false_of_ne (Ne.symm h3)]

private theorem verifyLegMktFresh_stepFrame {pflData lp freshCtx curSlot : UInt64} {s s' : SvmState}
    (h : Core.Kernels.verifyLegMktFresh pflData lp freshCtx curSlot false s = .ok () s')
    (hSp : StackRoom s 24) :
    AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  unfold Core.Kernels.verifyLegMktFresh Core.Kernels.verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [TypedTradeAndLiqSpecs.findMktInArrLoop_pure,
    TypedTradeAndLiqSpecs.findMktInTrailLoop_readback, Core.Kernels.effQtyCeil, margin_frame, ceilSat_frame]
  all_goals
    subst_vars
    first
    | exact (by svm_step_compose)
    | exact AccountFrameAuto.StepFrame.refl _ _ _

private theorem findMktInArrLoop_hit0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hMatch : readPubkey s (AccountView.keyPtr mkt) = readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok mkt s := by
  have h08 : (0 : UInt64) * 8 = 0 := rfl
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), h08]
  refine bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩) ?_
  refine bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hMatch).symm, rfl⟩) ?_
  rfl

private theorem findMktInArrLoop_miss0 {mktArr lpKey mkt : Ptr} {s : SvmState}
    (hEntry : s.readU64 mktArr = mkt)
    (hNe : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s lpKey) :
    Core.Kernels.findMktInArrLoop mktArr lpKey 0 1 s = .ok 0 s := by
  have h08 : (0 : UInt64) * 8 = 0 := rfl
  rw [Core.Kernels.findMktInArrLoop, dite_eq_left (by decide), h08]
  refine bind_step ((loadU64_ok_iff (v := mkt) ..).mpr ⟨by simp [hEntry], rfl⟩) ?_
  refine bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false hNe).symm, rfl⟩) ?_
  rw [Core.Kernels.findMktInArrLoop, dite_eq_right (by decide)]
  rfl

/-- Freshness witness for an active open sibling leg `j ≠ idx` (in a trailing market) during `ClearDeadLeg`. -/
structure SiblingFresh (c : Chain) (mktKey : Pubkey) (trailing : List Pubkey)
    (H : PortfolioHeader) (L : Leg) : Prop where
  idxTr : ∃ r : Fin trailing.length, L.market = trailing[r.val]
  neMkt : L.market ≠ mktKey
  stamped : L.lastRefreshSlot = c.slot
  kind : ∀ m', c.accts L.market = some m' →
    let M' := Market.readBytes m'.data
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf L M' ∧ (M'.lastOracleSlot ≠ c.slot ∨ L.postOracle = 1) ∧
      L.cachedMm.toNat = newMarginNat L M' M'.mmBps ∧
      (effNat L M' * M'.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M') M'.markPrice.toNat M'.mmBps.toNat +
        adlDustNat (effNat L M') (if L.side = SIDE_LONG then M'.oiLong else M'.oiShort).toNat
          (if L.side = SIDE_LONG then M'.rawBasisLong else M'.rawBasisShort).toNat < 2 ^ 64) ∨
    (L.bankruptMark ≠ 0 ∧ kSideOf L M' < L.entryK ∧
      L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < (lossOf L M').toNat)

private theorem verifyLegMktFresh_mem {p lp ctx arr : Ptr} {mktKey : Pubkey} {trailing : List Pubkey}
    {s : SvmState} {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n)
    (hLen : n = 3 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨3 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
    (hMktKey : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) = mktKey)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hTra : ∀ r : Fin trailing.length, ∀ a, c.accts trailing[r.val] = some a →
      Market.read s (b.dataPtr (3 + r.val)) = Market.readBytes a.data ∧
      readPubkey s (AccountView.ownerPtr (b.slotPtr (3 + r.val))) = readPubkey s b.progIdPtr ∧
      s.readU64 (b.slotPtr (3 + r.val) + ABI.accDataLenOffset) = Market.size)
    (hCtx : s.readU64 ctx = b.progIdPtr ∧ s.readU64 (ctx + 8) = arr ∧
      s.readU64 (ctx + 16) = 1 ∧
      s.readU64 (ctx + 24) = (if 0 < trailing.length then b.slotPtr 3 else 0) ∧
      s.readU64 (ctx + 32) = UInt64.ofNat trailing.length ∧
      s.readU64 arr = b.slotPtr 1)
    {L : Leg} {H : PortfolioHeader}
    (hvL : SpanValid lp Leg.size) (hvH : SpanValid p PortfolioHeader.size)
    (hL : Leg.read s lp = L) (hH : PortfolioHeader.read s p = H)
    (hSib : SiblingFresh c mktKey trailing H L) (hNeM : L.market ≠ mktKey)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hSp : StackRoom s 24) :
    ∃ s', Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' ∧
      AccountFrameAuto.StepFrame (fun _ => False) 24 s s' := by
  obtain ⟨r, hrEq⟩ := hSib.idxTr
  obtain ⟨a, ha, -, -, haMag⟩ := (hTr trailing[r.val] (List.getElem_mem r.isLt)).acct
  obtain ⟨hMr, hOwnR, hLenR⟩ := hTra r a ha
  have hLpKey : readPubkey s (lp + Leg.marketOff) = trailing[r.val] := by
    have := congrArg Leg.market hL
    rw [← this] at hrEq
    exact hrEq
  have hNeArr : readPubkey s (AccountView.keyPtr (b.slotPtr 1)) ≠ readPubkey s (lp + Leg.marketOff) := by
    rw [hMktKey, hLpKey, ← hrEq]
    exact Ne.symm hNeM
  have hArr : Core.Kernels.findMktInArrLoop arr (lp + Leg.marketOff) 0 1 s = .ok 0 s :=
    findMktInArrLoop_miss0 hCtx.2.2.2.2.2 hNeArr
  have hLen64 := b.validInput.lenLt64
  rw [TxSlotBundle.specs, txAccSpecs_length, hmLen, hLen] at hLen64
  have hTr64 : trailing.length < 2 ^ 64 := by omega
  have hrPos : (0 : UInt64) < UInt64.ofNat trailing.length := UInt64.lt_iff_toNat_lt.mpr (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hTr64, UInt64.toNat_zero]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  have hTrPos : 0 < trailing.length := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hTsEq : (if 0 < trailing.length then b.slotPtr 3 else 0) = b.slotPtr 3 := by simp [hTrPos]
  have hTrLoop : Core.Kernels.findMktInTrailLoop (b.slotPtr 3) (lp + Leg.marketOff)
      (UInt64.ofNat trailing.length) s = .ok (b.slotPtr (3 + r.val)) s :=
    findMktInTrailLoop_mem trailing hLen hmLen hNd hHdr hKeys hTrailNd (lp + Leg.marketOff) r hLpKey
  have hSlNe0 : b.slotPtr (3 + r.val) ≠ 0 := by
    intro h0
    have hSt : ACC_MEM_LO.toNat ≤ (b.slotPtr (3 + r.val)).toNat :=
      (b.slot_info (hNd ⟨3 + r.val, by omega⟩)).1
    have hPos := congrArg UInt64.toNat h0
    change (b.slotPtr (3 + r.val)).toNat = 0 at hPos
    have : 0 < ACC_MEM_LO.toNat := by decide
    omega
  have hKind := hSib.kind a (hrEq ▸ ha)
  obtain ⟨s', hVf, hFr⟩ : ∃ s',
      Core.Kernels.verifyLegFreshAgainstMkt p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot false s = .ok () s' ∧
      StackStep s s' 24 := by
    rcases hKind with ⟨hbk, hK, hOrac, hCm, hE1, hDm⟩ | ⟨hbk, hLt, hAv⟩
    · obtain ⟨s', run, st, _⟩ := verifyLegFreshAgainstMkt_solvent_exists p lp (b.slotPtr (3 + r.val)) b.progIdPtr c.slot
        hvL hL hMr hOwnR hLenR haMag hs hr hbk hK (by
          rcases hOrac with h | h
          · exact Or.inl h
          · exact Or.inr h) hCm
        hSp hE1 hDm
      exact ⟨s', run, st⟩
    · have hAv0 : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat <
          (lossOf L (Market.readBytes a.data)).toNat := hAv
      obtain ⟨s', run, st, _⟩ := verifyLegFreshAgainstMkt_bankrupt_exists p lp
        (b.slotPtr (3 + r.val)) b.progIdPtr c.slot
        hvL hvH hL hMr hH hOwnR hLenR haMag hbk hLt hAv0 hSp
      exact ⟨s', run, st⟩
  have hRun : Core.Kernels.verifyLegMktFresh p lp ctx c.slot false s = .ok () s' := by
    unfold Core.Kernels.verifyLegMktFresh
    refine bind_step ((loadU64_ok_iff (v := b.progIdPtr) ..).mpr
      ⟨by simp [Core.Kernels.FreshCtx.progIdOff, hCtx.1], rfl⟩) ?_
    refine bind_step ((loadU64_ok_iff (v := arr) ..).mpr
      ⟨by simp [Core.Kernels.FreshCtx.mktArrOff, hCtx.2.1], rfl⟩) ?_
    refine bind_step ((loadU64_ok_iff (v := 1) ..).mpr
      ⟨by simp [Core.Kernels.FreshCtx.nArrOff, hCtx.2.2.1], rfl⟩) ?_
    refine bind_step ((loadU64_ok_iff (v := b.slotPtr 3) ..).mpr
      ⟨by simp [Core.Kernels.FreshCtx.trailStartOff, hCtx.2.2.2.1, hTsEq], rfl⟩) ?_
    refine bind_step ((loadU64_ok_iff (v := UInt64.ofNat trailing.length) ..).mpr
      ⟨by simp [Core.Kernels.FreshCtx.trailCntOff, hCtx.2.2.2.2.1], rfl⟩) ?_
    rw [ite_eq_left (by decide)]
    refine bind_step hArr ?_
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left hrPos]
    exact bind_step hTrLoop (bind_step (guard (bne_iff_ne.mpr hSlNe0)) hVf)
  exact ⟨s', hRun, verifyLegMktFresh_stepFrame hRun hSp⟩

private theorem sync_flat_zero_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (_hSp : StackRoom s 40)
    (hFlat : L.side = SIDE_FLAT) (_hRaw : L.rawBasis = 0)
    (hLock : L.lockedMm = 0) (_hCap : H.capital = 0) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 }
        { L with cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 } := by
  have f := pf.leg hi
  have hBneFlat : (L.side != SIDE_FLAT) = false := by
    rw [hFlat]
    decide
  have hMm0 : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero, Nat.add_zero]
    exact UInt64.toNat_lt _
  have hIm0 : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_zero, Nat.add_zero]
    exact UInt64.toNat_lt _
  have hCm0 : Core.Kernels.computeMarginWithAdlFloor 0
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm s = .ok 0 s := by
    simp [Core.Kernels.computeMarginWithAdlFloor]
  have hCi0 : Core.Kernels.computeMarginWithAdlFloor 0
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm s = .ok 0 s := by
    simp [Core.Kernels.computeMarginWithAdlFloor]
  obtain ⟨_, hM1, sp1, c1⟩ := ctx_set_PortfolioHeader_totalMm f c
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0)
  obtain ⟨_, hI1, sp2, c2⟩ := ctx_set_PortfolioHeader_totalIm f c1
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0)
  obtain ⟨sCM, hCM, sp3, c3⟩ := ctx_set_Leg_cachedMm f c2 0
  obtain ⟨sCI, hCI, sp4, c4⟩ := ctx_set_Leg_cachedIm f c3 0
  obtain ⟨sLR, hLR, sp5, c5⟩ := ctx_set_Leg_lastRefreshSlot f c4 curSlot
  obtain ⟨sBM, hBM, sp6, c6⟩ := ctx_set_Leg_bankruptMark f c5 0
  obtain ⟨sPO, hPO, sp7, c7⟩ := ctx_set_Leg_postOracle f c6
    (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  refine ⟨sPO, ?_, sp7.trans (sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))), c7⟩
  unfold Core.Kernels.syncLegMargins
  refine bind_step ((Leg.get_cachedMm_ok_iff ..).mpr ⟨congrArg Leg.cachedMm c.rl.symm, rfl⟩) ?_
  refine bind_step ((Leg.get_cachedIm_ok_iff ..).mpr ⟨congrArg Leg.cachedIm c.rl.symm, rfl⟩) ?_
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨congrArg Leg.side c.rl.symm, rfl⟩) ?_
  refine bind_step ((Leg.get_rawBasis_ok_iff ..).mpr ⟨congrArg Leg.rawBasis c.rl.symm, rfl⟩) ?_
  refine bind_step (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
  refine bind_step (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  simp only [hBneFlat, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine bind_step rfl ?_
  refine bind_step ((Market.get_markPrice_ok_iff ..).mpr ⟨congrArg Market.markPrice c.rm.symm, rfl⟩) ?_
  refine bind_step ((Market.get_minMm_ok_iff ..).mpr ⟨congrArg Market.minMm c.rm.symm, rfl⟩) ?_
  refine bind_step ((Market.get_mmBps_ok_iff ..).mpr ⟨congrArg Market.mmBps c.rm.symm, rfl⟩) ?_
  refine bind_step hCm0 ?_
  refine bind_step ((Market.get_imBps_ok_iff ..).mpr ⟨congrArg Market.imBps c.rm.symm, rfl⟩) ?_
  refine bind_step hCi0 ?_
  refine bind_step ((PortfolioHeader.get_totalMm_ok_iff ..).mpr
    ⟨congrArg PortfolioHeader.totalMm c.rh.symm, rfl⟩) ?_
  refine bind_step ((PortfolioHeader.get_totalIm_ok_iff ..).mpr
    ⟨congrArg PortfolioHeader.totalIm c.rh.symm, rfl⟩) ?_
  refine bind_step (checkedAdd64_succeeds _ 0 s hMm0) ?_
  refine bind_step (checkedAdd64_succeeds _ 0 s hIm0) ?_
  have hMmAdd : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + 0 =
      if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0 := UInt64.add_zero _
  have hImAdd : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + 0 =
      if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 := UInt64.add_zero _
  rw [hMmAdd, hImAdd]
  refine bind_step hM1 (bind_step hI1 (bind_step hCM (bind_step hCI (bind_step hLR (bind_step hBM ?_)))))
  refine bind_step ((Market.get_lastOracleSlot_ok_iff ..).mpr ⟨congrArg Market.lastOracleSlot c6.rm.symm, rfl⟩) ?_
  refine bind_step hPO ?_
  refine bind_step ((Leg.get_lockedMm_ok_iff ..).mpr ⟨congrArg Leg.lockedMm c7.rl.symm, rfl⟩) ?_
  have hLk7 : ({ L with
      cachedMm := 0
      cachedIm := 0
      lastRefreshSlot := curSlot
      bankruptMark := 0
      postOracle := if (M.lastOracleSlot == curSlot) = true then 1 else 0 }).lockedMm = 0 := hLock
  rw [hLk7, ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

private theorem u64_not_lt_zero (x : UInt64) : ¬ (x < 0) := by
  intro h
  have h0 := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_zero] at h0
  exact Nat.not_lt_zero _ h0

private theorem lockRebal_zero_cap (nM tl : UInt64) : lockRebal 0 nM 0 tl = (0, 0, tl) := by
  unfold lockRebal
  rw [ite_eq_right (u64_not_lt_zero nM)]
  by_cases h : nM > 0
  · rw [ite_eq_left h]
    have h0 : minU (nM - 0) 0 = 0 := by
      dsimp only [minU]
      exact ite_eq_right (u64_not_lt_zero _)
    simp only [h0]
    exact ite_eq_right (by decide)
  · rw [ite_eq_right h]

private theorem freshSetup_fields (p1 p2 ts tc arr ctx : UInt64) (sA : SvmState)
    (hArr : arr = sA.stackSp - 8) (hCtx : ctx = arr - 40)
    (hSpLo : 56 ≤ sA.stackSp.toNat) (hSpHi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hArrToNat : arr.toNat = sA.stackSp.toNat - 8) (hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48) :
    let sCtx := freshSetupState p1 p2 ts tc sA
    sCtx.readU64 ctx = p2 ∧ sCtx.readU64 (ctx + 8) = arr ∧ sCtx.readU64 (ctx + 16) = 1 ∧
      sCtx.readU64 (ctx + 24) = ts ∧ sCtx.readU64 (ctx + 32) = tc ∧
      sCtx.readU64 arr = p1 := by
  intro sCtx
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have hCtxNW : ∀ off : UInt64, off.toNat + 8 ≤ 48 → (ctx + off).toNat = ctx.toNat + off.toNat := by
    intro off hoff
    exact u64_add_toNat_noWrap (by
      rw [hCtxToNat]
      omega)
  have haOff : ∀ off : UInt64, off.toNat + 8 ≤ 48 → (ctx + off).toNat + 8 ≤ 2 ^ 64 := by
    intro off hoff
    rw [hCtxNW off hoff, hCtxToNat]
    omega
  have ha0 : ctx.toNat + 8 ≤ 2 ^ 64 := by
    rw [hCtxToNat]
    omega
  have ha8 : (ctx + 8).toNat + 8 ≤ 2 ^ 64 := haOff 8 (by decide)
  have ha16 : (ctx + 16).toNat + 8 ≤ 2 ^ 64 := haOff 16 (by decide)
  have ha24 : (ctx + 24).toNat + 8 ≤ 2 ^ 64 := haOff 24 (by decide)
  have ha32 : (ctx + 32).toNat + 8 ≤ 2 ^ 64 := haOff 32 (by decide)
  have haArr : arr.toNat + 8 ≤ 2 ^ 64 := by
    rw [hArrToNat]
    omega
  have hDisjOff (a b : UInt64) (ha : a.toNat + 8 ≤ 48) (hb : b.toNat + 8 ≤ 48)
      (hne : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      (ctx + a).toNat + 8 ≤ (ctx + b).toNat ∨ (ctx + b).toNat + 8 ≤ (ctx + a).toNat := by
    rw [hCtxNW a ha, hCtxNW b hb]
    omega
  have d08 := hDisjOff 0 8 (by decide) (by decide) (by decide)
  have d016 := hDisjOff 0 16 (by decide) (by decide) (by decide)
  have d024 := hDisjOff 0 24 (by decide) (by decide) (by decide)
  have d032 := hDisjOff 0 32 (by decide) (by decide) (by decide)
  have d816 := hDisjOff 8 16 (by decide) (by decide) (by decide)
  have d824 := hDisjOff 8 24 (by decide) (by decide) (by decide)
  have d832 := hDisjOff 8 32 (by decide) (by decide) (by decide)
  have d1624 := hDisjOff 16 24 (by decide) (by decide) (by decide)
  have d1632 := hDisjOff 16 32 (by decide) (by decide) (by decide)
  have d2432 := hDisjOff 24 32 (by decide) (by decide) (by decide)
  rw [u64_add_0] at d08 d016 d024 d032
  have dArr (a : UInt64) (ha : a.toNat + 8 ≤ 40) :
      (ctx + a).toNat + 8 ≤ arr.toNat ∨ arr.toNat + 8 ≤ (ctx + a).toNat := by
    rw [hCtxNW a (by omega), hArrToNat, hCtxToNat]
    exact Or.inl (by omega)
  have d0arr := dArr 0 (by decide)
  rw [u64_add_0] at d0arr
  have d8arr := dArr 8 (by decide)
  have d16arr := dArr 16 (by decide)
  have d24arr := dArr 24 (by decide)
  have d32arr := dArr 32 (by decide)
  have rEq {p v : UInt64} {st : SvmState} : (st.writeU64 p v).readU64 p = v :=
    SvmState.readU64_writeU64_same st p v
  have rDisj {p q v : UInt64} {st : SvmState} (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
      (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
      (st.writeU64 p v).readU64 q = st.readU64 q :=
    readU64_writeU64_disjoint_span st p q v hp hq hd
  have eForm : sCtx =
      (((((({ ({ sA with stackSp := arr }).writeU64 arr p1 with stackSp := ctx }).writeU64 ctx p2).writeU64
        (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) ts).writeU64 (ctx + 32) tc) := by
    dsimp only [sCtx, freshSetupState]
    rw [← hArr, ← hCtx]
  rw [eForm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rDisj ha32 ha0 d032.symm, rDisj ha24 ha0 d024.symm, rDisj ha16 ha0 d016.symm,
      rDisj ha8 ha0 d08.symm]
    exact rEq
  · rw [rDisj ha32 ha8 d832.symm, rDisj ha24 ha8 d824.symm, rDisj ha16 ha8 d816.symm]
    exact rEq
  · rw [rDisj ha32 ha16 d1632.symm, rDisj ha24 ha16 d1624.symm]
    exact rEq
  · rw [rDisj ha32 ha24 d2432.symm]
    exact rEq
  · exact rEq
  · rw [rDisj ha32 haArr d32arr, rDisj ha24 haArr d24arr, rDisj ha16 haArr d16arr,
      rDisj ha8 haArr d8arr, rDisj ha0 haArr d0arr]
    exact rEq

private theorem freshSetup_stores_bind (mkt pid trail count arr ctx : UInt64) (s sEnd : SvmState)
    (k : SolanaM Unit) (hArr : arr = s.stackSp - 8) (hCtx : ctx = arr - 40)
    (hk : k (freshSetupState mkt pid trail count s) = .ok () sEnd) :
    (do storeU64 ctx 0 pid
        storeU64 ctx 8 arr
        storeU64 ctx 16 1
        storeU64 ctx 24 trail
        storeU64 ctx 32 count
        k) { ({ s with stackSp := arr }.writeU64 arr mkt) with stackSp := ctx } = .ok () sEnd := by
  refine bind_step ((storeU64_ok_iff ctx 0 pid () _ _).mpr rfl) ?_
  refine bind_step ((storeU64_ok_iff ctx 8 arr () _ _).mpr rfl) ?_
  refine bind_step ((storeU64_ok_iff ctx 16 1 () _ _).mpr rfl) ?_
  refine bind_step ((storeU64_ok_iff ctx 24 trail () _ _).mpr rfl) ?_
  refine bind_step ((storeU64_ok_iff ctx 32 count () _ _).mpr rfl) ?_
  have hEq : (((((({ ({ s with stackSp := arr }.writeU64 arr mkt) with stackSp := ctx }).writeU64
      (ctx + 0) pid).writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64
      (ctx + 24) trail).writeU64 (ctx + 32) count) = freshSetupState mkt pid trail count s := by
    dsimp only [freshSetupState]
    rw [u64_add_0, ← hArr, ← hCtx]
  rw [hEq]
  exact hk

private theorem legWrites_wall {d m p lp : Ptr} {s t : SvmState}
    (writes : StructMemWrites lp [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (Op17Wall d m p lp) := MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
  cases List.mem_singleton.mp hg
  exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes

private theorem freshSetup_bind_run (accLo p0 p1 p2 pid ts tc n curSlot : UInt64)
    (sA sEnd sFin : SvmState) (k : SolanaM Unit)
    (hNum : LeanSVM.Input.numAccounts accLo sA = .ok n sA)
    (hTc : (if n > 3 then n - 3 else 0) = tc)
    (hNextPos : tc > 0 → AccountView.nextCursor p2
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1) =
      .ok ts (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) p1))
    (hNextNeg : ¬ (tc > 0) → ts = 0)
    (hLoop : Core.Kernels.checkAllLegsFreshLoop p0 (freshSetupState p1 pid ts tc sA).stackSp curSlot 0 false
        (freshSetupState p1 pid ts tc sA) = .ok () sEnd)
    (hk : k sEnd = .ok () sFin) :
    (do let n ← LeanSVM.Input.numAccounts accLo
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 p1
        let tc := if n > 3 then n - 3 else 0
        let ts ← if tc > 0 then AccountView.nextCursor p2 else pure 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        Core.Kernels.checkAllLegsFreshLoop p0 freshCtx curSlot 0 false
        k) sA = .ok () sFin := by
  have hCtxSp : (freshSetupState p1 pid ts tc sA).stackSp = sA.stackSp - 8 - 40 := by
    simp only [freshSetupState, writeU64_stackSp]
  refine bind_step hNum ?_
  dsimp only
  rw [hTc]
  have hAlloc1 : stackAlloc 8 sA = .ok (sA.stackSp - 8) { sA with stackSp := sA.stackSp - 8 } :=
    (stackAlloc_ok_iff 8 (sA.stackSp - 8) sA _).mpr ⟨rfl, rfl⟩
  refine bind_step hAlloc1 ?_
  refine bind_step ((storeU64_ok_iff (sA.stackSp - 8) 0 p1 () _ _).mpr (by rw [u64_add_0])) ?_
  have hAlloc2 : stackAlloc 40 ({ sA with stackSp := sA.stackSp - 8 }.writeU64 (sA.stackSp - 8) p1) =
      .ok (sA.stackSp - 8 - 40)
        { ({ sA with stackSp := sA.stackSp - 8 }.writeU64 (sA.stackSp - 8) p1) with
          stackSp := sA.stackSp - 8 - 40 } :=
    (stackAlloc_ok_iff 40 (sA.stackSp - 8 - 40) _ _).mpr ⟨rfl, rfl⟩
  have hTail : (do
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 pid
      storeU64 freshCtx 8 (sA.stackSp - 8)
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      Core.Kernels.checkAllLegsFreshLoop p0 freshCtx curSlot 0 false
      k) ({ sA with stackSp := sA.stackSp - 8 }.writeU64 (sA.stackSp - 8) p1) = .ok () sFin := by
    refine bind_step hAlloc2 ?_
    dsimp only
    exact freshSetup_stores_bind p1 pid ts tc (sA.stackSp - 8) (sA.stackSp - 8 - 40) sA sFin
      (Core.Kernels.checkAllLegsFreshLoop p0 (sA.stackSp - 8 - 40) curSlot 0 false >>= fun () => k)
      rfl rfl (by
        rw [← hCtxSp]
        exact bind_step hLoop hk)
  by_cases htcPos : tc > 0
  · rw [ite_eq_left htcPos]
    exact bind_step (hNextPos htcPos) hTail
  · rw [ite_eq_right htcPos]
    have hTs0 : (pure 0 : SolanaM UInt64)
        ({ sA with stackSp := sA.stackSp - 8 }.writeU64 (sA.stackSp - 8) p1) =
        .ok ts ({ sA with stackSp := sA.stackSp - 8 }.writeU64 (sA.stackSp - 8) p1) := by
      rw [hNextNeg htcPos]
      rfl
    exact bind_step hTs0 hTail

/-- **Constructive `ClearDeadLeg` (`Op 13`) on a losing or bankrupt-marked leg (`sf > 0`, `OI > 0`)**:
    executes compiled `Core.TradeAndLiqOps.handleClearDeadLeg` and `Core.dispatch` cleanly,
    runs the exact `settleFirewallLoss` waterfall, runs `checkAllLegsFreshLoop` across mixed
    solvent + bankrupt-probed siblings via trailing markets, reduces the leg's side (`closeWdM`),
    zeroes the slot to `zeroLeg`, and preserves all untargeted accounts. -/
theorem op13_clearDeadLeg_losing_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (trailing : List Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (trailMetas dexKey mktKey pflKey trailing) [] clearDeadIx)
    (distinct : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
    (htrLen : trailing.length ≤ 8)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
    (hSib : ∀ j : Nat, j < 8 → j ≠ idx.toNat →
      let lj := portfolioLayout.readSlotBytes f.data j
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      0 < lj.rawBasis.toNat ∧ SiblingFresh c mktKey trailing (PortfolioHeader.readBytes f.data) lj)
    (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
    (hSf : 0 < (shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat)
    (rawFits : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤
      (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort).toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (hPbLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLock : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hCap : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (hCapDebLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
        (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)).toNat ∧
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
        (Dex.readBytes d.data).totalCapital.toNat)
    (hTBuf : (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat ≤
      (Dex.readBytes d.data).totalBuffer.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hTIns : (Dex.readBytes d.data).totalInsurance.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hPool : (Market.readBytes m.data).realizedPool.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hRes : (Dex.readBytes d.data).totalResidual.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (marginFits : let L := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let H := PortfolioHeader.readBytes f.data
      (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
        adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
        adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
        newMarginNat L M M.mmBps < 2 ^ 64 ∧
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
        newMarginNat L M M.imBps < 2 ^ 64) :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧
        Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  intro metas
  let n := metas.length
  let S : LocalTxSetup c metas [] clearDeadIx pid :=
    trailExitSetup pid (by decide) htrLen distinct hd hm hf size (fun k hk => by
      obtain ⟨a, ha, _, hsz, _⟩ := (hTr k hk).acct
      exact ⟨a, ha, hsz⟩)
  let b : TxSlotBundle c metas [] clearDeadIx pid n := S.slots
  have hn3 : 3 ≤ n := by simp [n, metas, trailMetas_length]
  obtain ⟨active, marketId, marketKey, openSide, positive⟩ := target
  obtain ⟨pf, hNd, hKeysTr, hNumPre, checks, rd, trRd, epi⟩ :=
    trailExitFacts S hd hm hf owner size magic linked idxLt first ⟨active, marketId, marketKey⟩ hTr
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample b
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : StackRoom clk 344 := by
    rw [MathSpecs.StackRoom, hspv]
    decide
  let D0 := Dex.readBytes d.data
  let M0 := Market.readBytes m.data
  let H0 := PortfolioHeader.readBytes f.data
  let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
  have hAvail : L0.posPnl.toNat + H0.capital.toNat + L0.lockedMm.toNat < (lossOf L0 M0).toNat := by
    by_cases h1 : lossOf L0 M0 < L0.posPnl
    · have hsf0 : shortfallOf L0 M0 H0 = 0 := by
        dsimp only [shortfallOf]
        rw [show minU (lossOf L0 M0) L0.posPnl = lossOf L0 M0 from ite_eq_left h1, UInt64.sub_self,
          minU_zero_left, UInt64.sub_self, minU_zero_left, UInt64.sub_self]
      rw [hsf0] at hSf
      exact absurd hSf (by decide)
    · by_cases h2 : lossOf L0 M0 - L0.posPnl < H0.capital
      · have hsf0 : shortfallOf L0 M0 H0 = 0 := by
          dsimp only [shortfallOf]
          rw [show minU (lossOf L0 M0) L0.posPnl = L0.posPnl from ite_eq_right h1,
            show minU (lossOf L0 M0 - L0.posPnl) H0.capital = lossOf L0 M0 - L0.posPnl from ite_eq_left h2,
            UInt64.sub_self, minU_zero_left, UInt64.sub_self]
        rw [hsf0] at hSf
        exact absurd hSf (by decide)
      · by_cases h3 : (lossOf L0 M0 - L0.posPnl) - H0.capital < L0.lockedMm
        · have hsf0 : shortfallOf L0 M0 H0 = 0 := by
            dsimp only [shortfallOf]
            rw [show minU (lossOf L0 M0) L0.posPnl = L0.posPnl from ite_eq_right h1,
              show minU (lossOf L0 M0 - L0.posPnl) H0.capital = H0.capital from ite_eq_right h2,
              show minU ((lossOf L0 M0 - L0.posPnl) - H0.capital) L0.lockedMm =
                (lossOf L0 M0 - L0.posPnl) - H0.capital from ite_eq_left h3,
              UInt64.sub_self]
          rw [hsf0] at hSf
          exact absurd hSf (by decide)
        · have h1n := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1)
          have h2n := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h2)
          have h3n := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h3)
          have hsub1 : (lossOf L0 M0 - L0.posPnl).toNat = (lossOf L0 M0).toNat - L0.posPnl.toNat :=
            u64_sub_toNat h1n
          have hsub2 : ((lossOf L0 M0 - L0.posPnl) - H0.capital).toNat =
              (lossOf L0 M0).toNat - L0.posPnl.toNat - H0.capital.toNat := by
            rw [u64_sub_toNat h2n, hsub1]
          have hsub3 : (((lossOf L0 M0 - L0.posPnl) - H0.capital) - L0.lockedMm).toNat =
              (lossOf L0 M0).toNat - L0.posPnl.toNat - H0.capital.toNat - L0.lockedMm.toNat := by
            rw [u64_sub_toNat h3n, hsub2]
          have hSfEq : (shortfallOf L0 M0 H0).toNat =
              (lossOf L0 M0).toNat - L0.posPnl.toNat - H0.capital.toNat - L0.lockedMm.toNat := by
            dsimp only [shortfallOf, minU]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
            exact hsub3
          rw [hSfEq] at hSf
          omega
  obtain ⟨-, ePb, eFd, eLd, eCapDeb, eSfNat⟩ := shortfall_pos_of_lt hAvail
  have hPbLe' : (minU (lossOf L0 M0) L0.posPnl).toNat ≤ M0.totalPosPnl.toNat := by
    rw [ePb]
    exact hPbLe
  have hLdLe' : (minU ((lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) -
      minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital) L0.lockedMm).toNat ≤ H0.totalLockedMm.toNat := by
    rw [ePb, eFd, eLd]
    exact hLock
  have hCapDebLe' : (capDebOf L0 M0 H0).toNat ≤ D0.totalCapital.toNat := by
    rw [eCapDeb]
    exact hCapDebLe.2
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMm, hIm⟩ := marginFits
  obtain ⟨sA, nM, nI, hSettle, hnM, hnI, cA, stA, -⟩ := settle_losing_win_run pf idxLt c.slot true c0
    (room.mono (by omega)) winddown openSide positive hLt (fun _ => rfl) hPbLe' hLdLe' hCapDebLe' hTBuf
    (eCapDeb ▸ hIns) (eCapDeb ▸ hTIns) (eCapDeb ▸ hPool) (eCapDeb ▸ hRes)
    hE1 hQm hDm hQi hDi hMm hIm hLock hCap
  have hL1Zero : L0.posPnl - minU (lossOf L0 M0) L0.posPnl = 0 := by
    rw [ePb, UInt64.sub_self]
  have hH1Cap0 : H0.capital - minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital = 0 := by
    rw [ePb, eFd, UInt64.sub_self]
  have hL1Lk0 : L0.lockedMm - minU ((lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) -
      minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital) L0.lockedMm = 0 := by
    rw [ePb, eFd, eLd, UInt64.sub_self]
  have hSyncHCap0 : (syncH { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
      { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 } nM nI).capital = 0 := by
    unfold syncH
    dsimp only
    exact congrArg (fun p => p.2.1) (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  have hSyncLLk0 : (syncL { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 }
      M0.lastOracleSlot { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
      c.slot nM nI).lockedMm = 0 := by
    unfold syncL
    dsimp only
    exact congrArg Prod.fst (lockRebal_zero_cap nM (H0.totalLockedMm - L0.lockedMm))
  let D1 := losingClearedD D0 M0 L0 H0
  let Mwf := waterfallM M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  let H1 := syncH { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
      { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 } nM nI
  let L1 := syncL { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 }
      M0.lastOracleSlot { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm }
      c.slot nM nI
  have hH0' : ({ H0 with
      capital := H0.capital - minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital
      totalLockedMm := H0.totalLockedMm - minU ((lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) -
        minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital) L0.lockedMm } : PortfolioHeader) =
      { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm } := by
    rw [hH1Cap0, ePb, eFd, eLd]
  have hL0' : ({ { { L0 with entryK := kSideOf L0 M0 } with posPnl := L0.posPnl - minU (lossOf L0 M0) L0.posPnl } with
      lockedMm := L0.lockedMm - minU ((lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) -
        minU (lossOf L0 M0 - minU (lossOf L0 M0) L0.posPnl) H0.capital) L0.lockedMm } : Leg) =
      { { { L0 with entryK := kSideOf L0 M0 } with posPnl := 0 } with lockedMm := 0 } := by
    rw [hL1Zero, hL1Lk0]
  have cA1 : Ctx clk sA (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
      D1 Mwf H1 L1 :=
    cA.cc rfl rfl
      (Eq.trans (congrArg (fun a => syncH a _ nM nI) hH0')
        (congrArg (fun b => syncH _ b nM nI) hL0'))
      (Eq.trans (congrArg (fun b => syncL b M0.lastOracleSlot _ c.slot nM nI) hL0')
        (congrArg (fun a => syncL _ M0.lastOracleSlot a c.slot nM nI) hH0'))
  have hSpA : StackRoom sA 296 := StackStep.room_after (need := 296) (k := 48) room stA
  have hSpLoA := hSpA.1
  have hSpHiA := hSpA.2
  change 296 ≤ sA.stackSp.toNat at hSpLoA
  change sA.stackSp.toNat ≤ STACK_MEM_HI.toNat at hSpHiA
  have hStkHiCap : STACK_MEM_HI.toNat + 8 ≤ 2 ^ 64 := by decide
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have h32n : (32 : UInt64).toNat = 32 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have hlt0 : 0 < n := by
    simp only [n, metas, trailMetas_length]
    omega
  have hlt1 : 1 < n := by
    simp only [n, metas, trailMetas_length]
    omega
  have hlt2 : 2 < n := by
    simp only [n, metas, trailMetas_length]
    omega
  have ha0 : b.acct ⟨0, hlt0⟩ = d :=
    slot_acct b (i := ⟨0, hlt0⟩) (show c.accts (b.key ⟨0, hlt0⟩) = some d from hd)
  have ha1 : b.acct ⟨1, hlt1⟩ = m :=
    slot_acct b (i := ⟨1, hlt1⟩) (show c.accts (b.key ⟨1, hlt1⟩) = some m from hm)
  have ha2 : b.acct ⟨2, hlt2⟩ = f :=
    slot_acct b (i := ⟨2, hlt2⟩) (show c.accts (b.key ⟨2, hlt2⟩) = some f from hf)
  have hWritesA : MemStackOr b.sPre sA (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame ((op17_wall_of_ctx (pf.leg idxLt) cA1).weaken fun _ =>
      trail_wall_slots b hn3 (hNd ⟨0, hlt0⟩) (hNd ⟨1, hlt1⟩) (hNd ⟨2, hlt2⟩)
        (ha0 ▸ Nat.le_of_eq size.1.symm) (ha1 ▸ Nat.le_of_eq size.2.1.symm)
        (ha2 ▸ Nat.le_of_eq size.2.2.symm) idxLt pf.vp)
  obtain ⟨hNumA, hHdrA, hTraA, hOwn1A, hLen1A, hKey1A⟩ := trRd sA hWritesA
  have hSlotA : sA.slot = c.slot :=
    (SvmMetaPres.slot (TypedLiqMeta.mp_settle (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) idx c.slot true)
      hSettle).trans (SvmMetaPres.slot TypedLiqMeta.mp_clock clock)
  have hTrPos : 0 < trailing.length →
      AccountView.nextCursor (b.slotPtr 2)
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) (b.slotPtr 1)) =
      .ok (b.slotPtr 3)
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) (b.slotPtr 1)) := by
    intro hp
    have hHdrMid : AccMemUnchanged b.sPre
        (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) (b.slotPtr 1)) (b.slotPtr 2) 88 := by
      have hSl2 : ACC_MEM_LO.toNat ≤ (b.slotPtr 2).toNat := (b.slot_info (hNd ⟨2, hlt2⟩)).1
      have hStSp : STACK_MEM_HI.toNat ≤ (b.slotPtr 2).toNat := by omega
      intro x hx
      have hWrite : (({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) (b.slotPtr 1)).mem x =
          sA.mem x := by
        have hSpLo : (sA.stackSp - 8).toNat = sA.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
        have hSp8 : ((sA.stackSp - 8) + 8).toNat = (sA.stackSp - 8).toNat + 8 :=
          u64_add_toNat_noWrap (by
            rw [hSpLo]
            omega)
        apply SvmState.mem_writeU64_outside sA (sA.stackSp - 8) x (b.slotPtr 1)
        · exact UInt64.le_iff_toNat_le.mpr (by
            rw [hSpLo]
            change _ ≤ (0xFFFFFFFFFFFFFFF7 : UInt64).toNat
            have hMax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
            omega)
        · refine Or.inr (UInt64.le_iff_toNat_le.mpr ?_)
          rw [hSp8, hSpLo]
          have hx1 := hx.1
          omega
      rw [hWrite]
      exact hHdrA ⟨2, hlt2⟩ x hx
    exact nextCursor_of_hdrUnchanged (i := ⟨2, hlt2⟩) (by exact hlt2) (hNd ⟨2, hlt2⟩) hHdrMid
  let sMid1 := ({ sA with stackSp := sA.stackSp - 8 }).writeU64 (sA.stackSp - 8) (b.slotPtr 1)
  let arr := sA.stackSp - 8
  let ts := if 0 < trailing.length then b.slotPtr 3 else 0
  let tc := UInt64.ofNat trailing.length
  let sCtx := freshSetupState (b.slotPtr 1) b.progIdPtr ts tc sA
  let ctx := sCtx.stackSp
  have hSetup := freshSetup_exists (b.slotPtr 1) b.progIdPtr ts tc sA (hSpA.mono (by omega))
  have hCtxSp : ctx = arr - 40 := by simp [ctx, sCtx, freshSetupState, arr]
  have hArrToNat : arr.toNat = sA.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have hCtxToNat : ctx.toNat = sA.stackSp.toNat - 48 := by
    have h40 := u64_sub_toNat_noWrap (a := arr) (b := 40) (by
      rw [hArrToNat]
      omega)
    rw [hCtxSp, h40, hArrToNat]
    omega
  have hSpCtx : StackRoom sCtx 248 := by
    rw [MathSpecs.StackRoom, show sCtx.stackSp = ctx from rfl, hCtxToNat]
    omega
  have hCtxNW : ∀ off : UInt64, off.toNat + 8 ≤ 48 → (ctx + off).toNat = ctx.toNat + off.toNat := by
    intro off hoff
    exact u64_add_toNat_noWrap (by
      rw [hCtxToNat]
      omega)
  have hCtxFields := freshSetup_fields (b.slotPtr 1) b.progIdPtr ts tc arr ctx sA rfl hCtxSp.symm
    (by omega) hSpHiA hArrToNat hCtxToNat
  let P (k : Nat) (t : SvmState) : Prop :=
    t.stackSp.toNat ≤ ctx.toNat ∧
    SymExec.MemBelowBoundOr ctx.toNat sCtx t (fun _ => False) ∧
    StackRoom t (56 + (8 - k) * 24)
  have pInit : P 0 sCtx := ⟨Nat.le_refl _, SymExec.MemBelowBoundOr.refl _ _ _, hSpCtx⟩
  have pSkip : ∀ (j : UInt64) t, 0 ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t :=
    fun j t _ hj ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono (by omega)⟩
  have hMemStackOfP : ∀ {k t}, P k t → MemStackOr sA t (fun _ => False) := by
    intro k t ⟨_, hBelow, _⟩
    have hStack : MemStackOr sCtx t (fun _ => False) := by
      intro x hx
      apply hBelow x
      intro hxLt
      rcases hxLt with hxLt | hF
      · exact hx (Or.inl (Nat.lt_of_lt_of_le hxLt (by
          rw [hCtxToNat]
          omega)))
      · exact hF.elim
    exact hSetup.2.2.2.trans_same hStack
  have hCtxT : ∀ {k t}, P k t →
      t.readU64 ctx = b.progIdPtr ∧ t.readU64 (ctx + 8) = arr ∧ t.readU64 (ctx + 16) = 1 ∧
      t.readU64 (ctx + 24) = ts ∧ t.readU64 (ctx + 32) = tc ∧ t.readU64 arr = b.slotPtr 1 := by
    intro k t ⟨_, hBelow, _⟩
    have eqSpan : ∀ p, ctx.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → t.readU64 p = sCtx.readU64 p := by
      intro p hp1 hp2
      exact readU64_eq_of_mem_agree hp2 (fun x hx => hBelow x (by
        intro hlt
        rcases hlt with hlt | hF
        · exact absurd (Nat.lt_of_lt_of_le hlt hp1) (Nat.not_lt.mpr hx.1)
        · exact hF.elim))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eqSpan ctx (Nat.le_refl _) (by
          rw [hCtxToNat]
          omega), hCtxFields.1]
    · rw [eqSpan (ctx + 8) (by
            rw [hCtxNW 8 (by decide)]
            omega)
          (by
            rw [hCtxNW 8 (by decide), hCtxToNat]
            omega),
        hCtxFields.2.1]
    · rw [eqSpan (ctx + 16) (by
            rw [hCtxNW 16 (by decide)]
            omega)
          (by
            rw [hCtxNW 16 (by decide), hCtxToNat]
            omega),
        hCtxFields.2.2.1]
    · rw [eqSpan (ctx + 24) (by
            rw [hCtxNW 24 (by decide)]
            omega)
          (by
            rw [hCtxNW 24 (by decide), hCtxToNat]
            omega),
        hCtxFields.2.2.2.1]
    · rw [eqSpan (ctx + 32) (by
            rw [hCtxNW 32 (by decide)]
            omega)
          (by
            rw [hCtxNW 32 (by decide), hCtxToNat]
            omega),
        hCtxFields.2.2.2.2.1]
    · rw [eqSpan arr (by
            rw [hArrToNat, hCtxToNat]
            omega) (by
            rw [hArrToNat]
            omega), hCtxFields.2.2.2.2.2]
  have pCtxOf : ∀ {k t}, P k t → Ctx clk t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (Core.Kernels.legPtrAt (b.dataPtr 2) idx) D1 Mwf H1 L1 := fun hk =>
    cA1.stackOnly (pf.leg idxLt) (hMemStackOfP hk)
  have pOtherLeg : ∀ {j : UInt64} {k t}, j.toNat < 8 → j ≠ idx → P k t →
      Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j) = portfolioLayout.readSlotBytes f.data j.toNat := by
    intro j k t hj hne ht
    have hOther := Ctx.other_leg pf idxLt hj hne.symm (pCtxOf ht)
    refine hOther.trans ((leg_read_of_frame pf.vp hj clockFrame).trans ?_)
    rw [← ha2]
    have hfSz : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, hlt2⟩).data.size :=
      ha2 ▸ Nat.le_of_eq size.2.2.symm
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, portfolioLayout.slotPtr_eq_slotAddr,
      UInt64.ofNat_toNat] using!
      S.readArray ⟨2, hlt2⟩ legLayout portfolioLayout.elem hfSz (by decide) (j := j.toNat) hj
  have pFresh : ∀ (j : UInt64) t, 0 ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j)).active ≠ 0 →
      (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j)).side ≠ SIDE_FLAT →
      (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j)).lastRefreshSlot = c.slot := by
    intro j t _ hj ht
    by_cases he : j = idx
    · subst j
      intro _ _
      rw [(pCtxOf ht).rl]
      rfl
    · have hLegJ := pOtherLeg hj he ht
      intro ha hs
      rw [hLegJ] at ha hs ⊢
      exact (hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e)) ha hs).2.stamped
  have hStepNext : ∀ (j : UInt64) t u, P j.toNat t → j.toNat < 8 →
      AccountFrameAuto.StepFrame (fun _ => False) 24 t u → P (j.toNat + 1) u := by
    intro j t u ⟨hLe, hBelow, hRoom⟩ hj hFr
    refine ⟨Nat.le_trans hFr.spLe hLe, fun x hx => ?_, ?_⟩
    · have hNot : ¬ (x.toNat < t.stackSp.toNat ∨ (fun _ => False) x) := fun h =>
        h.elim (fun hlt => hx (Or.inl (Nat.lt_of_lt_of_le hlt hLe))) False.elim
      exact (hFr.mem x hNot).trans (hBelow x hx)
    · exact (hFr.stack.room_after (need := 56 + (8 - (j.toNat + 1)) * 24) (hRoom.mono (by omega))).mono
        (by omega)
  have pLive : ∀ (j : UInt64) t, 0 ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j)).active ≠ 0 →
      (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) j)).side ≠ SIDE_FLAT →
      ∃ u, Core.Kernels.verifyLegMktFresh (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) j)
        ctx c.slot false t = .ok () u ∧ P (j.toNat + 1) u := by
    intro j t _ hj ht
    have hFrT := hMemStackOfP ht
    have hWrT : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) :=
      hWritesA.trans_same (hFrT.weaken fun _ => False.elim)
    obtain ⟨_, hHdrT, hTraT, hOwn1T, hLen1T, hKey1T⟩ := trRd t hWrT
    have hCtT := hCtxT ht
    have cT := pCtxOf ht
    have hRoom24 : StackRoom t 24 := ht.2.2.mono (by omega)
    by_cases he : j = idx
    · subst j
      intro _ _
      have wf := waterfallM_unchanged_fields M0 (minU (lossOf L0 M0) L0.posPnl)
        (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
      have hMwfEq : Market.read t (b.dataPtr 1) = Mwf := cT.rm
      have hLp := syncL_losing_preserved L0 (kSideOf L0 M0) 0 0 M0.lastOracleSlot
        { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm } c.slot nM nI
      have hL1SideEq : L1.side = L0.side := hLp.1
      have hL1RawEq : L1.rawBasis = L0.rawBasis := hLp.2.1
      have hL1CmEq : L1.cachedMm = nM := hLp.2.2.1
      have hL1EkEq : L1.entryK = kSideOf L0 M0 := hLp.2.2.2.1
      have hL1PoEq : L1.postOracle = if (M0.lastOracleSlot == c.slot) = true then 1 else 0 := hLp.2.2.2.2.1
      have hL1MktEq : L1.market = L0.market := hLp.2.2.2.2.2.2.1
      have hArr : Core.Kernels.findMktInArrLoop arr (Core.Kernels.legPtrAt (b.dataPtr 2) idx + Leg.marketOff)
          0 1 t = .ok (b.slotPtr 1) t := by
        apply findMktInArrLoop_hit0 hCtT.2.2.2.2.2
        have hMktEq : readPubkey t (Core.Kernels.legPtrAt (b.dataPtr 2) idx + Leg.marketOff) = mktKey := by
          change (Leg.read t (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).market = mktKey
          rw [congrArg Leg.market cT.rl, hL1MktEq]
          exact marketKey
        rw [hKey1T, hMktEq]
      have hOrac : Mwf.lastOracleSlot ≠ c.slot ∨ L1.postOracle = 1 := by
        by_cases hOr : Mwf.lastOracleSlot = c.slot
        · right
          rw [hL1PoEq, ← wf.2.2.2.2.2.1, hOr]
          simp
        · exact Or.inl hOr
      have hCm : L1.cachedMm.toNat = newMarginNat L1 Mwf Mwf.mmBps := by
        have hEqMm : newMarginNat L1 Mwf Mwf.mmBps = newMarginNat L0 M0 M0.mmBps := by
          unfold newMarginNat effNat marginAdlFloorNat adlDustNat marginReqNat
          rw [hL1RawEq, hL1SideEq, wf.2.2.2.2.1, wf.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.1,
            wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1,
            wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hEqMm, hL1CmEq]
        exact hnM
      have hE1' : (effNat L1 Mwf * Mwf.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 := by
        have hEqEff : effNat L1 Mwf = effNat L0 M0 := by
          unfold effNat
          rw [hL1RawEq, hL1SideEq, wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1,
            wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hEqEff, wf.2.2.2.2.1]
        exact hE1
      have hDm' : marginReqNat (effNat L1 Mwf) Mwf.markPrice.toNat Mwf.mmBps.toNat +
          adlDustNat (effNat L1 Mwf) (if L1.side = SIDE_LONG then Mwf.oiLong else Mwf.oiShort).toNat
            (if L1.side = SIDE_LONG then Mwf.rawBasisLong else Mwf.rawBasisShort).toNat < 2 ^ 64 := by
        have hEqEff : effNat L1 Mwf = effNat L0 M0 := by
          unfold effNat
          rw [hL1RawEq, hL1SideEq, wf.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.1,
            wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hEqEff, hL1SideEq, wf.2.2.2.2.1, wf.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.1,
          wf.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hDm
      have hL1Side : L1.side ≠ SIDE_FLAT := by
        rw [hL1SideEq]
        exact openSide
      have hL1Raw : 0 < L1.rawBasis.toNat := by
        rw [hL1RawEq]
        exact positive
      have hL1Bk : L1.bankruptMark = 0 := rfl
      have hL1K : L1.entryK = TypedGeneralLiveness.kSideOf L1 Mwf := by
        unfold TypedGeneralLiveness.kSideOf
        rw [hL1EkEq, hL1SideEq, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rfl
      obtain ⟨u, hVf, _, _⟩ := verifyLegFreshAgainstMkt_solvent_exists (b.dataPtr 2)
        (Core.Kernels.legPtrAt (b.dataPtr 2) idx) (b.slotPtr 1) b.progIdPtr c.slot (pf.leg idxLt).vl
        cT.rl (by exact hMwfEq) hOwn1T hLen1T (wf.1.trans magic.2.1) hL1Side hL1Raw hL1Bk hL1K hOrac hCm
        hRoom24 hE1' hDm'
      have hSl1Ne0 : b.slotPtr 1 ≠ 0 := by
        intro h0
        have hLo : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := (b.slot_info (hNd ⟨1, by omega⟩)).1
        have hPos := congrArg UInt64.toNat h0
        change (b.slotPtr 1).toNat = 0 at hPos
        have : 0 < ACC_MEM_LO.toNat := by decide
        omega
      have hRun : Core.Kernels.verifyLegMktFresh (b.dataPtr 2) (Core.Kernels.legPtrAt (b.dataPtr 2) idx)
          ctx c.slot false t = .ok () u := by
        unfold Core.Kernels.verifyLegMktFresh
        refine bind_step ((loadU64_ok_iff (v := b.progIdPtr) ..).mpr
          ⟨by simp [Core.Kernels.FreshCtx.progIdOff, hCtT.1], rfl⟩) ?_
        refine bind_step ((loadU64_ok_iff (v := arr) ..).mpr
          ⟨by simp [Core.Kernels.FreshCtx.mktArrOff, hCtT.2.1], rfl⟩) ?_
        refine bind_step ((loadU64_ok_iff (v := 1) ..).mpr
          ⟨by simp [Core.Kernels.FreshCtx.nArrOff, hCtT.2.2.1], rfl⟩) ?_
        refine bind_step ((loadU64_ok_iff (v := ts) ..).mpr
          ⟨by simp [Core.Kernels.FreshCtx.trailStartOff, hCtT.2.2.2.1], rfl⟩) ?_
        refine bind_step ((loadU64_ok_iff (v := tc) ..).mpr
          ⟨by simp [Core.Kernels.FreshCtx.trailCntOff, hCtT.2.2.2.2.1], rfl⟩) ?_
        rw [ite_eq_left (by decide)]
        refine bind_step hArr ?_
        dsimp only
        rw [ite_eq_left (bne_iff_ne.mpr hSl1Ne0)]
        exact bind_step rfl (bind_step (guard (bne_iff_ne.mpr hSl1Ne0)) hVf)
      exact ⟨u, hRun, hStepNext idx t u ht idxLt (verifyLegMktFresh_stepFrame hRun hRoom24)⟩
    · intro ha hs
      have hLegJ := pOtherLeg hj he ht
      have ⟨hRawPos, hSibJ⟩ := hSib j.toNat hj (fun e => he (UInt64.toNat_inj.mp e))
        (hLegJ ▸ ha) (hLegJ ▸ hs)
      have hSibJ1 : SiblingFresh c mktKey trailing H1 (portfolioLayout.readSlotBytes f.data j.toNat) := by
        refine ⟨hSibJ.idxTr, hSibJ.neMkt, hSibJ.stamped, fun m' hm' => ?_⟩
        rcases hSibJ.kind m' hm' with hSol | hBk
        · exact Or.inl hSol
        · refine Or.inr ⟨hBk.1, hBk.2.1, ?_⟩
          rw [hSyncHCap0, UInt64.toNat_zero]
          omega
      have hTrailNd : trailing.Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2).2
      obtain ⟨u, hRun, hFr⟩ := verifyLegMktFresh_mem (arr := arr) b (by simp [n, metas, trailMetas_length])
        rfl hNd hKeysTr hTrailNd hTr hKey1T hHdrT hTraT hCtT
        (pf.leg hj).vl (pf.vp.mono (by decide)) hLegJ cT.rh hSibJ1 hSibJ.neMkt
        (hLegJ ▸ hs) hRawPos hRoom24
      exact ⟨u, hRun, hStepNext j t u ht hj hFr⟩
  obtain ⟨sEnd, hLoopRun, hLoopPost⟩ := checkAllLegsFreshLoop_live_compose (b.dataPtr 2) ctx c.slot 0 sCtx
    P pInit hSetup.2.1 pSkip pFresh pLive
  have hMemEnd : MemStackOr sA sEnd (fun _ => False) := hMemStackOfP hLoopPost
  have cEnd := cA1.stackOnly (pf.leg idxLt) hMemEnd
  have hSpEnd : StackRoom sEnd 56 := hLoopPost.2.2
  have wf := waterfallM_unchanged_fields M0 (minU (lossOf L0 M0) L0.posPnl) (bufChargeOf L0 M0 H0) (capDebOf L0 M0 H0)
  have hLp := syncL_losing_preserved L0 (kSideOf L0 M0) 0 0 M0.lastOracleSlot
    { H0 with capital := 0, totalLockedMm := H0.totalLockedMm - L0.lockedMm } c.slot nM nI
  have hRawFits1 : L1.rawBasis.toNat ≤ (if L1.side = SIDE_LONG then Mwf.rawBasisLong else Mwf.rawBasisShort).toNat := by
    rw [hLp.2.1, hLp.1, wf.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact rawFits
  obtain ⟨sC1, hCloseRun, hCloseSt, cC1⟩ := close_wd_run_clean (pf.leg idxLt) cEnd L1.side L1.rawBasis
    (hSpEnd.mono (by omega)) hRawFits1
  obtain ⟨sC2, hSideRun, sp2, cC2⟩ := ctx_set_Leg_side (pf.leg idxLt) cC1 SIDE_FLAT
  obtain ⟨sC3, hRawRun, sp3, cC3⟩ := ctx_set_Leg_rawBasis (pf.leg idxLt) cC2 0
  have cw := closeWdM_unchanged_fields Mwf L1.side L1.rawBasis
  have hActivePos : 0 < (closeWdM Mwf L1.side L1.rawBasis).activeLegs.toNat := by
    rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact legsLeft
  obtain ⟨_, sC4, hActRun, sp4, cC4⟩ := ctx_sub_Market_activeLegs (pf.leg idxLt) cC3 1 hActivePos
  have hSp4 : StackRoom sC4 40 :=
    (StackStep.room_after (need := 40) (k := 16) hSpEnd hCloseSt).of_sp_eq (sp4.trans (sp3.trans sp2))
  have hFlatC4 : ({ { L1 with side := SIDE_FLAT } with rawBasis := 0 }).side = SIDE_FLAT := rfl
  have hRawC4 : ({ { L1 with side := SIDE_FLAT } with rawBasis := 0 }).rawBasis = 0 := rfl
  have hLkC4 : ({ { L1 with side := SIDE_FLAT } with rawBasis := 0 }).lockedMm = 0 := hSyncLLk0
  obtain ⟨sC5, hSyncRun, _, cC5⟩ := sync_flat_zero_run pf idxLt c.slot cC4 hSp4 hFlatC4 hRawC4 hLkC4 hSyncHCap0
  obtain ⟨sC6, hFreeRun⟩ := op17_freeLeg_total (b.dataPtr 2) idx sC5
  obtain ⟨w6, z6, _, _, hh6, dd6, mm6⟩ := freeLegIfEmpty_spec pf idx idxLt _ sC6 hFreeRun
  have hFz := flat_zero_fields L1 c.slot (if (Mwf.lastOracleSlot == c.slot) = true then 1 else 0) 0 0
  have hZeroCond : (Leg.read sC5 (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).active ≠ 0 ∧
      (Leg.read sC5 (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).side = SIDE_FLAT ∧
      (Leg.read sC5 (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).rawBasis = 0 ∧
      (Leg.read sC5 (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).posPnl = 0 ∧
      (Leg.read sC5 (Core.Kernels.legPtrAt (b.dataPtr 2) idx)).lockedMm = 0 := by
    rw [cC5.rl]
    exact ⟨hFz.1.symm ▸ (hLp.2.2.2.2.2.1.symm ▸ active), hFz.2.1, hFz.2.2.1,
      hFz.2.2.2.1.trans hLp.2.2.2.2.2.2.2, hSyncLLk0⟩
  have hNumAccounts : LeanSVM.Input.numAccounts ACC_MEM_LO sA = .ok (UInt64.ofNat n) sA :=
    (rawLoadU64_ok_iff ..).mpr ⟨hNumA.symm, rfl⟩
  have hTcEq : (if UInt64.ofNat n > 3 then UInt64.ofNat n - 3 else 0) = UInt64.ofNat trailing.length := by
    have hFitN : n < 2 ^ 64 := by
      have : n = 3 + trailing.length := by simp [n, metas, trailMetas_length]
      omega
    have h3n : (3 : UInt64).toNat = 3 := rfl
    by_cases hp : 0 < trailing.length
    · have hgt : UInt64.ofNat n > 3 := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFitN, h3n]
        simp only [n, metas, trailMetas_length]
        omega)
      rw [ite_eq_left hgt]
      apply UInt64.toNat_inj.mp
      rw [u64_sub_toNat (UInt64.le_of_lt hgt), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFitN, h3n,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp [n, metas, trailMetas_length]
    · have htr0 : trailing.length = 0 := by omega
      have hn3' : n = 3 := by simp [n, metas, trailMetas_length, htr0]
      have hng : ¬ (UInt64.ofNat n > 3) := by
        intro h
        have hlt3 := UInt64.lt_iff_toNat_lt.mp h
        rw [hn3'] at hlt3
        exact absurd hlt3 (by decide)
      rw [ite_eq_right hng, htr0]
      rfl
  have hCloseSide : (if L0.side == SIDE_LONG then
      Core.Kernels.closeSingleLegSide (b.dataPtr 1) Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
        L0.rawBasis true
      else Core.Kernels.closeSingleLegSide (b.dataPtr 1) Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff
        L0.rawBasis true) sEnd = .ok () sC1 := by
    rw [hLp.1, hLp.2.1] at hCloseRun
    exact hCloseRun
  have hRun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTx c metas [] clearDeadIx pid) = .ok () sC6 := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    have unpack : Core.TradeAndLiqOps.DexMarketPortfolioAccs.unpack ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.ixSlice, b.progIdPtr) b.sPre :=
      bind_step (fwd_unpack3 b _ hn3 fun j hj => match j with
        | ⟨0, _⟩ => hNd ⟨0, hlt0⟩
        | ⟨1, _⟩ => hNd ⟨1, hlt1⟩
        | ⟨2, _⟩ => hNd ⟨2, hlt2⟩
        | ⟨k + 3, _⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 k))).run rfl
    refine bind_step unpack (checks _ _ ?_)
    refine bind_step (fieldRun Market.status pre.rm) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock ?_)
    refine scan _ _ (bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl) ?_))
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr openSide,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr positive)⟩)) (bind_step hSettle ?_)
    have hSfGt : shortfallOf L0 M0 H0 > 0 :=
      UInt64.lt_iff_toNat_lt.mpr (by simpa only [UInt64.toNat_zero] using hSf)
    rw [ite_eq_left hSfGt]
    refine freshSetup_bind_run ACC_MEM_LO (b.dataPtr 2) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr ts tc
      (UInt64.ofNat n) c.slot sA sEnd sC6 _ hNumAccounts hTcEq (fun hgt => ?_) (fun hng => ?_) hLoopRun ?_
    · have hp : 0 < trailing.length := by
        have hlt := UInt64.lt_iff_toNat_lt.mp hgt
        rw [UInt64.toNat_zero, show tc.toNat = trailing.length from by
          dsimp only [tc]
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]] at hlt
        exact hlt
      have hTsPos : ts = b.slotPtr 3 := ite_eq_left hp
      rw [hTsPos]
      exact hTrPos hp
    · have hnp : ¬ (0 < trailing.length) := by
        intro hp
        apply hng
        apply UInt64.lt_iff_toNat_lt.mpr
        rw [UInt64.toNat_zero, show tc.toNat = trailing.length from by
          dsimp only [tc]
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]]
        exact hp
      exact ite_eq_right hnp
    · rw [beq_iff_eq.mpr winddown]
      by_cases hb : ((portfolioLayout.readSlotBytes f.data idx.toNat).side == SIDE_LONG) = true
      · simp only [hb, ↓reduceIte] at ⊢
        simp only [show (L0.side == SIDE_LONG) = true from hb, ↓reduceIte] at hCloseSide
        refine bind_step hCloseSide ?_
        refine bind_step hSideRun ?_
        refine bind_step hRawRun ?_
        refine bind_step hActRun ?_
        refine bind_step hSyncRun ?_
        exact hFreeRun
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at ⊢
        simp only [show ((L0.side == SIDE_LONG) = true) ↔ False from by
          exact ⟨fun h => hb h, False.elim⟩, ↓reduceIte] at hCloseSide
        refine bind_step hCloseSide ?_
        refine bind_step hSideRun ?_
        refine bind_step hRawRun ?_
        refine bind_step hActRun ?_
        refine bind_step hSyncRun ?_
        exact hFreeRun
  have hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () sC6 :=
    (route_serialized bounds (by decide)).trans hRun
  refine ⟨sC6, hRun, hDisp, ?_⟩
  apply epi clk sC6 clockFrame
    ((op17_wall_of_ctx (pf.leg idxLt) cC5).trans_same
      (legWrites_wall (d := S.slots.dataPtr 0) (m := S.slots.dataPtr 1) (p := S.slots.dataPtr 2) w6))
  intro d' m' f' eD eM eH eL eO
  refine ⟨eD.trans (dd6.trans cC5.rd), ?_, ?_, eL.trans (z6 hZeroCond), eO⟩
  · rw [eM, mm6, cC5.rm]
    unfold losingClearedM
    rw [cw.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLp.1, hLp.2.1]
  · rw [eH, hh6, cC5.rh]
    unfold losingClearedH H1 syncH
    dsimp only
    rw [lockRebal_zero_cap]
    have hMmTot : (if (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) + nM ≥ nM then
        (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) + nM - nM else 0) =
        if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0 := by
      rw [← hnM] at hMm
      exact tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM hMm
    have hImTot : (if (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) + nI ≥ nI then
        (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) + nI - nI else 0) =
        if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0 := by
      rw [← hnI] at hIm
      exact tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI hIm
    have hL1Ci : L1.cachedIm = nI := rfl
    rw [hLp.2.2.1, hL1Ci, hMmTot, hImTot]

/-- Strict OI & rawBasis reduction plus explicit waterfall accounting for losing `ClearDeadLeg`. -/
theorem op13_clearDeadLeg_losing_waterfall_oi_reduction (c : Chain) (pid dexKey mktKey pflKey : Pubkey)
    (trailing : List Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (trailMetas dexKey mktKey pflKey trailing) [] clearDeadIx)
    (distinct : (dexKey :: mktKey :: pflKey :: trailing).Nodup)
    (htrLen : trailing.length ≤ 8)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (hTr : ∀ k ∈ trailing, TrailMktInfo pid c k)
    (hSib : ∀ j : Nat, j < 8 → j ≠ idx.toNat →
      let lj := portfolioLayout.readSlotBytes f.data j
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      0 < lj.rawBasis.toNat ∧ SiblingFresh c mktKey trailing (PortfolioHeader.readBytes f.data) lj)
    (hLt : kSideOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data) <
      (portfolioLayout.readSlotBytes f.data idx.toNat).entryK)
    (hSf : 0 < (shortfallOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat)
    (rawFits : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤
      (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).rawBasisLong else (Market.readBytes m.data).rawBasisShort).toNat)
    (oiPos : 0 < (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
        then (Market.readBytes m.data).oiLong else (Market.readBytes m.data).oiShort).toNat)
    (oiStrict : let L := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let r := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      L.rawBasis = r ∨ r.toNat ≤ L.rawBasis.toNat * oi.toNat)
    (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (hPbLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
      (Market.readBytes m.data).totalPosPnl.toNat)
    (hLock : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (hCap : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (hCapDebLe : (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl.toNat ≤
        (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)).toNat ∧
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat ≤
        (Dex.readBytes d.data).totalCapital.toNat)
    (hTBuf : (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
      (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat ≤
      (Dex.readBytes d.data).totalBuffer.toNat)
    (hIns : (Market.readBytes m.data).insurance.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hTIns : (Dex.readBytes d.data).totalInsurance.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hPool : (Market.readBytes m.data).realizedPool.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (hRes : (Dex.readBytes d.data).totalResidual.toNat +
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat)
        (Market.readBytes m.data) (PortfolioHeader.readBytes f.data)).toNat +
      ((PortfolioHeader.readBytes f.data).capital +
        (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm).toNat < 2 ^ 64)
    (marginFits : let L := portfolioLayout.readSlotBytes f.data idx.toNat
      let M := Market.readBytes m.data
      let H := PortfolioHeader.readBytes f.data
      (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
        adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
        adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
          (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat +
        newMarginNat L M M.mmBps < 2 ^ 64 ∧
      (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat +
        newMarginNat L M M.imBps < 2 ^ 64) :
    let metas := trailMetas dexKey mktKey pflKey trailing
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serializeTx c metas [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c metas [] t
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H0 := PortfolioHeader.readBytes f.data
      let L0 := portfolioLayout.readSlotBytes f.data idx.toNat
      ∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧
        Dex.readBytes d'.data = losingClearedD D0 M0 L0 H0 ∧
        Market.readBytes m'.data = losingClearedM M0 L0 H0 ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H0 L0 ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).side = SIDE_FLAT ∧
        (portfolioLayout.readSlotBytes f'.data idx.toNat).rawBasis = 0 ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
          else (Market.readBytes m'.data).oiShort).toNat <
          (if L0.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat ∧
        (if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort).toNat <
          (if L0.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
        ((if L0.side = SIDE_LONG then (Market.readBytes m'.data).rawBasisLong
          else (Market.readBytes m'.data).rawBasisShort) = 0 →
          (if L0.side = SIDE_LONG then (Market.readBytes m'.data).oiLong
            else (Market.readBytes m'.data).oiShort) = 0) := by
  obtain ⟨t, hRun, hDisp, ⟨d', m', f', hd', hm', hf', _, _, _, _, _, _, eD, eM, eH, eL, -⟩, -⟩ :=
    op13_clearDeadLeg_losing_constructive c pid dexKey mktKey pflKey trailing d m f bounds distinct htrLen
      hd hm hf owner size magic linked winddown idx idxLt first target hTr hSib hLt hSf rawFits legsLeft
      hPbLe hLock hCap hCapDebLe hTBuf hIns hTIns hPool hRes marginFits
  refine ⟨t, hRun, hDisp, d', m', f', hd', hm', hf', eD, eM, eH, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eL]
    rfl
  · rw [eL]
    rfl
  · rw [eM]
    exact losingClearedM_oi_lt oiPos target.2.2.2.2 rawFits oiStrict
  · rw [eM]
    exact losingClearedM_rawBasis_lt target.2.2.2.2 rawFits
  · intro hz
    rw [eM] at hz ⊢
    unfold losingClearedM at hz ⊢
    have wf := waterfallM_unchanged_fields (Market.readBytes m.data)
      (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
        (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
      (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
        (PortfolioHeader.readBytes f.data))
      (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
        (PortfolioHeader.readBytes f.data))
    have rawFits' : (portfolioLayout.readSlotBytes f.data idx.toNat).rawBasis.toNat ≤
        (if (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG then
          (waterfallM (Market.readBytes m.data)
            (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
              (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
            (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
              (PortfolioHeader.readBytes f.data))
            (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
              (PortfolioHeader.readBytes f.data))).rawBasisLong
        else
          (waterfallM (Market.readBytes m.data)
            (minU (lossOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data))
              (portfolioLayout.readSlotBytes f.data idx.toNat).posPnl)
            (bufChargeOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
              (PortfolioHeader.readBytes f.data))
            (capDebOf (portfolioLayout.readSlotBytes f.data idx.toNat) (Market.readBytes m.data)
              (PortfolioHeader.readBytes f.data))).rawBasisShort).toNat := by
      split
      · rw [wf.2.2.2.2.2.2.2.2.2.2.2.1]
        simpa [*] using rawFits
      · rw [wf.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simpa [*] using rawFits
    have hZ := closeWdM_oi_zero_of_raw_zero target.2.2.2.2 rawFits' (by
      by_cases hs : (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
      · simp only [hs, ↓reduceIte] at hz ⊢
        exact hz
      · simp only [hs, ↓reduceIte] at hz ⊢
        exact hz)
    by_cases hs : (portfolioLayout.readSlotBytes f.data idx.toNat).side = SIDE_LONG
    · simp only [hs, ↓reduceIte] at hZ ⊢
      exact hZ
    · simp only [hs, ↓reduceIte] at hZ ⊢
      exact hZ

/-- Minimal chain invariant for wind-down exit across losing and non-losing steps. -/
structure WdEnv (pid dexKey mktKey : Pubkey) (c : Chain) (d m : ChainAcct) : Prop where
  cdb : ChainDataBounded c
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  od : d.owner = pid
  om : m.owner = pid
  sd : d.data.size = Dex.size.toNat
  sm : m.data.size = Market.size.toNat
  dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX
  mmagic : (Market.readBytes m.data).magic = MAGIC_MARKET
  mdex : (Market.readBytes m.data).dex = dexKey
  winddown : (Market.readBytes m.data).status = STATUS_WINDDOWN

/-- `WdEnv` yields `TypedWindDownComplete.Env` once OI is drained. -/
theorem WdEnv.toEnv {pid dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (en : WdEnv pid dexKey mktKey c d m) :
    Env pid dexKey mktKey (Market.readBytes m.data) c d m :=
  ⟨en.cdb, en.hd, en.hm, en.od, en.om, en.sd, en.sm, en.dmagic, en.mmagic,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Bundled losing-leg preconditions for one `ClearDeadLeg` step with trailing markets. -/
structure LosingOk (pid dexKey mktKey : Pubkey) (c : Chain) (D : Dex) (M : Market)
    (j : Jb) (trailing : List Pubkey) : Prop where
  own : j.acct.owner = pid
  size : j.acct.data.size = portfolioLayout.totalSize.toNat
  magic : j.hdr.magic = MAGIC_PORTFOLIO
  linked : j.hdr.dex = dexKey
  idxLt : j.idx.toNat < 8
  first : ∀ i < j.idx.toNat, (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
    (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ M.marketId
  target : j.leg.active ≠ 0 ∧ j.leg.marketId = M.marketId ∧ j.leg.market = mktKey ∧
    j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat
  trLen : trailing.length ≤ 8
  hTr : ∀ k ∈ trailing, TrailMktInfo pid c k
  hSib : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
    let li := portfolioLayout.readSlotBytes j.acct.data i
    li.active ≠ 0 → li.side ≠ SIDE_FLAT →
    0 < li.rawBasis.toNat ∧ SiblingFresh c mktKey trailing j.hdr li
  hLt : kSideOf j.leg M < j.leg.entryK
  hSf : 0 < (shortfallOf j.leg M j.hdr).toNat
  rawFits : j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  legsLeft : 0 < M.activeLegs.toNat
  hPbLe : j.leg.posPnl.toNat ≤ M.totalPosPnl.toNat
  hLock : j.leg.lockedMm.toNat ≤ j.hdr.totalLockedMm.toNat
  hCap : j.hdr.capital.toNat + j.hdr.totalLockedMm.toNat < 2 ^ 64
  hCapDebLe : j.leg.posPnl.toNat ≤ (lossOf j.leg M).toNat ∧
    (j.hdr.capital + j.leg.lockedMm).toNat ≤ D.totalCapital.toNat
  hTBuf : (bufChargeOf j.leg M j.hdr).toNat ≤ D.totalBuffer.toNat
  hIns : M.insurance.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hTIns : D.totalInsurance.toNat + (bufChargeOf j.leg M j.hdr).toNat +
    (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hPool : M.realizedPool.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  hRes : D.totalResidual.toNat + (bufChargeOf j.leg M j.hdr).toNat + (j.hdr.capital + j.leg.lockedMm).toNat < 2 ^ 64
  marginFits : (effNat j.leg M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat < 2 ^ 64 ∧
    marginReqNat (effNat j.leg M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat j.leg M) (if j.leg.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if j.leg.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
    (if j.hdr.totalMm ≥ j.leg.cachedMm then j.hdr.totalMm - j.leg.cachedMm else 0).toNat +
      newMarginNat j.leg M M.mmBps < 2 ^ 64 ∧
    (if j.hdr.totalIm ≥ j.leg.cachedIm then j.hdr.totalIm - j.leg.cachedIm else 0).toNat +
      newMarginNat j.leg M M.imBps < 2 ^ 64

/-- Chain step for `ClearDeadLeg` on one losing leg (`sf > 0`). -/
theorem clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (trailing : List Pubkey) (en : WdEnv E.pid dexKey mktKey c d m)
    (nd : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (hj : c.accts j.key = some j.acct)
    (lo : LosingOk E.pid dexKey mktKey c (Dex.readBytes d.data) (Market.readBytes m.data) j trailing) :
    ∃ c' d' m', (StpOp E IxOp.clearDeadLeg c c' ∧
      ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c c') ∧ WdEnv E.pid dexKey mktKey c' d' m' ∧
      Dex.readBytes d'.data = losingClearedD (Dex.readBytes d.data) (Market.readBytes m.data) j.leg j.hdr ∧
      Market.readBytes m'.data = losingClearedM (Market.readBytes m.data) j.leg j.hdr ∧
      (∃ f', c'.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH j.hdr j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg ∧
        ∀ i, i < 8 → i ≠ j.idx.toNat →
          portfolioLayout.readSlotBytes f'.data i = portfolioLayout.readSlotBytes j.acct.data i) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → c'.accts k = c.accts k := by
  let metas := trailMetas dexKey mktKey j.key trailing
  have bd : AgaveTxBounds c metas [] clearDeadIx :=
    bounds_of_cdb _ _ _ en.cdb (by
      simp [metas, trailMetas_length]
      have := lo.trLen
      omega) (by decide)
  obtain ⟨t, -, ok, ⟨d', m', f', hd', hm', hf', od', om', of', sd', sm', sf', rd', rm', rh', rl', rsib⟩, fr⟩ :=
    op13_clearDeadLeg_losing_constructive c E.pid dexKey mktKey j.key trailing d m j.acct bd nd lo.trLen
      en.hd en.hm hj ⟨en.od, en.om, lo.own⟩ ⟨en.sd, en.sm, lo.size⟩ ⟨en.dmagic, en.mmagic, lo.magic⟩
      ⟨en.mdex, lo.linked⟩ en.winddown j.idx lo.idxLt lo.first lo.target lo.hTr lo.hSib lo.hLt lo.hSf
      lo.rawFits lo.legsLeft lo.hPbLe lo.hLock lo.hCap lo.hCapDebLe lo.hTBuf lo.hIns lo.hTIns lo.hPool lo.hRes
      lo.marginFits
  have wf := waterfallM_unchanged_fields (Market.readBytes m.data)
    (minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl)
    (bufChargeOf j.leg (Market.readBytes m.data) j.hdr)
    (capDebOf j.leg (Market.readBytes m.data) j.hdr)
  have cw := closeWdM_unchanged_fields
    (waterfallM (Market.readBytes m.data) (minU (lossOf j.leg (Market.readBytes m.data)) j.leg.posPnl)
      (bufChargeOf j.leg (Market.readBytes m.data) j.hdr) (capDebOf j.leg (Market.readBytes m.data) j.hdr))
    j.leg.side j.leg.rawBasis
  have hcdb' : ChainDataBounded (commitTx c metas [] t) := by
    intro k a hk
    by_cases h1 : k = dexKey
    · rw [h1, hd'] at hk
      cases hk
      rw [sd']
      exact en.sd ▸ en.cdb dexKey d en.hd
    · by_cases h2 : k = mktKey
      · rw [h2, hm'] at hk
        cases hk
        rw [sm']
        exact en.sm ▸ en.cdb mktKey m en.hm
      · by_cases h3 : k = j.key
        · rw [h3, hf'] at hk
          cases hk
          rw [sf']
          exact en.cdb j.key j.acct hj
        · rw [fr k h1 h2 h3] at hk
          exact en.cdb k a hk
  have hMm' : (Market.readBytes m'.data).magic = MAGIC_MARKET := by
    rw [rm']
    unfold losingClearedM
    rw [cw.1, wf.1]
    exact en.mmagic
  have hDex' : (Market.readBytes m'.data).dex = dexKey := by
    rw [rm']
    unfold losingClearedM
    rw [cw.2.2.2.1, wf.2.2.2.1]
    exact en.mdex
  have hWd' : (Market.readBytes m'.data).status = STATUS_WINDDOWN := by
    rw [rm']
    unfold losingClearedM
    rw [cw.2.1, wf.2.1]
    exact en.winddown
  refine ⟨commitTx c metas [] t, d', m',
    ⟨⟨agaveStep_of_dispatch_ok bd ok (by simp), metas, clearDeadIx, t, bd, by decide, by decide, ok, rfl⟩,
      ⟨t, bd, ok, rfl⟩⟩,
    ⟨hcdb', hd', hm', od', om', sd'.trans en.sd, sm'.trans en.sm, rd' ▸ en.dmagic, hMm', hDex', hWd'⟩,
    rd', rm', ⟨f', hf', of', sf', rh', rl', rsib⟩, rfl, fr⟩

private theorem probeBankrupt_seq_with_mkts (E : Pr) {dexKey pflKey : Pubkey} :
    ∀ (bs : List Pb) {c : Chain} {d f : ChainAcct}, ChainDataBounded c → (dexKey :: pflKey :: bs.map Pb.mkt).Nodup →
    c.accts dexKey = some d → c.accts pflKey = some f → Acc E.pid dexKey d f → (bs.map (·.idx.toNat)).Nodup →
    (∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) (PortfolioHeader.readBytes f.data) (VW f) b.idx) →
    ∃ c' d' f', (StepsNOp E IxOp.refreshLeg bs.length c c' ∧
      ExactTxs E (bs.map fun b => (probeMetas dexKey b.mkt pflKey, probeIx)) c c') ∧
      ChainDataBounded c' ∧ c'.accts dexKey = some d' ∧
      c'.accts pflKey = some f' ∧ Acc E.pid dexKey d' f' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
      PortfolioHeader.readBytes f'.data = PortfolioHeader.readBytes f.data ∧
      (∀ b ∈ bs, portfolioLayout.readSlotBytes f'.data b.idx.toNat = { portfolioLayout.readSlotBytes f.data b.idx.toNat
        with bankruptMark := 1, lastRefreshSlot := c.slot }) ∧
      (∀ j, j < 8 → (∀ b ∈ bs, b.idx.toNat ≠ j) → portfolioLayout.readSlotBytes f'.data j =
        portfolioLayout.readSlotBytes f.data j) ∧
      (∀ b ∈ bs, ∃ m', c'.accts b.mkt = some m' ∧ MAcc E.pid dexKey m' ∧
        Market.readBytes m'.data = Market.readBytes b.macct.data) ∧
      c'.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ pflKey → k ∉ bs.map Pb.mkt → c'.accts k = c.accts k := by
  intro bs
  induction bs with
  | nil =>
    exact fun {c d f} cdb _ hd hf da _ _ => ⟨c, d, f, ⟨rfl, rfl⟩, cdb, hd, hf, da, rfl, rfl,
      fun _ h => absurd h List.not_mem_nil, fun _ _ _ => rfl, fun _ h => absurd h List.not_mem_nil,
      rfl, fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
    intro c d f cdb nd hd hf da hidx hb
    have hb0 := hb b (List.mem_cons_self ..)
    have nd3 : [dexKey, b.mkt, pflKey].Nodup := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or] at nd ⊢
      grind
    obtain ⟨c1, d1, m1, f1, st, cdb1, hd1, hm1, hf1, da1, ma1, rdx, rm1, rhd, rslot, rsib, rcs, rfr⟩ :=
      op10_probeBankrupt_marks_leg E cdb nd3 hd hb0.1 hf da hb0.2.1 hb0.2.2
    have ndS := List.nodup_cons.mp nd
    have ndS2 := List.nodup_cons.mp ndS.2
    have ndS3 := List.nodup_cons.mp ndS2.2
    have hidxS := List.nodup_cons.mp hidx
    have ndTail : (dexKey :: pflKey :: bs.map Pb.mkt).Nodup :=
      nd.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)))
    have hbTail : ∀ b' ∈ bs, c1.accts b'.mkt = some b'.macct ∧ MAcc E.pid dexKey b'.macct ∧
        Pk b'.mkt (Market.readBytes b'.macct.data) (PortfolioHeader.readBytes f1.data) (VW f1) b'.idx := by
      intro b' hb'
      have hneMkt : b'.mkt ≠ b.mkt := fun e => ndS3.1 (e ▸ List.mem_map_of_mem hb')
      have hneDex : b'.mkt ≠ dexKey := fun e =>
        ndS.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ List.mem_map_of_mem hb')))
      have hnePfl : b'.mkt ≠ pflKey := fun e => ndS2.1 (List.mem_cons_of_mem _ (e ▸ List.mem_map_of_mem hb'))
      have hb'0 := hb b' (List.mem_cons_of_mem _ hb')
      refine ⟨(rfr b'.mkt hneDex hneMkt hnePfl).trans hb'0.1, hb'0.2.1, ?_⟩
      refine hb'0.2.2.congr (fun k hk => ?_) rhd
      by_cases ek : k = b.idx.toNat
      · subst ek
        simp [VW, rslot, LegV]
      · simp [VW, rsib k hk ek]
    obtain ⟨c2, d2, f2, st2, cdb2, hd2, hf2, da2, rdx2, rhd2, hbs2, rsib2, rmk2, rcs2, rfr2⟩ :=
      ih cdb1 ndTail hd1 hf1 da1 hidxS.2 hbTail
    refine ⟨c2, d2, f2, ⟨⟨c1, st.1, st2.1⟩, ⟨c1, st.2, st2.2⟩⟩, cdb2, hd2, hf2, da2,
      rdx2.trans rdx, rhd2.trans rhd, ?_, ?_, ?_,
      rcs2.trans rcs, ?_⟩
    · intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb''
      · have hne : ∀ x ∈ bs, x.idx.toNat ≠ b'.idx.toNat := fun x hx e =>
          hidxS.1 (List.mem_map.mpr ⟨x, hx, e⟩)
        rw [rsib2 b'.idx.toNat (hb b' (List.mem_cons_self ..)).2.2.lt hne, rslot]
      · have hne : b'.idx.toNat ≠ b.idx.toNat := fun e =>
          hidxS.1 (List.mem_map.mpr ⟨b', hb'', e⟩)
        rw [hbs2 b' hb'', rsib b'.idx.toNat (hb b' (List.mem_cons_of_mem _ hb'')).2.2.lt hne, rcs]
    · intro k hk hne
      rw [rsib2 k hk fun b' hb' => hne b' (List.mem_cons_of_mem _ hb'),
        rsib k hk fun e => hne b (List.mem_cons_self ..) e.symm]
    · intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb''
      · exact ⟨m1, (rfr2 b'.mkt
          (fun e => ndS.1 (by
            rw [← e]
            simp))
          (fun e => ndS2.1 (by
            rw [← e]
            simp)) ndS3.1).trans hm1, ma1, rm1⟩
      · exact rmk2 b' hb''
    · intro k h1 h2 h3
      have h3' : k ≠ b.mkt ∧ k ∉ bs.map Pb.mkt := by simpa using h3
      exact (rfr2 k h1 h2 h3'.2).trans (rfr k h1 h3'.1 h2)

private theorem stampL_other_fields (L : Leg) (slot : UInt64) :
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).active = L.active ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).side = L.side ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).rawBasis = L.rawBasis ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).market = L.market ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).entryK = L.entryK ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).posPnl = L.posPnl ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).lockedMm = L.lockedMm ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).bankruptMark = 1 ∧
    ({ L with bankruptMark := 1, lastRefreshSlot := slot }).lastRefreshSlot = slot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Combined permissionless step sequence for a portfolio with a losing leg (`sf > 0`) and mixed siblings:
    `bs.length + sols.length` steps of `IxOp.refreshLeg` (`probeBankrupt` + solvent refresh) followed by
    one `IxOp.clearDeadLeg` step with trailing markets, leaving the market drained by `losingClearedM`. -/
theorem probe_and_clear_losing_step (E : Pr) {dexKey mktKey : Pubkey} {c : Chain} {d m : ChainAcct}
    (j : Jb) (bs : List Pb) (sols : List RefreshSol) (trailing : List Pubkey)
    (en : WdEnv E.pid dexKey mktKey c d m)
    (ndTrail : (dexKey :: mktKey :: j.key :: trailing).Nodup)
    (ndRef : (bs.map Pb.mkt ++ sols.map RefreshSol.mkt).Nodup)
    (hj : c.accts j.key = some j.acct)
    (hidx : (j.idx.toNat :: (bs.map (·.idx.toNat) ++ sols.map (·.idx.toNat))).Nodup)
    (hb : ∀ b ∈ bs, c.accts b.mkt = some b.macct ∧ MAcc E.pid dexKey b.macct ∧
      Pk b.mkt (Market.readBytes b.macct.data) j.hdr (VW j.acct) b.idx ∧ b.mkt ∈ trailing)
    (hsol : SolAllFit E.pid dexKey c j.acct sols j.hdr ∧ ∀ s ∈ sols, s.mkt ∈ trailing)
    (own : j.acct.owner = E.pid) (size : j.acct.data.size = portfolioLayout.totalSize.toNat)
    (magic : j.hdr.magic = MAGIC_PORTFOLIO) (linked : j.hdr.dex = dexKey)
    (idxLt : j.idx.toNat < 8)
    (first : ∀ i < j.idx.toNat,
      (portfolioLayout.readSlotBytes j.acct.data i).active = 0 ∨
      (portfolioLayout.readSlotBytes j.acct.data i).marketId ≠ (Market.readBytes m.data).marketId)
    (target : j.leg.active ≠ 0 ∧ j.leg.marketId = (Market.readBytes m.data).marketId ∧
      j.leg.market = mktKey ∧ j.leg.side ≠ SIDE_FLAT ∧ 0 < j.leg.rawBasis.toNat)
    (trLen : trailing.length ≤ 8)
    (hTr : ∀ k ∈ trailing, TrailMktInfo E.pid c k)
    (hSibPre : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes j.acct.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧
      ((∃ b ∈ bs, b.idx.toNat = i) ∨
        (∃ s ∈ sols, s.idx.toNat = i) ∨
        SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols) li))
    (hBsCap : ∀ b ∈ bs,
      let Lb := portfolioLayout.readSlotBytes j.acct.data b.idx.toNat
      let Mb := Market.readBytes b.macct.data
      kSideOf Lb Mb < Lb.entryK ∧
      Lb.posPnl.toNat + (foldSolH j.acct j.hdr sols).capital.toNat + Lb.lockedMm.toNat < (lossOf Lb Mb).toNat)
    (hSolFits : ∀ s ∈ sols,
      let Ls := portfolioLayout.readSlotBytes j.acct.data s.idx.toNat
      let Ms := Market.readBytes s.macct.data
      (effNat Ls Ms * Ms.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat Ls Ms) Ms.markPrice.toNat Ms.mmBps.toNat +
        adlDustNat (effNat Ls Ms) (if Ls.side = SIDE_LONG then Ms.oiLong else Ms.oiShort).toNat
          (if Ls.side = SIDE_LONG then Ms.rawBasisLong else Ms.rawBasisShort).toNat < 2 ^ 64)
    (hPostBounds :
      let D0 := Dex.readBytes d.data
      let M0 := Market.readBytes m.data
      let H1 := foldSolH j.acct j.hdr sols
      kSideOf j.leg M0 < j.leg.entryK ∧
      0 < (shortfallOf j.leg M0 H1).toNat ∧
      j.leg.rawBasis.toNat ≤ (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat ∧
      0 < M0.activeLegs.toNat ∧
      j.leg.posPnl.toNat ≤ M0.totalPosPnl.toNat ∧
      j.leg.lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 ∧
      (j.leg.posPnl.toNat ≤ (lossOf j.leg M0).toNat ∧ (H1.capital + j.leg.lockedMm).toNat ≤ D0.totalCapital.toNat) ∧
      (bufChargeOf j.leg M0 H1).toNat ≤ D0.totalBuffer.toNat ∧
      M0.insurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalInsurance.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      M0.realizedPool.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      D0.totalResidual.toNat + (bufChargeOf j.leg M0 H1).toNat + (H1.capital + j.leg.lockedMm).toNat < 2 ^ 64 ∧
      (effNat j.leg M0 * M0.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.mmBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat < 2 ^ 64 ∧
      marginReqNat (effNat j.leg M0) M0.markPrice.toNat M0.imBps.toNat +
        adlDustNat (effNat j.leg M0) (if j.leg.side = SIDE_LONG then M0.oiLong else M0.oiShort).toNat
          (if j.leg.side = SIDE_LONG then M0.rawBasisLong else M0.rawBasisShort).toNat < 2 ^ 64 ∧
      (if H1.totalMm ≥ j.leg.cachedMm then H1.totalMm - j.leg.cachedMm else 0).toNat +
        newMarginNat j.leg M0 M0.mmBps < 2 ^ 64 ∧
      (if H1.totalIm ≥ j.leg.cachedIm then H1.totalIm - j.leg.cachedIm else 0).toNat +
        newMarginNat j.leg M0 M0.imBps < 2 ^ 64) :
    let D0 := Dex.readBytes d.data
    let M0 := Market.readBytes m.data
    let H1 := foldSolH j.acct j.hdr sols
    ∃ c₁ c₂ d₂ m₂,
      (StepsNOp E IxOp.refreshLeg (bs.length + sols.length) c c₁ ∧
        ExactTxs E ((bs.map fun b => (probeMetas dexKey b.mkt j.key, probeIx)) ++
          (sols.map fun s => (op17Metas dexKey s.mkt j.key, refreshSolIx))) c c₁) ∧
      (StpOp E IxOp.clearDeadLeg c₁ c₂ ∧
        ExactTx E (trailMetas dexKey mktKey j.key trailing) clearDeadIx c₁ c₂) ∧
      WdEnv E.pid dexKey mktKey c₂ d₂ m₂ ∧
      Dex.readBytes d₂.data = losingClearedD D0 M0 j.leg H1 ∧
      Market.readBytes m₂.data = losingClearedM M0 j.leg H1 ∧
      (∃ f', c₂.accts j.key = some f' ∧ f'.owner = E.pid ∧ f'.data.size = j.acct.data.size ∧
        PortfolioHeader.readBytes f'.data = losingClearedH H1 j.leg ∧
        portfolioLayout.readSlotBytes f'.data j.idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
      c₂.slot = c.slot ∧
      ∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ j.key → k ∉ bs.map Pb.mkt → k ∉ sols.map RefreshSol.mkt →
        c₂.accts k = c.accts k := by
  have hndT1 := List.nodup_cons.mp ndTrail
  have hndT2 := List.nodup_cons.mp hndT1.2
  have hndT3 := List.nodup_cons.mp hndT2.2
  have hMemDiff : ∀ k ∈ trailing, k ≠ dexKey ∧ k ≠ mktKey ∧ k ≠ j.key := fun k hk =>
    ⟨fun e => hndT1.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ hk))),
     fun e => hndT2.1 (List.mem_cons_of_mem _ (e ▸ hk)),
     fun e => hndT3.1 (e ▸ hk)⟩
  have hndBsSols : (dexKey :: j.key :: (bs.map Pb.mkt ++ sols.map RefreshSol.mkt)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun e => ?_, List.nodup_cons.mpr ⟨fun e => ?_, ndRef⟩⟩
    · rcases List.mem_cons.mp e with h | h
      · exact hndT1.1 (by
          rw [h]
          simp)
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨b, hbM, hbEq⟩ := List.mem_map.mp h
          exact (hMemDiff b.mkt (hb b hbM).2.2.2).1 hbEq
        · obtain ⟨s, hsM, hsEq⟩ := List.mem_map.mp h
          exact (hMemDiff s.mkt (hsol.2 s hsM)).1 hsEq
    · rcases List.mem_append.mp e with h | h
      · obtain ⟨b, hbM, hbEq⟩ := List.mem_map.mp h
        exact (hMemDiff b.mkt (hb b hbM).2.2.2).2.2 hbEq
      · obtain ⟨s, hsM, hsEq⟩ := List.mem_map.mp h
        exact (hMemDiff s.mkt (hsol.2 s hsM)).2.2 hsEq
  have hndBs : (dexKey :: j.key :: bs.map Pb.mkt).Nodup :=
    hndBsSols.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_left ..)))
  have hndSols : (dexKey :: j.key :: sols.map RefreshSol.mkt).Nodup :=
    hndBsSols.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.sublist_append_right ..)))
  have hidxN := List.nodup_cons.mp hidx
  have hidxBs : (bs.map (·.idx.toNat)).Nodup := hidxN.2.sublist (List.sublist_append_left ..)
  have hidxSols : (sols.map (·.idx.toNat)).Nodup := hidxN.2.sublist (List.sublist_append_right ..)
  have da0 : Acc E.pid dexKey d j.acct :=
    ⟨en.od, own, en.sd, size, en.dmagic, magic, linked⟩
  obtain ⟨cA, dA, fA, stA, cdbA, hdA, hfA, daA, rdA, rhA, hbsA, rsibA, rmkA, rslotA, rfrA⟩ :=
    probeBankrupt_seq_with_mkts E bs en.cdb hndBs en.hd hj da0 hidxBs
      (fun b hbM =>
        let ⟨h1, h2, h3, _⟩ := hb b hbM
        ⟨h1, h2, h3⟩)
  have hMktDisj : ∀ s ∈ sols, s.mkt ≠ dexKey ∧ s.mkt ≠ j.key ∧ s.mkt ∉ bs.map Pb.mkt := by
    intro s hsM
    have hm := List.mem_map_of_mem (f := RefreshSol.mkt) hsM
    have t1 := List.nodup_cons.mp hndBsSols
    have t2 := List.nodup_cons.mp t1.2
    exact ⟨fun e => t1.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ hm))),
      fun e => t2.1 (List.mem_append_right _ (e ▸ hm)),
      fun e => (List.nodup_append.mp t2.2).2.2 _ e _ hm rfl⟩
  have hSolsDisj : ∀ s ∈ sols, s.idx.toNat ∉ bs.map (·.idx.toNat) := fun s hs hmem =>
    (List.nodup_append.mp hidxN.2).2.2 _ hmem _ (List.mem_map_of_mem hs) rfl
  have hActA : ∀ k < 8, (portfolioLayout.readSlotBytes fA.data k).active =
      (portfolioLayout.readSlotBytes j.acct.data k).active ∧
      (portfolioLayout.readSlotBytes fA.data k).marketId =
      (portfolioLayout.readSlotBytes j.acct.data k).marketId := by
    intro k hk
    by_cases hex : ∃ b ∈ bs, b.idx.toNat = k
    · obtain ⟨b, hbM, rfl⟩ := hex
      exact ⟨(congrArg Leg.active (hbsA b hbM)).trans (stampL_fields _ _).1,
        (congrArg Leg.marketId (hbsA b hbM)).trans (stampL_fields _ _).2⟩
    · rw [rsibA k hk (fun b hbM e => hex ⟨b, hbM, e⟩)]
      exact ⟨rfl, rfl⟩
  have hSolFitA : SolAllFit E.pid dexKey cA fA sols (PortfolioHeader.readBytes fA.data) := by
    rw [rhA]
    exact SolAllFit.congr sols _ hsol.1 (fun s hs hlt =>
      ⟨rfrA s.mkt (hMktDisj s hs).1 (hMktDisj s hs).2.1 (hMktDisj s hs).2.2,
       rsibA s.idx.toNat hlt (fun b hbM e => hSolsDisj s hs (List.mem_map.mpr ⟨b, hbM, e⟩))⟩) hActA
  obtain ⟨c1, d1, f1, st1, cdb1, hd1, hf1, da1, rd1, rh1, hSols1, rsib1, rslot1, rfr1⟩ :=
    refresh_solvent_sequence E sols cdbA hndSols hdA hfA daA hidxSols hSolFitA
  have hFoldEq : foldSolH fA (PortfolioHeader.readBytes fA.data) sols = foldSolH j.acct j.hdr sols := by
    rw [rhA]
    exact foldSolH_congr sols _ (fun s hs =>
      rsibA s.idx.toNat (SolAllFit.lt_of_mem hsol.1 s hs)
        (fun b hbM e => hSolsDisj s hs (List.mem_map.mpr ⟨b, hbM, e⟩)))
  have rh1' : PortfolioHeader.readBytes f1.data = foldSolH j.acct j.hdr sols := rh1.trans hFoldEq
  have hm1NotInBs : mktKey ∉ bs.map Pb.mkt := fun h => by
    obtain ⟨b, hbM, hbEq⟩ := List.mem_map.mp h
    exact (hMemDiff b.mkt (hb b hbM).2.2.2).2.1 hbEq
  have hm1NotInSols : mktKey ∉ sols.map RefreshSol.mkt := fun h => by
    obtain ⟨s, hsM, hsEq⟩ := List.mem_map.mp h
    exact (hMemDiff s.mkt (hsol.2 s hsM)).2.1 hsEq
  have hm1 : c1.accts mktKey = some m :=
    ((rfr1 mktKey (fun e => hndT1.1 (e ▸ List.mem_cons_self ..))
        (fun e => hndT2.1 (e ▸ List.mem_cons_self ..)) hm1NotInSols).trans
      (rfrA mktKey (fun e => hndT1.1 (e ▸ List.mem_cons_self ..))
        (fun e => hndT2.1 (e ▸ List.mem_cons_self ..)) hm1NotInBs)).trans en.hm
  have hSlot1 : c1.slot = c.slot := rslot1.trans rslotA
  have hjDisjBs : ∀ b ∈ bs, b.idx.toNat ≠ j.idx.toNat := fun b hbM e =>
    hidxN.1 (List.mem_append_left _ (List.mem_map.mpr ⟨b, hbM, e⟩))
  have hjDisjSols : ∀ s ∈ sols, s.idx.toNat ≠ j.idx.toNat := fun s hsM e =>
    hidxN.1 (List.mem_append_right _ (List.mem_map.mpr ⟨s, hsM, e⟩))
  have hjSlot1 : portfolioLayout.readSlotBytes f1.data j.idx.toNat = j.leg := by
    rw [rsib1 j.idx.toNat idxLt hjDisjSols, rsibA j.idx.toNat idxLt hjDisjBs]
  have hTr1 : ∀ k ∈ trailing, TrailMktInfo E.pid c1 k := by
    intro k hk
    by_cases hInBs : k ∈ bs.map Pb.mkt
    · obtain ⟨b, hbM, rfl⟩ := List.mem_map.mp hInBs
      obtain ⟨m', hmA, hma', -⟩ := rmkA b hbM
      have hNotSols : b.mkt ∉ sols.map RefreshSol.mkt := fun h =>
        (List.nodup_append.mp ndRef).2.2 b.mkt (List.mem_map_of_mem hbM) b.mkt h rfl
      have hdiff := hMemDiff b.mkt hk
      have hm1' : c1.accts b.mkt = some m' := (rfr1 b.mkt hdiff.1 hdiff.2.2 hNotSols).trans hmA
      exact ⟨⟨m', hm1', hma'.own, hma'.size, hma'.magic⟩⟩
    · by_cases hInSols : k ∈ sols.map RefreshSol.mkt
      · obtain ⟨s, hsM, rfl⟩ := List.mem_map.mp hInSols
        obtain ⟨m', hm1', hma', -⟩ := hSols1 s hsM
        exact ⟨⟨m', hm1', hma'.own, hma'.size, hma'.magic⟩⟩
      · have hdiff := hMemDiff k hk
        obtain ⟨a, ha, haOwn, haSz, haMag⟩ := (hTr k hk).acct
        exact ⟨⟨a, ((rfr1 k hdiff.1 hdiff.2.2 hInSols).trans (rfrA k hdiff.1 hdiff.2.2 hInBs)).trans ha,
          haOwn, haSz, haMag⟩⟩
  have hSib1 : ∀ i : Nat, i < 8 → i ≠ j.idx.toNat →
      let li := portfolioLayout.readSlotBytes f1.data i
      li.active ≠ 0 → li.side ≠ SIDE_FLAT →
      0 < li.rawBasis.toNat ∧ SiblingFresh c1 mktKey trailing (PortfolioHeader.readBytes f1.data) li := by
    intro i hi hne
    dsimp only
    intro ha1 hs1
    by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
    · obtain ⟨b, hbM, rfl⟩ := hexB
      have hNotSols : ∀ s ∈ sols, s.idx.toNat ≠ b.idx.toNat := fun s hs e =>
        hSolsDisj s hs (List.mem_map.mpr ⟨b, hbM, e.symm⟩)
      have hSlotEq : portfolioLayout.readSlotBytes f1.data b.idx.toNat =
          { portfolioLayout.readSlotBytes j.acct.data b.idx.toNat with
            bankruptMark := 1, lastRefreshSlot := c.slot } := by
        rw [rsib1 b.idx.toNat hi hNotSols, hbsA b hbM]
      have hsf := stampL_other_fields (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat) c.slot
      have ha0 : (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat).active ≠ 0 := by
        rwa [congrArg Leg.active hSlotEq, hsf.1] at ha1
      have hs0 : (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat).side ≠ SIDE_FLAT := by
        rwa [congrArg Leg.side hSlotEq, hsf.2.1] at hs1
      have hRawPre := (hSibPre b.idx.toNat hi hne ha0 hs0).1
      have hNotSolsM : b.mkt ∉ sols.map RefreshSol.mkt := fun h =>
        (List.nodup_append.mp ndRef).2.2 b.mkt (List.mem_map_of_mem hbM) b.mkt h rfl
      obtain ⟨_, _, hpk, hMemTr⟩ := hb b hbM
      have hMktEq : (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat).market = b.mkt := hpk.target.2.2.1
      obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp hMemTr
      obtain ⟨m', hmA, _, hmRead⟩ := rmkA b hbM
      have hdiff := hMemDiff b.mkt hMemTr
      have hm1' : c1.accts b.mkt = some m' := (rfr1 b.mkt hdiff.1 hdiff.2.2 hNotSolsM).trans hmA
      refine ⟨(congrArg Leg.rawBasis hSlotEq).symm ▸ hsf.2.2.1.symm ▸ hRawPre,
        ⟨⟨⟨rIdx, hRlt⟩, ?_⟩, ?_, ?_, ?_⟩⟩
      · exact (congrArg Leg.market hSlotEq).trans (hsf.2.2.2.1.trans (hMktEq.trans hrIdxEq.symm))
      · rw [(congrArg Leg.market hSlotEq).trans (hsf.2.2.2.1.trans hMktEq)]
        exact hdiff.2.1
      · exact (congrArg Leg.lastRefreshSlot hSlotEq).trans (hsf.2.2.2.2.2.2.2.2.trans hSlot1.symm)
      · intro m'' hm''
        have hmkt' : (portfolioLayout.readSlotBytes f1.data b.idx.toNat).market = b.mkt :=
          (congrArg Leg.market hSlotEq).trans (hsf.2.2.2.1.trans hMktEq)
        rw [hmkt', hm1'] at hm''
        cases hm''
        have hbCap := hBsCap b hbM
        refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [(congrArg Leg.bankruptMark hSlotEq).trans hsf.2.2.2.2.2.2.2.1]
          decide
        · rw [hmRead]
          have hKs : TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes f1.data b.idx.toNat)
                (Market.readBytes b.macct.data) =
              TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat)
                (Market.readBytes b.macct.data) := by
            unfold TypedGeneralLiveness.kSideOf
            rw [(congrArg Leg.side hSlotEq).trans hsf.2.1]
          rw [hKs, (congrArg Leg.entryK hSlotEq).trans hsf.2.2.2.2.1]
          exact hbCap.1
        · have hLoss : lossOf (portfolioLayout.readSlotBytes f1.data b.idx.toNat) (Market.readBytes b.macct.data) =
              lossOf (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat) (Market.readBytes b.macct.data) := by
            unfold lossOf TypedGeneralLiveness.kSideOf
            rw [(congrArg Leg.rawBasis hSlotEq).trans hsf.2.2.1,
              (congrArg Leg.entryK hSlotEq).trans hsf.2.2.2.2.1,
              (congrArg Leg.side hSlotEq).trans hsf.2.1]
          rw [(congrArg Leg.posPnl hSlotEq).trans hsf.2.2.2.2.2.1,
            (congrArg Leg.lockedMm hSlotEq).trans hsf.2.2.2.2.2.2.1, hmRead, hLoss, rh1']
          exact hbCap.2
    · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
      · obtain ⟨s, hsM, rfl⟩ := hexS
        obtain ⟨m', hm1', -, hmRead', hActS, -, hMktS, hSideS, hRawS, hBkS, hSlotS, hEkS, hPoS, hCmS⟩ := hSols1 s hsM
        have hNotBs : ∀ b ∈ bs, b.idx.toNat ≠ s.idx.toNat := fun b hbM e => hexB ⟨b, hbM, e⟩
        have hPreS : portfolioLayout.readSlotBytes fA.data s.idx.toNat =
            portfolioLayout.readSlotBytes j.acct.data s.idx.toNat := rsibA s.idx.toNat hi hNotBs
        rw [hPreS] at hmRead' hActS hMktS hSideS hRawS hEkS hCmS
        rw [rslotA] at hSlotS hPoS
        have hSfit := hSolFits s hsM
        have hmTr := hsol.2 s hsM
        obtain ⟨rIdx, hRlt, hrIdxEq⟩ := List.mem_iff_getElem.mp hmTr
        have hdiff := hMemDiff s.mkt hmTr
        have hmMkt0 := SolAllFit.hm_mkt_of_mem hsol.1 s hsM
        have hRawPos0 : 0 < (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat).rawBasis.toNat :=
          (hSibPre s.idx.toNat hi hne (hActS ▸ ha1) (hSideS ▸ hs1)).1
        refine ⟨by
            rw [hRawS]
            exact hRawPos0,
          ⟨⟨⟨rIdx, hRlt⟩, by
            rw [hMktS, hmMkt0.2, hrIdxEq]⟩, by
            rw [hMktS, hmMkt0.2]
            exact hdiff.2.1,
            hSlotS.trans hSlot1.symm, fun m'' hm'' => ?_⟩⟩
        rw [hMktS, hmMkt0.2, hm1'] at hm''
        have hmEq : m' = m'' := Option.some.inj hm''
        rw [hmEq] at hmRead'
        have hMpr := with_totalPosPnl_preserved (Market.readBytes s.macct.data)
          ((Market.readBytes s.macct.data).totalPosPnl +
            winGain (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat) (Market.readBytes s.macct.data))
        have hkEq : TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes f1.data s.idx.toNat)
              (Market.readBytes m''.data) =
            TypedGeneralLiveness.kSideOf (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat)
              (Market.readBytes s.macct.data) := by
          unfold TypedGeneralLiveness.kSideOf
          rw [hSideS, hmRead', hMpr.2.1, hMpr.2.2.1]
        have heffEq : effNat (portfolioLayout.readSlotBytes f1.data s.idx.toNat) (Market.readBytes m''.data) =
            effNat (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat) (Market.readBytes s.macct.data) := by
          unfold effNat
          rw [hRawS, hSideS, hmRead', hMpr.2.2.2.1, hMpr.2.2.2.2.1, hMpr.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.1]
        have hNmEq : newMarginNat (portfolioLayout.readSlotBytes f1.data s.idx.toNat) (Market.readBytes m''.data)
              (Market.readBytes m''.data).mmBps =
            newMarginNat (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat) (Market.readBytes s.macct.data)
              (Market.readBytes s.macct.data).mmBps := by
          unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat
          rw [heffEq, hRawS, hSideS, hmRead', hMpr.2.2.2.1, hMpr.2.2.2.2.1,
            hMpr.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.2]
        refine Or.inl ⟨hBkS, hEkS.trans hkEq.symm, ?_, hCmS.trans hNmEq.symm, ?_, ?_⟩
        · by_cases hOr : (Market.readBytes s.macct.data).lastOracleSlot = c.slot
          · right
            rw [hPoS, hOr]
            simp
          · left
            rw [hSlot1, hmRead', hMpr.1]
            exact hOr
        · rw [heffEq, hmRead', hMpr.2.2.2.2.2.2.2.1]
          exact hSfit.1
        · rw [heffEq, hSideS, hmRead', hMpr.2.2.2.1, hMpr.2.2.2.2.1, hMpr.2.2.2.2.2.1,
            hMpr.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.2]
          exact hSfit.2
      · have hNotBs : ∀ b ∈ bs, b.idx.toNat ≠ i := fun b hbM e => hexB ⟨b, hbM, e⟩
        have hNotSols : ∀ s ∈ sols, s.idx.toNat ≠ i := fun s hsM e => hexS ⟨s, hsM, e⟩
        have hUnch : portfolioLayout.readSlotBytes f1.data i = portfolioLayout.readSlotBytes j.acct.data i := by
          rw [rsib1 i hi hNotSols, rsibA i hi hNotBs]
        rw [hUnch] at ha1 hs1 ⊢
        obtain ⟨hRp, hSf0Or⟩ := hSibPre i hi hne ha1 hs1
        have hSf0 : SiblingFresh c mktKey trailing (foldSolH j.acct j.hdr sols)
            (portfolioLayout.readSlotBytes j.acct.data i) := by
          rcases hSf0Or with h | h | h
          · exact absurd h hexB
          · exact absurd h hexS
          · exact h
        refine ⟨hRp, ⟨hSf0.idxTr, hSf0.neMkt, hSf0.stamped.trans hSlot1.symm, fun m'' hm'' => ?_⟩⟩
        obtain ⟨rIdx, hRlt⟩ := hSf0.idxTr
        have hMemT : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ trailing := by
          rw [hRlt]
          exact List.getElem_mem rIdx.isLt
        have hdiff := hMemDiff _ hMemT
        by_cases hInBsM : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ bs.map Pb.mkt
        · obtain ⟨b, hbM, hbMk⟩ := List.mem_map.mp hInBsM
          obtain ⟨m', hmA, _, hmRead⟩ := rmkA b hbM
          have hNotSolsM : b.mkt ∉ sols.map RefreshSol.mkt := fun h =>
            (List.nodup_append.mp ndRef).2.2 b.mkt (List.mem_map_of_mem hbM) b.mkt h rfl
          rw [← hbMk] at hdiff
          have hm1' : c1.accts b.mkt = some m' := (rfr1 b.mkt hdiff.1 hdiff.2.2 hNotSolsM).trans hmA
          rw [← hbMk, hm1'] at hm''
          cases hm''
          have hKind0 := hSf0.kind b.macct (by
            rw [← hbMk]
            exact (hb b hbM).1)
          rw [hmRead, hSlot1, rh1']
          exact hKind0
        · by_cases hInSolsM : (portfolioLayout.readSlotBytes j.acct.data i).market ∈ sols.map RefreshSol.mkt
          · obtain ⟨s, hsM, hsMk⟩ := List.mem_map.mp hInSolsM
            obtain ⟨m', hm1', -, hmRead', _⟩ := hSols1 s hsM
            rw [← hsMk, hm1'] at hm''
            cases hm''
            have hPreS' : portfolioLayout.readSlotBytes fA.data s.idx.toNat =
                portfolioLayout.readSlotBytes j.acct.data s.idx.toNat :=
              rsibA s.idx.toNat (SolAllFit.lt_of_mem hsol.1 s hsM) fun b hbM e =>
                hSolsDisj s hsM (List.mem_map.mpr ⟨b, hbM, e⟩)
            rw [hPreS'] at hmRead'
            have hmMkt0 := SolAllFit.hm_mkt_of_mem hsol.1 s hsM
            have hKind0 := hSf0.kind s.macct (by
              rw [← hsMk]
              exact hmMkt0.1)
            have hMpr := with_totalPosPnl_preserved (Market.readBytes s.macct.data)
              ((Market.readBytes s.macct.data).totalPosPnl +
                winGain (portfolioLayout.readSlotBytes j.acct.data s.idx.toNat) (Market.readBytes s.macct.data))
            rw [rh1']
            rcases hKind0 with ⟨hbk, hK, hOrac, hCm, hE1, hDm⟩ | ⟨hbk, hLt, hAv⟩
            · refine Or.inl ⟨hbk, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hmRead']
                unfold TypedGeneralLiveness.kSideOf
                rw [hMpr.2.1, hMpr.2.2.1]
                exact hK
              · rcases hOrac with hNe | hPo
                · exact Or.inl (by
                    rw [hSlot1, hmRead', hMpr.1]
                    exact hNe)
                · exact Or.inr hPo
              · rw [hmRead']
                unfold newMarginNat marginAdlFloorNat adlDustNat marginReqNat effNat
                rw [hMpr.2.2.2.1, hMpr.2.2.2.2.1, hMpr.2.2.2.2.2.1,
                  hMpr.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.2]
                exact hCm
              · rw [hmRead']
                unfold effNat
                rw [hMpr.2.2.2.1, hMpr.2.2.2.2.1, hMpr.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.1,
                  hMpr.2.2.2.2.2.2.2.1]
                exact hE1
              · rw [hmRead']
                unfold marginReqNat adlDustNat effNat
                rw [hMpr.2.2.2.1, hMpr.2.2.2.2.1, hMpr.2.2.2.2.2.1,
                  hMpr.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.1, hMpr.2.2.2.2.2.2.2.2]
                exact hDm
            · refine Or.inr ⟨hbk, ?_, ?_⟩
              · rw [hmRead']
                unfold TypedGeneralLiveness.kSideOf
                rw [hMpr.2.1, hMpr.2.2.1]
                exact hLt
              · rw [hmRead']
                unfold lossOf TypedGeneralLiveness.kSideOf
                rw [hMpr.2.1, hMpr.2.2.1]
                exact hAv
          · have hcSame : c1.accts (portfolioLayout.readSlotBytes j.acct.data i).market =
                c.accts (portfolioLayout.readSlotBytes j.acct.data i).market :=
              (rfr1 _ hdiff.1 hdiff.2.2 hInSolsM).trans (rfrA _ hdiff.1 hdiff.2.2 hInBsM)
            rw [hcSame] at hm''
            rw [rh1']
            rcases hSf0.kind m'' hm'' with ⟨hbk, hK, hOrac, hCm, hE1, hDm⟩ | ⟨hbk, hLt, hAv⟩
            · refine Or.inl ⟨hbk, hK, ?_, hCm, hE1, hDm⟩
              rcases hOrac with hNe | hPo
              · exact Or.inl (by
                  rw [hSlot1]
                  exact hNe)
              · exact Or.inr hPo
            · exact Or.inr ⟨hbk, hLt, hAv⟩
  have en1 : WdEnv E.pid dexKey mktKey c1 d1 m :=
    ⟨cdb1, hd1, hm1, da1.dOwn, en.om, da1.dSize, en.sm, da1.dMagic, en.mmagic, en.mdex, en.winddown⟩
  have hSameD1 : Dex.readBytes d1.data = Dex.readBytes d.data := rd1.trans rdA
  rcases hPostBounds with ⟨pb1, pb2, pb3, pb4, pb5, pb6, pb7, pb8, pb9, pb10, pb11, pb12, pb13,
    pb14, pb15, pb16, pb17, pb18, pb19, pb20⟩
  have hj1Leg : ({ key := j.key, acct := f1, idx := j.idx } : Jb).leg = j.leg := hjSlot1
  have hj1Hdr : ({ key := j.key, acct := f1, idx := j.idx } : Jb).hdr = foldSolH j.acct j.hdr sols := rh1'
  have hj1 : LosingOk E.pid dexKey mktKey c1 (Dex.readBytes d1.data) (Market.readBytes m.data)
      ⟨j.key, f1, j.idx⟩ trailing := by
    refine ⟨da1.fOwn, da1.fSize, da1.fMagic, da1.fDex, idxLt, fun i hi => ?_, ?_, trLen, hTr1, hSib1,
      by
        rw [hj1Leg]
        exact pb1, by
        rw [hj1Leg, hj1Hdr]
        exact pb2, by
        rw [hj1Leg]
        exact pb3, pb4,
      by
        rw [hj1Leg]
        exact pb5, by
        rw [hj1Leg, hj1Hdr]
        exact pb6, by
        rw [hj1Hdr]
        exact pb7,
      ⟨by
          rw [hj1Leg]
          exact pb8.1, by
          rw [hj1Leg, hj1Hdr, hSameD1]
          exact pb8.2⟩,
      by
        rw [hj1Leg, hj1Hdr, hSameD1]
        exact pb9,
      by
        rw [hj1Leg, hj1Hdr]
        exact pb10,
      by
        rw [hj1Leg, hj1Hdr, hSameD1]
        exact pb11,
      by
        rw [hj1Leg, hj1Hdr]
        exact pb12,
      by
        rw [hj1Leg, hj1Hdr, hSameD1]
        exact pb13,
      ⟨by
          rw [hj1Leg]
          exact pb14, by
          rw [hj1Leg]
          exact pb15, by
          rw [hj1Leg]
          exact pb16,
       by
         rw [hj1Leg]
         exact pb17, by
         rw [hj1Leg]
         exact pb18, by
         rw [hj1Leg, hj1Hdr]
         exact pb19,
       by
         rw [hj1Leg, hj1Hdr]
         exact pb20⟩⟩
    · by_cases hexB : ∃ b ∈ bs, b.idx.toNat = i
      · obtain ⟨b, hbM, rfl⟩ := hexB
        have hltB : b.idx.toNat < 8 := Nat.lt_trans hi idxLt
        have hNotS : ∀ s ∈ sols, s.idx.toNat ≠ b.idx.toNat := fun s hs e =>
          hSolsDisj s hs (List.mem_map.mpr ⟨b, hbM, e.symm⟩)
        have hSlotEq : portfolioLayout.readSlotBytes f1.data b.idx.toNat =
            { portfolioLayout.readSlotBytes j.acct.data b.idx.toNat with
              bankruptMark := 1, lastRefreshSlot := c.slot } := by
          rw [rsib1 b.idx.toNat hltB hNotS, hbsA b hbM]
        have hsf := stampL_fields (portfolioLayout.readSlotBytes j.acct.data b.idx.toNat) c.slot
        rw [(congrArg Leg.active hSlotEq).trans hsf.1, (congrArg Leg.marketId hSlotEq).trans hsf.2]
        exact first b.idx.toNat hi
      · by_cases hexS : ∃ s ∈ sols, s.idx.toNat = i
        · obtain ⟨s, hsM, rfl⟩ := hexS
          have hltS : s.idx.toNat < 8 := Nat.lt_trans hi idxLt
          obtain ⟨-, -, -, -, hActS, hMidS, -⟩ := hSols1 s hsM
          have hNotB : ∀ b ∈ bs, b.idx.toNat ≠ s.idx.toNat := fun b hbM e => hexB ⟨b, hbM, e⟩
          rw [congrArg Leg.active (rsibA s.idx.toNat hltS hNotB)] at hActS
          rw [congrArg Leg.marketId (rsibA s.idx.toNat hltS hNotB)] at hMidS
          rw [hActS, hMidS]
          exact first s.idx.toNat hi
        · have hltI : i < 8 := Nat.lt_trans hi idxLt
          rw [rsib1 i hltI (fun s hs e => hexS ⟨s, hs, e⟩),
            rsibA i hltI (fun b hb e => hexB ⟨b, hb, e⟩)]
          exact first i hi
    · rw [hj1Leg]
      exact target
  obtain ⟨c2, d2, m2, st2, en2, rd2, rm2, ⟨f2, hf2, of2, sf2, rh2, rl2, _⟩, rslot2, fr2⟩ :=
    clear_losing_step E ⟨j.key, f1, j.idx⟩ trailing en1 ndTrail hf1 hj1
  refine ⟨c1, c2, d2, m2, ⟨stepsN_append E IxOp.refreshLeg bs.length sols.length c cA c1 stA.1 st1.1,
    exactTxs_append E _ _ c cA c1 stA.2 st1.2⟩, st2, en2,
    ?_, ?_, ⟨f2, hf2, of2, sf2.trans (da1.fSize.trans size.symm), ?_, ?_⟩,
    rslot2.trans hSlot1, fun k h1 h2 h3 h4 h5 => ?_⟩
  · rw [rd2, hSameD1, ← hj1Leg, ← hj1Hdr]
  · rw [rm2, ← hj1Leg, ← hj1Hdr]
  · rw [rh2, ← hj1Leg, ← hj1Hdr]
  · exact rl2
  · exact (fr2 k h1 h2 h3).trans ((rfr1 k h1 h3 h5).trans (rfrA k h1 h3 h4))

end Percolator.Verify.TypedWindDownLosingLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWindDownLosingLeg."
