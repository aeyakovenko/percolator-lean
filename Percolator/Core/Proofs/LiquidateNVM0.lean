import Percolator.Core.Proofs.LiquidateNVBase

/-!
# Percolator.Core.Proofs.LiquidateNVM0

Mode-0 bankruptcy liquidation concrete non-vacuity witnesses (`LiquidateRequiresUnderMarginAndFreshNV`
and `LiquidateBankruptSolvencyAndAdlBoundNV`) over REAL compiled `Percolator.Core.dispatch`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit)

private theorem m0_settle_fwd {d m p : Ptr} (pf : PFrame d m p) {s0 s : SvmState}
    {D0 : Dex} {M0 : Market} {H0 : PortfolioHeader} {L0 : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D0 M0 H0 L0) (hRoom : StackRoom s 128)
    (hD : D0.totalCapital = 200_000 ∧ D0.totalResidual = 0 ∧ D0.totalBuffer = 1_000_000)
    (hM : M0.status = STATUS_ACTIVE ∧ M0.markPrice = 1_000_000 ∧ M0.lastOracleSlot = 1 ∧
      M0.imBps = 5000 ∧ M0.mmBps = 2800 ∧ M0.minMm = 100 ∧
      M0.oiLong = 2_000_000 ∧ M0.rawBasisLong = 2_000_000 ∧ M0.kLong = 0 ∧
      M0.buffer = 1_000_000 ∧ M0.cumBadDebtPaid = 0 ∧ M0.insFronted = 0 ∧ M0.realizedPool = 0)
    (hH : H0.capital = 0 ∧ H0.totalLockedMm = 200_000 ∧ H0.totalMm = 280_000 ∧ H0.totalIm = 500_000)
    (hL : L0.active = 1 ∧ L0.side = SIDE_LONG ∧ L0.rawBasis = 1_000_000 ∧
      L0.entryK = 10_000_000_000 ∧ L0.posPnl = 0 ∧ L0.cachedMm = 280_000 ∧
      L0.cachedIm = 500_000 ∧ L0.lockedMm = 200_000) :
    ∃ t,
      settleAndRefreshLeg d m p 0 1 true s = .ok 800_000 t ∧
      StackStep s t 64 ∧
      Ctx s0 t d m p (legPtrAt p 0)
        { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
        { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
        { H0 with capital := 0, totalLockedMm := 0, totalMm := 280_000, totalIm := 500_000 }
        { L0 with
            entryK := 0, posPnl := 0, lockedMm := 0, cachedMm := 280_000, cachedIm := 500_000,
            lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 } := by
  obtain ⟨hDCap, hDRes, hDBuf⟩ := hD
  obtain ⟨hMSt, hMMark, hMLast, hMIm, hMMm, hMMin, hMOiL, hMRawL, hMKL, hMBuf, hMBad, hMFr, hMRP⟩ := hM
  obtain ⟨hHCap, hHLk, hHMm, hHIm⟩ := hH
  obtain ⟨hLAct, hLSide, hLRaw, hLEntK, hLPnl, hLCmm, hLCim, hLLk⟩ := hL
  have f := pf.leg (i := 0) (by decide)
  have hMd : ∃ s1, mulDiv64CeilSat 1_000_000 (10_000_000_000 - 0) (POS_SCALE * K_SCALE) s =
      .ok 1_000_000 s1 ∧ StackStep s s1 8 ∧ MemStackOr s s1 (fun _ => False) := by
    unfold mulDiv64CeilSat
    rw [ite_eq_right (by decide)]
    obtain ⟨q, s1, hRun, hqNat, _, hSt1, hMem1, _⟩ :=
      mulDiv64_succeeds_full 1_000_000 (10_000_000_000 - 0) (POS_SCALE * K_SCALE) s
        (by decide) (by decide) ⟨Nat.le_trans (by decide) hRoom.1, hRoom.2⟩
    have hqEq : q = 1_000_000 := UInt64.toNat_inj.mp (hqNat.trans (by decide))
    subst hqEq
    rw [bind_ok_nv hRun, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    exact ⟨s1, rfl, hSt1, memStackOr_false_of_stack hMem1⟩
  obtain ⟨s1, hLossOk, hSt1, hMem1⟩ := hMd
  have c1 : Ctx s0 s1 d m p (legPtrAt p 0) D0 M0 H0 L0 := c.stackOnly f hMem1
  have hSp1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt1.2 hRoom.2
  have hRoom1 : StackRoom s1 40 := ⟨(by
        have := hRoom.1
        have := hSt1.1
        omega), hSp1⟩
  have hFwl : ∃ s2, settleFirewallLoss d m p (legPtrAt p 0) 0 1_000_000 true s1 =
      .ok (0, 800_000) s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p (legPtrAt p 0)
        { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
        { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
        { H0 with totalLockedMm := 0 }
        { L0 with lockedMm := 0 } := by
    unfold settleFirewallLoss
    have hGetCap : PortfolioHeader.get_capital p s1 = .ok 0 s1 := by
      change SvmStep.ok (PortfolioHeader.read s1 p).capital s1 = _
      rw [c1.rh, hHCap]
    have hGetLk : Leg.get_lockedMm (legPtrAt p 0) s1 = .ok 200_000 s1 := by
      change SvmStep.ok (Leg.read s1 (legPtrAt p 0)).lockedMm s1 = _
      rw [c1.rl, hLLk]
    have hSetLk : ∃ t1, Leg.set_lockedMm (legPtrAt p 0) (200_000 - 200_000) s1 = .ok () t1 ∧
        t1.stackSp = s1.stackSp ∧ Ctx s0 t1 d m p (legPtrAt p 0) D0 M0 H0 { L0 with lockedMm := 0 } := by
      have hRa := Leg.read_after_set_lockedMm (legPtrAt p 0) 0 s1 _ f.vl rfl
      exact ⟨_, rfl, rfl, c1.wL f (by decide) (by decide) (hRa.1.trans (by rw [c1.rl])) hRa.2⟩
    obtain ⟨t1, hSetLkOk, hSpT1, cT1⟩ := hSetLk
    have hSubTotLk : ∃ t2, (PortfolioHeader.sub_totalLockedMm p 200_000) t1 = .ok 0 t2 ∧
        t2.stackSp = s1.stackSp ∧
        Ctx s0 t2 d m p (legPtrAt p 0) D0 M0 { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
      have hR : t1.readU64 (p + PortfolioHeader.totalLockedMmOff) = 200_000 :=
        (congrArg PortfolioHeader.totalLockedMm cT1.rh).trans hHLk
      have hOk : (PortfolioHeader.sub_totalLockedMm p 200_000) t1 =
          .ok 0 (t1.writeU64 (p + PortfolioHeader.totalLockedMmOff) 0) :=
        subU64At_exact hR (by decide)
      have hRa := PortfolioHeader.read_after_set_totalLockedMm p 0 t1 _ f.vp rfl
      exact ⟨_, hOk, hSpT1, cT1.wH f (by decide) (by decide) (hRa.1.trans (by rw [cT1.rh])) hRa.2⟩
    obtain ⟨t2, hSubTotLkOk, hSpT2, cT2⟩ := hSubTotLk
    have hWo : ∃ t3, writeOffShortfall d m 800_000 true t2 = .ok 800_000 t3 ∧
        t3.stackSp = s1.stackSp ∧
        Ctx s0 t3 d m p (legPtrAt p 0)
          { D0 with totalBuffer := 200_000, totalResidual := 800_000 }
          { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 800_000 }
          { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
      unfold writeOffShortfall
      have hGetBuf : Market.get_buffer m t2 = .ok 1_000_000 t2 := by
        change SvmStep.ok (Market.read t2 m).buffer t2 = _
        rw [cT2.rm, hMBuf]
      have hSubBuf : ∃ u1, (Market.sub_buffer m 800_000) t2 = .ok 200_000 u1 ∧ u1.stackSp = s1.stackSp ∧
          Ctx s0 u1 d m p (legPtrAt p 0) D0 { M0 with buffer := 200_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        have hR : t2.readU64 (m + Market.bufferOff) = 1_000_000 :=
          (congrArg Market.buffer cT2.rm).trans hMBuf
        have hOk : (Market.sub_buffer m 800_000) t2 = .ok 200_000 (t2.writeU64 (m + Market.bufferOff) 200_000) :=
          subU64At_exact hR (by decide)
        have hRa := Market.read_after_set_buffer m 200_000 t2 _ f.vm rfl
        exact ⟨_, hOk, hSpT2, cT2.wM f (by decide) (by decide) (hRa.1.trans (by rw [cT2.rm])) hRa.2⟩
      obtain ⟨u1, hSubBufOk, hSpU1, cU1⟩ := hSubBuf
      have hSubDBuf : ∃ u2, (Dex.sub_totalBuffer d 800_000) u1 = .ok 200_000 u2 ∧ u2.stackSp = s1.stackSp ∧
          Ctx s0 u2 d m p (legPtrAt p 0) { D0 with totalBuffer := 200_000 } { M0 with buffer := 200_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        have hR : u1.readU64 (d + Dex.totalBufferOff) = 1_000_000 :=
          (congrArg Dex.totalBuffer cU1.rd).trans hDBuf
        have hOk : (Dex.sub_totalBuffer d 800_000) u1 = .ok 200_000 (u1.writeU64 (d + Dex.totalBufferOff) 200_000) :=
          subU64At_exact hR (by decide)
        have hRa := Dex.read_after_set_totalBuffer d 200_000 u1 _ f.vd rfl
        exact ⟨_, hOk, hSpU1, cU1.wD f (by decide) (by decide) (hRa.1.trans (by rw [cU1.rd])) hRa.2⟩
      obtain ⟨u2, hSubDBufOk, hSpU2, cU2⟩ := hSubDBuf
      have hGetBad : Market.get_cumBadDebtPaid m u2 = .ok 0 u2 := by
        change SvmStep.ok (Market.read u2 m).cumBadDebtPaid u2 = _
        rw [cU2.rm, hMBad]
      have hSetBad : ∃ u3, Market.set_cumBadDebtPaid m (0 + 800_000) u2 = .ok () u3 ∧ u3.stackSp = s1.stackSp ∧
          Ctx s0 u3 d m p (legPtrAt p 0) { D0 with totalBuffer := 200_000 }
            { M0 with buffer := 200_000, cumBadDebtPaid := 800_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        have hRa := Market.read_after_set_cumBadDebtPaid m 800_000 u2 _ f.vm rfl
        exact ⟨_, rfl, hSpU2, cU2.wM f (by decide) (by decide) (hRa.1.trans (by rw [cU2.rm])) hRa.2⟩
      obtain ⟨u3, hSetBadOk, hSpU3, cU3⟩ := hSetBad
      have hCred : ∃ u5, creditMarketFromLoser d m 800_000 u3 = .ok () u5 ∧ u5.stackSp = s1.stackSp ∧
          Ctx s0 u5 d m p (legPtrAt p 0)
            { D0 with totalBuffer := 200_000, totalResidual := 800_000 }
            { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 800_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        unfold creditMarketFromLoser
        have hGetFr : Market.get_insFronted m u3 = .ok 0 u3 := by
          change SvmStep.ok (Market.read u3 m).insFronted u3 = _
          rw [cU3.rm, hMFr]
        have hAddRP : ∃ u4, (Market.add_realizedPool m 800_000) u3 = .ok 800_000 u4 ∧ u4.stackSp = s1.stackSp ∧
            Ctx s0 u4 d m p (legPtrAt p 0) { D0 with totalBuffer := 200_000 }
              { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 800_000 }
              { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
          have hR : u3.readU64 (m + Market.realizedPoolOff) = 0 :=
            (congrArg Market.realizedPool cU3.rm).trans hMRP
          have hOk : (Market.add_realizedPool m 800_000) u3 =
              .ok 800_000 (u3.writeU64 (m + Market.realizedPoolOff) 800_000) := by
            unfold Market.add_realizedPool
            exact addU64AtErr_exact hR (by decide) rfl
          have hRa := Market.read_after_set_realizedPool m 800_000 u3 _ f.vm rfl
          exact ⟨_, hOk, hSpU3, cU3.wM f (by decide) (by decide) (hRa.1.trans (by rw [cU3.rm])) hRa.2⟩
        obtain ⟨u4, hAddRPOk, hSpU4, cU4⟩ := hAddRP
        have hAddDR : ∃ u5, (Dex.add_totalResidual d 800_000) u4 = .ok 800_000 u5 ∧ u5.stackSp = s1.stackSp ∧
            Ctx s0 u5 d m p (legPtrAt p 0) { D0 with totalBuffer := 200_000, totalResidual := 800_000 }
              { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 800_000 }
              { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
          have hR : u4.readU64 (d + Dex.totalResidualOff) = 0 :=
            (congrArg Dex.totalResidual cU4.rd).trans hDRes
          have hOk : (Dex.add_totalResidual d 800_000) u4 =
              .ok 800_000 (u4.writeU64 (d + Dex.totalResidualOff) 800_000) := by
            unfold Dex.add_totalResidual
            exact addU64AtErr_exact hR (by decide) rfl
          have hRa := Dex.read_after_set_totalResidual d 800_000 u4 _ f.vd rfl
          exact ⟨_, hOk, hSpU4, cU4.wD f (by decide) (by decide) (hRa.1.trans (by rw [cU4.rd])) hRa.2⟩
        obtain ⟨u5, hAddDROk, hSpU5, cU5⟩ := hAddDR
        rw [bind_ok_nv hGetFr, ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_left (by decide), ite_eq_right (by decide : ¬ ((800_000 : UInt64) < 0)),
          UInt64.sub_zero, bind_ok_nv hAddRPOk, bind_ok_nv hAddDROk]
        exact ⟨u5, rfl, hSpU5, cU5⟩
      obtain ⟨u5, hCredOk, hSpU5, cU5⟩ := hCred
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok_nv hGetBuf, ite_eq_left (by decide),
        ite_eq_left (by decide : (800_000 : UInt64) < 1_000_000),
        bind_ok_nv hSubBufOk, bind_ok_nv hSubDBufOk,
        bind_ok_nv hGetBad, bind_ok_nv hSetBadOk, bind_ok_nv hCredOk]
      exact ⟨u5, rfl, hSpU5, cU5⟩
    obtain ⟨t3, hWoOk, hSpT3, cT3⟩ := hWo
    have hSubCap : ∃ t4, (Dex.sub_totalCapital d 200_000) t3 = .ok 0 t4 ∧ t4.stackSp = s1.stackSp ∧
        Ctx s0 t4 d m p (legPtrAt p 0)
          { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 800_000 }
          { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 800_000 }
          { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
      have hR : t3.readU64 (d + Dex.totalCapitalOff) = 200_000 :=
        (congrArg Dex.totalCapital cT3.rd).trans hDCap
      have hOk : (Dex.sub_totalCapital d 200_000) t3 = .ok 0 (t3.writeU64 (d + Dex.totalCapitalOff) 0) :=
        subU64At_exact hR (by decide)
      have hRa := Dex.read_after_set_totalCapital d 0 t3 _ f.vd rfl
      exact ⟨_, hOk, hSpT3, cT3.wD f (by decide) (by decide) (hRa.1.trans (by rw [cT3.rd])) hRa.2⟩
    obtain ⟨t4, hSubCapOk, hSpT4, cT4⟩ := hSubCap
    have hCred2 : ∃ t6, creditMarketFromLoser d m 200_000 t4 = .ok () t6 ∧ t6.stackSp = s1.stackSp ∧
        Ctx s0 t6 d m p (legPtrAt p 0)
          { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
          { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
          { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
      unfold creditMarketFromLoser
      have hGetFr : Market.get_insFronted m t4 = .ok 0 t4 := by
        change SvmStep.ok (Market.read t4 m).insFronted t4 = _
        rw [cT4.rm, hMFr]
      have hAddRP : ∃ t5, (Market.add_realizedPool m 200_000) t4 = .ok 1_000_000 t5 ∧ t5.stackSp = s1.stackSp ∧
          Ctx s0 t5 d m p (legPtrAt p 0)
            { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 800_000 }
            { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        have hR : t4.readU64 (m + Market.realizedPoolOff) = 800_000 :=
          congrArg Market.realizedPool cT4.rm
        have hOk : (Market.add_realizedPool m 200_000) t4 =
            .ok 1_000_000 (t4.writeU64 (m + Market.realizedPoolOff) 1_000_000) := by
          unfold Market.add_realizedPool
          exact addU64AtErr_exact hR (by decide) rfl
        have hRa := Market.read_after_set_realizedPool m 1_000_000 t4 _ f.vm rfl
        exact ⟨_, hOk, hSpT4, cT4.wM f (by decide) (by decide) (hRa.1.trans (by rw [cT4.rm])) hRa.2⟩
      obtain ⟨t5, hAddRPOk, hSpT5, cT5⟩ := hAddRP
      have hAddDR : ∃ t6, (Dex.add_totalResidual d 200_000) t5 = .ok 1_000_000 t6 ∧ t6.stackSp = s1.stackSp ∧
          Ctx s0 t6 d m p (legPtrAt p 0)
            { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
            { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
            { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0 } := by
        have hR : t5.readU64 (d + Dex.totalResidualOff) = 800_000 :=
          congrArg Dex.totalResidual cT5.rd
        have hOk : (Dex.add_totalResidual d 200_000) t5 =
            .ok 1_000_000 (t5.writeU64 (d + Dex.totalResidualOff) 1_000_000) := by
          unfold Dex.add_totalResidual
          exact addU64AtErr_exact hR (by decide) rfl
        have hRa := Dex.read_after_set_totalResidual d 1_000_000 t5 _ f.vd rfl
        exact ⟨_, hOk, hSpT5, cT5.wD f (by decide) (by decide) (hRa.1.trans (by rw [cT5.rd])) hRa.2⟩
      obtain ⟨t6, hAddDROk, hSpT6, cT6⟩ := hAddDR
      rw [bind_ok_nv hGetFr, ite_eq_right (by decide)]
      dsimp only
      rw [ite_eq_left (by decide), ite_eq_right (by decide : ¬ ((200_000 : UInt64) < 0)),
        UInt64.sub_zero, bind_ok_nv hAddRPOk, bind_ok_nv hAddDROk]
      exact ⟨t6, rfl, hSpT6, cT6⟩
    obtain ⟨t6, hCred2Ok, hSpT6, cT6⟩ := hCred2
    rw [ite_eq_right (by decide)]
    dsimp only
    rw [bind_ok_nv hGetCap, ite_eq_right (by decide),
      bind_ok_nv hGetLk, ite_eq_left (by decide)]
    simp only [show ¬ ((1_000_000 : UInt64) < 0) from by decide,
      show ((1_000_000 : UInt64) - 0) = 1_000_000 from rfl,
      show ¬ ((1_000_000 : UInt64) < 200_000) from by decide,
      show ((1_000_000 : UInt64) - 200_000) = 800_000 from by decide,
      show ((0 : UInt64) + 200_000) = 200_000 from by decide, ↓reduceIte]
    rw [bind_ok_nv hSetLkOk, bind_ok_nv hSubTotLkOk,
      bind_ok_nv hWoOk, ite_eq_left (by decide), bind_ok_nv hSubCapOk, bind_ok_nv hCred2Ok]
    exact ⟨t6, rfl, hSpT6, cT6⟩
  obtain ⟨s2, hFwlOk, hSp2, c2⟩ := hFwl
  have hGetSt2 : Market.get_status m s2 = .ok STATUS_ACTIVE s2 := by
    change SvmStep.ok (Market.read s2 m).status s2 = _
    rw [c2.rm, hMSt]
  have hGetBuf2 : Market.get_buffer m s2 = .ok 200_000 s2 := by
    change SvmStep.ok (Market.read s2 m).buffer s2 = _
    rw [c2.rm]
  have hSetEntK : ∃ s3, Leg.set_entryK (legPtrAt p 0) 0 s2 = .ok () s3 ∧ s3.stackSp = s1.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p 0)
        { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
        { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
        { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0, entryK := 0 } := by
    have hRa := Leg.read_after_set_entryK (legPtrAt p 0) 0 s2 _ f.vl rfl
    exact ⟨_, rfl, hSp2, c2.wL f (by decide) (by decide) (hRa.1.trans (by rw [c2.rl])) hRa.2⟩
  obtain ⟨s3, hSetEntKOk, hSp3, c3⟩ := hSetEntK
  have hSetPnl : ∃ s4, Leg.set_posPnl (legPtrAt p 0) 0 s3 = .ok () s4 ∧ s4.stackSp = s1.stackSp ∧
      Ctx s0 s4 d m p (legPtrAt p 0)
        { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
        { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
        { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0, entryK := 0, posPnl := 0 } := by
    have hRa := Leg.read_after_set_posPnl (legPtrAt p 0) 0 s3 _ f.vl rfl
    exact ⟨_, rfl, hSp3, c3.wL f (by decide) (by decide) (hRa.1.trans (by rw [c3.rl])) hRa.2⟩
  obtain ⟨s4, hSetPnlOk, hSp4, c4⟩ := hSetPnl
  have hEff4 : effNat { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 } = 1_000_000 := by
    dsimp only [effNat]
    rw [hLSide, hLRaw, hMOiL, hMRawL]
    simp only [↓reduceIte]
    decide
  have hMm4 : newMarginNat { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
      M0.mmBps = 280_000 := by
    unfold newMarginNat marginAdlFloorNat
    rw [hEff4]
    dsimp only
    rw [hLSide, hLRaw, hMOiL, hMRawL, hMMark, hMMm, hMMin]
    simp only [↓reduceIte]
    decide
  have hIm4 : newMarginNat { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
      M0.imBps = 500_000 := by
    unfold newMarginNat marginAdlFloorNat
    rw [hEff4]
    dsimp only
    rw [hLSide, hLRaw, hMOiL, hMRawL, hMMark, hMIm, hMMin]
    simp only [↓reduceIte]
    decide
  have hSyncFit4 : SyncFits { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
      { H0 with totalLockedMm := 0 } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEff4]
      dsimp only
      rw [hMMark]
      decide
    · intro b hb
      rcases hb with hEq | hEq
      · rw [hEq, hEff4]
        dsimp only [marginReqNat, adlDustNat, oiOf, rawOf]
        rw [hLSide, hMMark, hMMm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
      · rw [hEq, hEff4]
        dsimp only [marginReqNat, adlDustNat, oiOf, rawOf]
        rw [hLSide, hMMark, hMIm, hMOiL, hMRawL]
        simp only [↓reduceIte]
        decide
    · rw [hMm4]
      dsimp only
      rw [hHMm, hLCmm]
      decide
    · rw [hIm4]
      dsimp only
      rw [hHIm, hLCim]
      decide
    · dsimp only
      decide
    · dsimp only
      rw [hHCap]
      decide
  have hRoom4 : StackRoom s4 40 := by
    rw [StackRoom, hSp4]
    exact hRoom1
  obtain ⟨t, hSyncOk, nM, nI, hStSync, hnM, hnI, cT, _⟩ := syncLegMargins_fwd pf (by decide) 1 c4 hRoom4 hSyncFit4
  have hnMEq : nM = 280_000 := UInt64.toNat_inj.mp (hnM.trans hMm4)
  have hnIEq : nI = 500_000 := UInt64.toNat_inj.mp (hnI.trans hIm4)
  subst hnMEq hnIEq
  have hSyncH : syncHdr { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      280_000 500_000 = { H0 with capital := 0, totalLockedMm := 0, totalMm := 280_000, totalIm := 500_000 } := by
    unfold syncHdr lockRebal
    dsimp only
    simp only [hHCap, hHMm, hHIm, hLCmm, hLCim]
    rfl
  have hSyncL : syncLeg { H0 with totalLockedMm := 0 } { L0 with lockedMm := 0, entryK := 0, posPnl := 0 }
      { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 } 1 280_000 500_000 =
      { L0 with
          entryK := 0, posPnl := 0, lockedMm := 0, cachedMm := 280_000, cachedIm := 500_000,
          lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 } := by
    unfold syncLeg lockRebal
    dsimp only
    simp only [hHCap, hMLast]
    rfl
  rw [hSyncH, hSyncL] at cT
  unfold settleAndRefreshLeg
  have hG0 : Leg.get_side (legPtrAt p 0) s = .ok SIDE_LONG s := by
    change SvmStep.ok (Leg.read s _).side s = _
    rw [c.rl, hLSide]
  have hG1 : Leg.get_rawBasis (legPtrAt p 0) s = .ok 1_000_000 s := by
    change SvmStep.ok (Leg.read s _).rawBasis s = _
    rw [c.rl, hLRaw]
  have hG2 : Leg.get_posPnl (legPtrAt p 0) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s _).posPnl s = _
    rw [c.rl, hLPnl]
  have hG3 : loadU64 m Market.kLongOff s = .ok 0 s := by
    change SvmStep.ok (Market.read s m).kLong s = _
    rw [c.rm, hMKL]
  have hG4 : Leg.get_entryK (legPtrAt p 0) s = .ok 10_000_000_000 s := by
    change SvmStep.ok (Leg.read s _).entryK s = _
    rw [c.rl, hLEntK]
  rw [bind_ok_nv hG0, bind_ok_nv hG1, bind_ok_nv hG2, ite_eq_left (by decide),
    ite_eq_left (by decide), bind_ok_nv hG3, bind_ok_nv hG4,
    ite_eq_right (by decide), ite_eq_left (by decide), bind_ok_nv hLossOk,
    bind_ok_nv hFwlOk]
  dsimp only
  rw [ite_eq_left (by decide), bind_ok_nv hGetSt2, bind_ok_nv hGetBuf2, ite_eq_right (by decide),
    bind_ok_nv hSetEntKOk,
    bind_ok_nv (rfl : realizeWinnerPnl d m p 0 s3 = .ok 0 s3),
    bind_ok_nv hSetPnlOk, bind_ok_nv hSyncOk]
  have hStAll : StackStep s t 64 := by
    have h1 := hSt1.1
    have h2 := hSt1.2
    have h3 := hStSync.1
    have h4 := hStSync.2
    rw [hSp4] at h3 h4
    exact ⟨by omega, by omega⟩
  exact ⟨t, rfl, hStAll, cT⟩

private theorem m0_dispatch_ok :
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO (serializeTx m0Chain m0Metas [] (liquidateIx 0 0) lPid) = .ok () sPost ∧
      MemStackOr m0_localSetup.slots.sPre sPost (m0_localSetup.slots.inDirtyDataSlots [0, 1, 2]) ∧
      (Market.read sPost (m0_localSetup.slots.dataPtr 1)).status = STATUS_ACTIVE ∧
      (Market.read sPost (m0_localSetup.slots.dataPtr 1)).buffer = 200_000 ∧
      (Market.read sPost (m0_localSetup.slots.dataPtr 1)).rawBasisLong = 1_000_000 ∧
      (Market.read sPost (m0_localSetup.slots.dataPtr 1)).adlShort = 500_000_000 ∧
      (Leg.read sPost (legPtrAt (m0_localSetup.slots.dataPtr 2) 0)).active = 0 := by
  have S := m0_localSetup
  have hDisp := dispatch_op12_eq (pid := lPid) S.bounds (by decide) (by decide)
  rw [hDisp]
  have hA0 : S.slots.acct ⟨0, by decide⟩ = Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000 := rfl
  have hA1 : S.slots.acct ⟨1, by decide⟩ = Core.Abi.mkLiqMktAcct 0 1_000_000 := rfl
  have hA2 : S.slots.acct ⟨2, by decide⟩ = Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000 := rfl
  have hA4 : S.slots.acct ⟨4, by decide⟩ = Core.Abi.abiMintAcct := rfl
  have hA5 : S.slots.acct ⟨5, by decide⟩ = Core.Abi.mkTokAcct lVaultK lVaultK 1_200_000 := rfl
  obtain ⟨hSz0, hSz1, hSz2, hDMag, hDMint, hDVault, hDVb, hDCap, hDIns, hDRes, hDRew, hDBuf,
    hMMag, hMSt, hMDex, hMMid, hMMark, hMLast, hMMaxS, hMIm, hMMm, hMLiqFee, hMMin,
    hMOiL, hMOiS, hMRawL, hMRawS, hMAdlL, hMAdlS, hMKL, hMKS, hMActL, hMBuf, hMBad, hMFr, hMRP, hMTPnl,
    hHMag, hHDex, hHCap, hHLk, hHMm, hHIm,
    hLAct, hLSide, hLPost, hLBk, hLMkt, hLMid, hLRaw, hLEntK, hLPnl, hLCmm, hLCim, hLSlot, hLLk, hIdle⟩ :=
    m0_data_props
  let D0 := Dex.readBytes (Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000).data
  let M0 := Market.readBytes (Core.Abi.mkLiqMktAcct 0 1_000_000).data
  let H0 := PortfolioHeader.readBytes (Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000).data
  let L0 := legAt (Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000).data 0
  have hFitD : Dex.size.toNat ≤ (S.slots.acct ⟨0, by decide⟩).data.size := hA0 ▸ Nat.le_of_eq hSz0.symm
  have hFitM : Market.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size := hA1 ▸ Nat.le_of_eq hSz1.symm
  have hFitP : PflOff.size.toNat ≤ (S.slots.acct ⟨2, by decide⟩).data.size := hA2 ▸ Nat.le_of_eq hSz2.symm
  have pf := mk_pframe S (by decide) hFitD hFitM hFitP
  have f0 := pf.leg (i := 0) (by decide)
  obtain ⟨sClk, _, hClkMem, hClkRoom, cClk, hPre⟩ := liq_prefix_fwd S (by decide) (mode := 0) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (by
          rw [hA0]
          rfl) (by
          rw [hA1]
          rfl) (by
          rw [hA2]
          rfl)
    (by
          rw [hA4]
          rfl) (by
          rw [hA5]
          rfl) rfl (by decide)
    (by
          rw [hA0]
          exact hSz0) (by
          rw [hA1]
          exact hSz1) (by
          rw [hA2]
          exact hSz2)
    (by rw [hA0]) (by rw [hA1]) (by rw [hA2]) (by rw [hA2])
    ⟨hDMag, hDMint, hDVault, hMMag, hMDex, hMSt, hMLast, hMMaxS, hMMid, hMOiL,
      hHMag, hHDex, hLAct, hLMid, hLMkt, hLSide, hLRaw⟩
  have hPreGoal := hPre (fun dex mkt pfl liqTok mint vaultPda tokProg progId n mode reqQty
      curSlot mid slotIdx side rawB => do
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    let lp := legPtrAt fData slotIdx
    let shortfall ← settleAndRefreshLeg dData mData fData slotIdx curSlot (mode == 0)
    let freeCap ← PortfolioHeader.get_capital fData
    let legLock ← Leg.get_lockedMm lp
    let legMm ← Leg.get_cachedMm lp
    let posPnl ← Leg.get_posPnl lp
    let rawClose :=
      if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB
      then rawB else reqQty
    let remRaw := rawB - rawClose
    let mktArr ← stackAlloc 8
    storeU64 mktArr 0 mkt
    let (trailStart, trailCnt) ← if mode == 1 then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokProg
        let loTmp ← AccountView.nextCursor lpTmp
        let tc := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        pure (ts, tc)
      else do
        let tc := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
        pure (ts, tc)
    let freshCtx ← stackAlloc 40
    storeU64 freshCtx 0 progId
    storeU64 freshCtx 8 mktArr
    storeU64 freshCtx 16 1
    storeU64 freshCtx 24 trailStart
    storeU64 freshCtx 32 trailCnt
    checkAllLegsFreshLoop fData freshCtx curSlot 0 false
    let availCap ← checkedAdd64 freeCap legLock
    let eq ← checkedAdd64 availCap posPnl
    SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
    SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
    let markP ← Market.get_markPrice mData
    let closeEff ← Kernels.sideEffQty mData side rawClose
    let notional ← Math.mulDiv64Ceil closeEff markP POS_SCALE
    let maxFee ← Math.mulDiv64 notional (← Market.get_liqFeeBps mData) BPS_DEN
    let liqFee := if maxFee < availCap then maxFee else availCap
    if remRaw > 0 then
      let minMm ← Market.get_minMm mData
      let mmBps ← Market.get_mmBps mData
      let isLong := side == SIDE_LONG
      let oiSide ← loadU64 mData (if isLong then Market.oiLongOff else Market.oiShortOff)
      let rawSide ← loadU64 mData (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
      let remEff ← effQtyCeil remRaw oiSide rawSide
      let remCap ← legCloseCap remRaw oiSide rawSide
      let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide markP mmBps minMm
      let postAvail := availCap - liqFee
      let postEq ← checkedAdd64 postAvail posPnl
      SolanaM.require
        (remCap > 0 && remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm)
        PErr.invalidParams
    if liqFee > 0 then
      let feeFree := if liqFee < freeCap then liqFee else freeCap
      let feeLock := liqFee - feeFree
      if feeFree > 0 then
        PortfolioHeader.set_capital fData (freeCap - feeFree)
      if feeLock > 0 then
        Leg.set_lockedMm lp (legLock - feeLock)
        let _ ← PortfolioHeader.sub_totalLockedMm fData feeLock
      let _ ← Dex.sub_totalCapital dData liqFee
      let _ ← Dex.sub_vaultBalance dData liqFee
      let dec ← Dex.get_decimals dData
      let bump ← Dex.get_vaultBump dData
      CPI.tokenTransferCheckedSigned tokProg vaultPda mint liqTok vaultPda liqFee dec
        TAG_DEX_VAULT (AccountView.keyPtr dex) bump
    if mode == 1 then
      SolanaM.require (shortfall == 0) PErr.insufficientMargin
      SolanaM.require (n >= 9) Err.notEnoughAccountKeys
      let liqPfl ← AccountView.nextCursor tokProg
      let liqOwner ← AccountView.nextCursor liqPfl
      requireNonDup liqPfl PErr.aliasedAccounts
      requireNonDup liqOwner PErr.aliasedAccounts
      requireSigner liqOwner
      requireWritable liqPfl
      requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
      checkOwnedMagic liqPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
      let lData := AccountView.dataPtr liqPfl
      PortfolioHeader.require_dex lData (AccountView.keyPtr dex) PErr.dexMismatch
      PortfolioHeader.require_owner lData (AccountView.keyPtr liqOwner) PErr.ownerMismatch
      let oiSide ← if side == SIDE_LONG then Market.get_oiLong mData else Market.get_oiShort mData
      SolanaM.require (oiSide > 0) PErr.adlHaircutActive
      let liqSlot ← findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid
      let liqLp := legPtrAt lData liqSlot
      let liqSide ← Leg.get_side liqLp
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← settleAndRefreshLeg dData mData lData liqSlot curSlot false
      creditLegRaw mData lData liqSlot side rawClose curSlot
      requirePortfolioIm lData freshCtx curSlot
    else
      if (← Market.get_status mData) == STATUS_WINDDOWN then
        if side == SIDE_LONG then
          closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
        else
          closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      else
        let oiL ← Market.get_oiLong mData
        let oiS ← Market.get_oiShort mData
        let rL ← Market.get_rawBasisLong mData
        let rS ← Market.get_rawBasisShort mData
        let minOi := if oiL < oiS then oiL else oiS
        let oiSide := if side == SIDE_LONG then oiL else oiS
        let rawSide := if side == SIDE_LONG then rL else rS
        let effProp ← proportionalOiForRawU64 rawClose oiSide rawSide
        let eff := if effProp < minOi then effProp else minOi
        let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
        let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
        let remOi := minOi - eff
        let sameSideRem := if side == SIDE_LONG then rL' else rS'
        let belowFloor :=
          (eff == minOi && sameSideRem > 0) ||
          (eff < minOi &&
           ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
            (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
        if belowFloor then
          Market.set_status mData STATUS_WINDDOWN
          if side == SIDE_LONG then
            closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
          else
            closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
        else
          let oiL' := oiL - eff
          let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          Market.set_oiLong mData oiL'
          Market.set_oiShort mData oiS'
          Market.set_rawBasisLong mData rL'
          Market.set_rawBasisShort mData rS'
          Market.set_adlLong mData (← deriveAdlU64 oiL' rL')
          Market.set_adlShort mData (← deriveAdlU64 oiS' rS')
    debitLegRaw mData fData slotIdx rawClose curSlot
    freeLegIfEmpty fData slotIdx)
  change ∃ sPost,
    handleLiquidate ACC_MEM_LO S.slots.sPre = .ok () sPost ∧ _
  unfold handleLiquidate
  rw [hPreGoal]
  dsimp only
  obtain ⟨sSet, hSetOk, hStSet, cSet⟩ := m0_settle_fwd pf cClk
    ⟨Nat.le_trans (by decide) hClkRoom.1, hClkRoom.2⟩
    ⟨hDCap, hDRes, hDBuf⟩
    ⟨hMSt, hMMark, hMLast, hMIm, hMMm, hMMin, hMOiL, hMRawL, hMKL, hMBuf, hMBad, hMFr, hMRP⟩
    ⟨hHCap, hHLk, hHMm, hHIm⟩
    ⟨hLAct, hLSide, hLRaw, hLEntK, hLPnl, hLCmm, hLCim, hLLk⟩
  let D1 : Dex := { D0 with totalBuffer := 200_000, totalCapital := 0, totalResidual := 1_000_000 }
  let M1 : Market := { M0 with buffer := 200_000, cumBadDebtPaid := 800_000, realizedPool := 1_000_000 }
  let H1 : PortfolioHeader := { H0 with capital := 0, totalLockedMm := 0, totalMm := 280_000, totalIm := 500_000 }
  let L1 : Leg := { L0 with
      entryK := 0, posPnl := 0, lockedMm := 0, cachedMm := 280_000, cachedIm := 500_000,
      lastRefreshSlot := 1, bankruptMark := 0, postOracle := 1 }
  have hRoomSet : StackRoom sSet 400 :=
    ⟨(by
          have := hClkRoom.1
          have := hStSet.1
          omega), Nat.le_trans hStSet.2 hClkRoom.2⟩
  have hWallInDirty : ∀ x, Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x → S.slots.inDirtyDataSlots [0, 1, 2] x := by
    intro x hx
    have sdOf (j : Fin 7) (hj : j.val ∈ [0, 1, 2]) {sz : UInt64}
        (hFit : sz.toNat ≤ (S.slots.acct j).data.size) (h : inSpan (S.slots.dataPtr j.val) sz x) :=
      Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup j) hj hFit h
    rcases hx with h | h | h | h
    · exact sdOf ⟨0, by decide⟩ (by decide) hFitD (inFieldSpans_inSpan pf.vd (by decide) h)
    · exact sdOf ⟨1, by decide⟩ (by decide) hFitM (inFieldSpans_inSpan pf.vm (by decide) h)
    · exact sdOf ⟨2, by decide⟩ (by decide) (Nat.le_trans (by decide) hFitP) (inFieldSpans_inSpan f0.vp (by decide) h)
    · exact sdOf ⟨2, by decide⟩ (by decide) hFitP
        (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
          ((legLayout_ptr _ 0).symm ▸ inFieldSpans_inSpan f0.vl (by decide) h))
  have hGCap : PortfolioHeader.get_capital (AccountView.dataPtr (S.slots.slotPtr 2)) sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet (S.slots.dataPtr 2)).capital sSet = _
    rw [cSet.rh]
  have hGLk : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).lockedMm sSet = _
    rw [cSet.rl]
  have hGMm : Leg.get_cachedMm (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 280_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).cachedMm sSet = _
    rw [cSet.rl]
  have hGPnl : Leg.get_posPnl (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt (S.slots.dataPtr 2) 0)).posPnl sSet = _
    rw [cSet.rl]
  -- Stack-allocate `mktArr` (8 bytes) and `freshCtx` (40 bytes) via shared helper
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  let sA1 := ({ sSet with stackSp := mktArr }).writeU64 (mktArr + 0) (S.slots.slotPtr 1)
  obtain ⟨sFc, hAlloc1, hBuildFc, hSpFc, hFcNat, hFcNe0, hStkMem, hFcPid, hFcArr, hFcNArr, hArr0⟩ :=
    liq_build_freshCtx S (by decide) ⟨Nat.le_trans (by decide) hRoomSet.1, hRoomSet.2⟩
  have cFc : Ctx S.slots.sPre sFc (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D1 M1 H1 L1 := cSet.stackOnly f0 hStkMem
  have hFcDirty : MemStackOr S.slots.sPre sFc (S.slots.inDirtyDataSlots [0, 1, 2]) :=
    cFc.w.weaken hWallInDirty
  have hHdr1 := S.slots.hdr_unchanged_of_inDirtyDataSlots hFcDirty (S.nonDup ⟨1, by decide⟩)
  have hIdleFc : ∀ j : Nat, 1 ≤ j → j < 8 →
      (Leg.read sFc (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j))).active = 0 := by
    intro j hGe hLt
    have hLPre := ((portfolioLayout.readBytes_pre S.slots (i := ⟨2, by decide⟩)
      (S.nonDup ⟨2, by decide⟩) hFitP).2.1 j hLt).symm
    have hEq := cFc.other_leg pf (by decide) (by
          rw [u64_ofNat_small_nv j (by omega)]
          exact hLt)
      (by
        intro h0
        have h0N : (0 : UInt64).toNat = 0 := rfl
        have hJ := congrArg UInt64.toNat h0
        rw [u64_ofNat_small_nv j (by omega), h0N] at hJ
        omega)
    have hAct := hIdle ⟨j - 1, by omega⟩
    have hIdx : j - 1 + 1 = j := by omega
    rw [hIdx] at hAct
    have hEq2 : (Leg.read sFc (legPtrAt (S.slots.dataPtr 2) (UInt64.ofNat j))).active =
        (legAt (S.slots.acct ⟨2, by decide⟩).data j).active := by
      have hL1 := congrArg Leg.active hEq
      have hL2 := congrArg Leg.active hLPre
      exact hL1.trans hL2
    rw [hEq2, hA2]
    exact hAct
  have hRoomFc : StackRoom sFc 64 :=
    ⟨(by
          have := hRoomSet.1
          rw [hSpFc]
          omega), (by
          have := hRoomSet.2
          rw [hSpFc]
          omega)⟩
  have hMktKeyFc : readPubkey sFc (AccountView.keyPtr (S.slots.slotPtr 1)) = L1.market := by
    have h1 := (hHdr1.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accKeyOffset) (by decide)).symm.trans (S.facts 1 (by decide)).key
    exact h1.trans hLMkt.symm
  have hMktOwnFc : readPubkey sFc (AccountView.ownerPtr (S.slots.slotPtr 1)) =
      readPubkey sFc S.slots.progIdPtr := by
    have h1 := (hHdr1.readPubkey (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accOwnerOffset) (by decide)).symm.trans ((S.facts 1 (by decide)).owned (by
            rw [hA1]
            rfl))
    exact h1.trans (liq_progId_eq_of_dirty S hFcDirty).symm
  have hMktLenFc : sFc.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    have h1 := (hHdr1.readU64 (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨1, by decide⟩))
      (off := ABI.accDataLenOffset) (by decide)).symm.trans (S.facts 1 (by decide)).dataLen
    rw [hA1, hSz1, UInt64.ofNat_toNat] at h1
    exact h1
  obtain ⟨sFr, hFreshRun, hStFr, hMemFr⟩ := liq_fresh_one_fwd S (by decide) (pSlot := ⟨2, by decide⟩) hFitP
    cFc.rm cFc.rl hIdleFc hFcPid hFcArr hFcNArr hFcNe0 hArr0
    hMktKeyFc hMktOwnFc hMktLenFc hRoomFc
    ⟨hLAct, hLSide, rfl, rfl, rfl, hLRaw, hMKL.symm, rfl, rfl,
      hMMag, hMLast, hMOiL, hMRawL, hMMark, hMMm, hMIm, hMMin⟩ (rl := false) (by decide)
  have cFr : Ctx S.slots.sPre sFr (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) D1 M1 H1 L1 := cFc.stackOnly f0 hMemFr
  have hRoomFr : StackRoom sFr 256 :=
    ⟨(by
          have := hRoomSet.1
          have hSt := hStFr.1
          rw [hSpFc] at hSt
          omega),
     Nat.le_trans hStFr.2 (by
           have := hRoomSet.2
           rw [hSpFc]
           omega)⟩
  -- Fee calculation (`maxFee = 50_000`, `availCap = 0`, so `liqFee = 0`)
  have hNotional : ∃ sNot, Math.mulDiv64Ceil 1_000_000 1_000_000 POS_SCALE sFr = .ok 1_000_000 sNot ∧
      StackStep sFr sNot 8 ∧ MemStackOr sFr sNot (fun _ => False) := by
    unfold Math.mulDiv64Ceil
    rw [bind_ok_nv (require_succeeds _ _ _ (by decide)), ite_eq_right (by decide)]
    obtain ⟨q, sNot, hRun, hqNat, _, hStN, hMemN, _⟩ :=
      mulDiv64_succeeds_full 1_000_000 1_000_000 POS_SCALE sFr
        (by decide) (by decide) ⟨Nat.le_trans (by decide) hRoomFr.1, hRoomFr.2⟩
    have hqEq : q = 1_000_000 := UInt64.toNat_inj.mp (hqNat.trans (by decide))
    subst hqEq
    rw [bind_ok_nv hRun, ite_eq_left (by decide), ite_eq_left (by decide)]
    exact ⟨sNot, rfl, hStN, memStackOr_false_of_stack hMemN⟩
  obtain ⟨sNot, hNotOk, hStNot, hMemNot⟩ := hNotional
  have cNot := cFr.stackOnly f0 hMemNot
  have hRoomNot : StackRoom sNot 200 :=
    ⟨(by
          have := hRoomFr.1
          have := hStNot.1
          omega), Nat.le_trans hStNot.2 hRoomFr.2⟩
  obtain ⟨mf, sFee, hFeeRun, hmfNat, _, hStFee, hMemFee, _⟩ :=
    mulDiv64_succeeds_full 1_000_000 500 BPS_DEN sNot
      (by decide) (by decide) ⟨Nat.le_trans (by decide) hRoomNot.1, hRoomNot.2⟩
  have hmfEq : mf = 50_000 := UInt64.toNat_inj.mp (hmfNat.trans (by decide))
  subst hmfEq
  have cFee := cNot.stackOnly f0 (memStackOr_false_of_stack hMemFee)
  have hRoomFee : StackRoom sFee 160 :=
    ⟨(by
          have := hRoomNot.1
          have := hStFee.1
          omega), Nat.le_trans hStFee.2 hRoomNot.2⟩
  -- Mode 0 ADL & OI reduction
  obtain ⟨aL1, sAdl1, hAdl1Ok, haL1, hStA1, hMemA1⟩ :=
    deriveAdl_fwd 1_000_000 1_000_000 ⟨Nat.le_trans (by decide) hRoomFee.1, hRoomFee.2⟩
  have haL1Eq : aL1 = ADL_ONE := haL1.trans (by
        unfold deriveAdlVal
        decide)
  subst haL1Eq
  have cA1 := cFee.stackOnly f0 hMemA1
  have hRoomA1 : StackRoom sAdl1 140 :=
    ⟨(by
          have := hRoomFee.1
          have := hStA1.1
          omega), Nat.le_trans hStA1.2 hRoomFee.2⟩
  obtain ⟨aS1, sAdl2, hAdl2Ok, haS1, hStA2, hMemA2⟩ :=
    deriveAdl_fwd 1_000_000 2_000_000 ⟨Nat.le_trans (by decide) hRoomA1.1, hRoomA1.2⟩
  have haS1Eq : aS1 = 500_000_000 := haS1.trans (by
        unfold deriveAdlVal
        decide)
  subst haS1Eq
  have cA2 := cA1.stackOnly f0 hMemA2
  have hRoomA2 : StackRoom sAdl2 120 :=
    ⟨(by
          have := hRoomA1.1
          have := hStA2.1
          omega), Nat.le_trans hStA2.2 hRoomA1.2⟩
  -- Set oiLong, oiShort, rawBasisLong, rawBasisShort, adlLong, adlShort
  let M2 : Market := { M1 with
      oiLong := 1_000_000, oiShort := 1_000_000,
      rawBasisLong := 1_000_000, rawBasisShort := 2_000_000,
      adlLong := ADL_ONE, adlShort := 500_000_000 }
  have hSetMkt : ∃ sMkt,
      (do
        Market.set_oiLong (AccountView.dataPtr (S.slots.slotPtr 1)) 1_000_000
        Market.set_oiShort (AccountView.dataPtr (S.slots.slotPtr 1)) 1_000_000
        Market.set_rawBasisLong (AccountView.dataPtr (S.slots.slotPtr 1)) 1_000_000
        Market.set_rawBasisShort (AccountView.dataPtr (S.slots.slotPtr 1)) 2_000_000
        Market.set_adlLong (AccountView.dataPtr (S.slots.slotPtr 1)) (← deriveAdlU64 1_000_000 1_000_000)
        Market.set_adlShort (AccountView.dataPtr (S.slots.slotPtr 1)) (← deriveAdlU64 1_000_000 2_000_000))
        sAdl2 = .ok () sMkt ∧
      StackRoom sMkt 80 ∧
      Ctx S.slots.sPre sMkt (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
        (legPtrAt (S.slots.dataPtr 2) 0) D1 M2 H1 L1 := by
    have hR1 := Market.read_after_set_oiLong (S.slots.dataPtr 1) 1_000_000 sAdl2 _ f0.vm rfl
    have cM1 := cA2.wM f0 (by decide) (by decide) (hR1.1.trans (by rw [cA2.rm])) hR1.2
    let t1 := sAdl2.writeU64 (S.slots.dataPtr 1 + Market.oiLongOff) 1_000_000
    have hR2 := Market.read_after_set_oiShort (S.slots.dataPtr 1) 1_000_000 t1 _ f0.vm rfl
    have cM2 := cM1.wM f0 (by decide) (by decide) (hR2.1.trans (by rw [cM1.rm])) hR2.2
    let t2 := t1.writeU64 (S.slots.dataPtr 1 + Market.oiShortOff) 1_000_000
    have hR3 := Market.read_after_set_rawBasisLong (S.slots.dataPtr 1) 1_000_000 t2 _ f0.vm rfl
    have cM3 := cM2.wM f0 (by decide) (by decide) (hR3.1.trans (by rw [cM2.rm])) hR3.2
    let t3 := t2.writeU64 (S.slots.dataPtr 1 + Market.rawBasisLongOff) 1_000_000
    have hR4 := Market.read_after_set_rawBasisShort (S.slots.dataPtr 1) 2_000_000 t3 _ f0.vm rfl
    have cM4 := cM3.wM f0 (by decide) (by decide) (hR4.1.trans (by rw [cM3.rm])) hR4.2
    let t4 := t3.writeU64 (S.slots.dataPtr 1 + Market.rawBasisShortOff) 2_000_000
    have hRoomT4 : StackRoom t4 120 := hRoomA2
    obtain ⟨aL2, t5, hAdlL2, haL2, hStL2, hMemL2⟩ :=
      deriveAdl_fwd 1_000_000 1_000_000 ⟨Nat.le_trans (by decide) hRoomT4.1, hRoomT4.2⟩
    have haL2Eq : aL2 = ADL_ONE := haL2.trans (by
          unfold deriveAdlVal
          decide)
    subst haL2Eq
    have cM5 := cM4.stackOnly f0 hMemL2
    have hR5 := Market.read_after_set_adlLong (S.slots.dataPtr 1) ADL_ONE t5 _ f0.vm rfl
    have cM6 := cM5.wM f0 (by decide) (by decide) (hR5.1.trans (by rw [cM5.rm])) hR5.2
    let t6 := t5.writeU64 (S.slots.dataPtr 1 + Market.adlLongOff) ADL_ONE
    have hRoomT6 : StackRoom t6 100 :=
      ⟨(by
            change 100 ≤ t5.stackSp.toNat
            have := hRoomT4.1
            have := hStL2.1
            omega),
        (by
              change t5.stackSp.toNat ≤ _
              exact Nat.le_trans hStL2.2 hRoomT4.2)⟩
    obtain ⟨aS2, t7, hAdlS2, haS2, hStS2, hMemS2⟩ :=
      deriveAdl_fwd 1_000_000 2_000_000 ⟨Nat.le_trans (by decide) hRoomT6.1, hRoomT6.2⟩
    have haS2Eq : aS2 = 500_000_000 := haS2.trans (by
          unfold deriveAdlVal
          decide)
    subst haS2Eq
    have cM7 := cM6.stackOnly f0 hMemS2
    have hR6 := Market.read_after_set_adlShort (S.slots.dataPtr 1) 500_000_000 t7 _ f0.vm rfl
    have cM8 := cM7.wM f0 (by decide) (by decide) (hR6.1.trans (by rw [cM7.rm])) hR6.2
    have hM2Eq : ∀ m : Market,
        ({ ({ ({ ({ ({ ({ m with oiLong := 1_000_000 }) with oiShort := 1_000_000 }) with
          rawBasisLong := 1_000_000 }) with rawBasisShort := 2_000_000 }) with
          adlLong := ADL_ONE }) with adlShort := 500_000_000 }) =
        { m with
          oiLong := 1_000_000, oiShort := 1_000_000,
          rawBasisLong := 1_000_000, rawBasisShort := 2_000_000,
          adlLong := ADL_ONE, adlShort := 500_000_000 } := fun m => by
      cases m
      rfl
    have cM8' := (hM2Eq M1) ▸ cM8
    refine ⟨_, ?_, ⟨(by
          change 80 ≤ t7.stackSp.toNat
          have := hRoomT6.1
          have := hStS2.1
          omega),
      (by
            change t7.stackSp.toNat ≤ _
            exact Nat.le_trans hStS2.2 hRoomT6.2)⟩, cM8'⟩
    change (do
      Market.set_oiLong (S.slots.dataPtr 1) 1_000_000
      Market.set_oiShort (S.slots.dataPtr 1) 1_000_000
      Market.set_rawBasisLong (S.slots.dataPtr 1) 1_000_000
      Market.set_rawBasisShort (S.slots.dataPtr 1) 2_000_000
      Market.set_adlLong (S.slots.dataPtr 1) (← deriveAdlU64 1_000_000 1_000_000)
      Market.set_adlShort (S.slots.dataPtr 1) (← deriveAdlU64 1_000_000 2_000_000)) sAdl2 = _
    rw [bind_ok_nv (rfl : Market.set_oiLong (S.slots.dataPtr 1) 1_000_000 sAdl2 = .ok () t1),
      bind_ok_nv (rfl : Market.set_oiShort (S.slots.dataPtr 1) 1_000_000 t1 = .ok () t2),
      bind_ok_nv (rfl : Market.set_rawBasisLong (S.slots.dataPtr 1) 1_000_000 t2 = .ok () t3),
      bind_ok_nv (rfl : Market.set_rawBasisShort (S.slots.dataPtr 1) 2_000_000 t3 = .ok () t4),
      bind_ok_nv hAdlL2,
      bind_ok_nv (rfl : Market.set_adlLong (S.slots.dataPtr 1) ADL_ONE t5 = .ok () t6),
      bind_ok_nv hAdlS2]
    rfl
  obtain ⟨sMkt, hSetMktOk, hRoomMkt, cMkt⟩ := hSetMkt
  -- Victim debitLegRaw + freeLegIfEmpty
  have hL1Act : L1.active = 1 := hLAct
  have hL1Raw : L1.rawBasis = 1_000_000 := hLRaw
  have hL1Cmm : L1.cachedMm = 280_000 := rfl
  have hL1Cim : L1.cachedIm = 500_000 := rfl
  have hL1Lk : L1.lockedMm = 0 := rfl
  have hH1Mm : H1.totalMm = 280_000 := rfl
  have hH1Im : H1.totalIm = 500_000 := rfl
  have hH1Cap : H1.capital = 0 := rfl
  have hH1Lk : H1.totalLockedMm = 0 := rfl
  have hM2Mark : M2.markPrice = 1_000_000 := hMMark
  have hM2Min : M2.minMm = 100 := hMMin
  have hDebLegEq : debitLeg L1 1_000_000 = { L1 with side := SIDE_FLAT, rawBasis := 0 } := by
    unfold debitLeg
    rw [hL1Raw]
    simp only [↓reduceIte, UInt64.sub_self]
  have hDebMktEq : debitMkt M2 L1 1_000_000 = { M2 with activeLegs := 1 } := by
    unfold debitMkt
    rw [hL1Raw, show M2.activeLegs = 2 from hMActL]
    simp only [↓reduceIte]
    rfl
  have hDebSync : SyncFits (debitLeg L1 1_000_000) M2 H1 := by
    have hSideFlat : (debitLeg L1 1_000_000).side = SIDE_FLAT := by
      rw [hDebLegEq]
    have hEffZ : effNat (debitLeg L1 1_000_000) M2 = 0 := (flat_margin hSideFlat M2 M2.mmBps).1
    have hMmZ : newMarginNat (debitLeg L1 1_000_000) M2 M2.mmBps = 0 := (flat_margin hSideFlat M2 M2.mmBps).2
    have hImZ : newMarginNat (debitLeg L1 1_000_000) M2 M2.imBps = 0 := (flat_margin hSideFlat M2 M2.imBps).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEffZ, hM2Mark]
      decide
    · intro b _
      rw [hEffZ]
      unfold marginReqNat adlDustNat
      simp only [Nat.zero_add, or_true, ↓reduceIte]
      decide
    · rw [hMmZ, hDebLegEq, hH1Mm, hL1Cmm]
      decide
    · rw [hImZ, hDebLegEq, hH1Im, hL1Cim]
      decide
    · rw [hDebLegEq, hH1Lk, hL1Lk]
      decide
    · rw [hH1Cap, hH1Lk]
      decide
  obtain ⟨sDeb, hDebOk, _, cDeb⟩ := debitLegRaw_fwd pf (by decide) 1 1_000_000 cMkt
    ⟨Nat.le_trans (by decide) hRoomMkt.1, hRoomMkt.2⟩ (fun _ => (by
          rw [show M2.activeLegs = 2 from hMActL]
          decide))
    hDebSync
  obtain ⟨sPost, hFreeOk, hRel⟩ := freeLegIfEmpty_fwd pf 0 (by decide) sDeb
  have hMktPost : Market.read sPost (S.slots.dataPtr 1) = debitMkt M2 L1 1_000_000 := by
    have hEq := Market.read_eq_of_mem_agree f0.vm fun x hx =>
      (hRel.memory x fun hIn => by
        rcases f0.ml with h | h
        · have h1 : (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.dataPtr 1).toNat + Market.size.toNat := hx
          have h2 : (legPtrAt (S.slots.dataPtr 2) 0).toNat ≤ x.toNat ∧
            x.toNat < (legPtrAt (S.slots.dataPtr 2) 0).toNat + Leg.size.toNat := hIn
          omega
        · have h1 : (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
            x.toNat < (S.slots.dataPtr 1).toNat + Market.size.toNat := hx
          have h2 : (legPtrAt (S.slots.dataPtr 2) 0).toNat ≤ x.toNat ∧
            x.toNat < (legPtrAt (S.slots.dataPtr 2) 0).toNat + Leg.size.toNat := hIn
          omega).symm
    rw [hEq, cDeb.rm]
  have hLegAct0 : (Leg.read sPost (legPtrAt (S.slots.dataPtr 2) 0)).active = 0 := by
    have hSideFlat : (debitLeg L1 1_000_000).side = SIDE_FLAT := by
      rw [hDebLegEq]
    have hMmZ : newMarginNat (debitLeg L1 1_000_000) M2 M2.mmBps = 0 := (flat_margin hSideFlat M2 M2.mmBps).2
    have hRelPre : releasable (refLeg H1 (debitLeg L1 1_000_000) M2 1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold refLeg syncLeg
        rw [hDebLegEq, hL1Act]
        decide
      · unfold refLeg syncLeg
        rw [hDebLegEq]
      · unfold refLeg syncLeg
        rw [hDebLegEq]
      · unfold refLeg syncLeg
        rw [hDebLegEq]
      · unfold refLeg syncLeg lockRebal marginOf
        rw [hMmZ, hDebLegEq, hH1Cap, hL1Lk]
        decide
    have hZ := hRel.clear (by
          rw [cDeb.rl]
          exact hRelPre)
    exact congrArg Leg.active hZ
  have hDirtyPost : MemStackOr S.slots.sPre sPost (S.slots.inDirtyDataSlots [0, 1, 2]) := by
    have hFreeMem : MemStackOr sDeb sPost (S.slots.inDirtyDataSlots [0, 1, 2]) := by
      intro x hx
      refine hRel.memory x fun hIn => hx (Or.inr ?_)
      exact Percolator.Verify.AbstractSimpleSpecs.slotDirty S.slots (S.nonDup ⟨2, by decide⟩)
        (by decide) hFitP (Specs.legLayout.elemSpan_sub_totalSpan pf.vp (by decide)
          ((legLayout_ptr _ 0).symm ▸ hIn))
    exact (cDeb.w.weaken hWallInDirty).trans_same hFreeMem
  -- Stitch the remaining body of `handleLiquidate` from `sSet` to `sPost`
  have hSideEff : Kernels.sideEffQty (AccountView.dataPtr (S.slots.slotPtr 1)) SIDE_LONG 1_000_000 sFr =
      .ok 1_000_000 sFr := by
    unfold Kernels.sideEffQty effQtyCeil
    have hOi : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.oiLongOff sFr = .ok 2_000_000 sFr := by
      change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).oiLong sFr = _
      rw [cFr.rm, hMOiL]
    have hRw : loadU64 (AccountView.dataPtr (S.slots.slotPtr 1)) Market.rawBasisLongOff sFr = .ok 2_000_000 sFr := by
      change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).rawBasisLong sFr = _
      rw [cFr.rm, hMRawL]
    rw [ite_eq_left (by decide), bind_ok_nv hOi, ite_eq_left (by decide), bind_ok_nv hRw,
      ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have hMkP : Market.get_markPrice (AccountView.dataPtr (S.slots.slotPtr 1)) sFr = .ok 1_000_000 sFr := by
    change SvmStep.ok (Market.read sFr (S.slots.dataPtr 1)).markPrice sFr = _
    rw [cFr.rm, hMMark]
  have hFeeBps : Market.get_liqFeeBps (AccountView.dataPtr (S.slots.slotPtr 1)) sNot = .ok 500 sNot := by
    change SvmStep.ok (Market.read sNot (S.slots.dataPtr 1)).liqFeeBps sNot = _
    rw [cNot.rm, hMLiqFee]
  have hStFeeRd : Market.get_status (AccountView.dataPtr (S.slots.slotPtr 1)) sFee = .ok STATUS_ACTIVE sFee := by
    change SvmStep.ok (Market.read sFee (S.slots.dataPtr 1)).status sFee = _
    rw [cFee.rm, hMSt]
  have hOiLFee : Market.get_oiLong (AccountView.dataPtr (S.slots.slotPtr 1)) sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee (S.slots.dataPtr 1)).oiLong sFee = _
    rw [cFee.rm, hMOiL]
  have hOiSFee : Market.get_oiShort (AccountView.dataPtr (S.slots.slotPtr 1)) sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee (S.slots.dataPtr 1)).oiShort sFee = _
    rw [cFee.rm, hMOiS]
  have hRLFee : Market.get_rawBasisLong (AccountView.dataPtr (S.slots.slotPtr 1)) sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee (S.slots.dataPtr 1)).rawBasisLong sFee = _
    rw [cFee.rm, hMRawL]
  have hRSFee : Market.get_rawBasisShort (AccountView.dataPtr (S.slots.slotPtr 1)) sFee = .ok 2_000_000 sFee := by
    change SvmStep.ok (Market.read sFee (S.slots.dataPtr 1)).rawBasisShort sFee = _
    rw [cFee.rm, hMRawS]
  have hPropOi : proportionalOiForRawU64 1_000_000 2_000_000 2_000_000 sFee = .ok 1_000_000 sFee := by
    unfold proportionalOiForRawU64
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rfl
  have hSubL : (checkedSub64 2_000_000 1_000_000) sFee = .ok 1_000_000 sFee := by
    unfold checkedSub64
    rw [bind_ok_nv (require_succeeds _ _ _ (by decide))]
    rfl
  have hSubS : (checkedSub64 2_000_000 0) sFee = .ok 2_000_000 sFee := by
    unfold checkedSub64
    rw [bind_ok_nv (require_succeeds _ _ _ (by decide))]
    rfl
  have hSetOk' : settleAndRefreshLeg (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.dataPtr (S.slots.slotPtr 2)) 0 1
      ((0 : UInt8) == 0) sClk = .ok 800_000 sSet := hSetOk
  have hFreshRun' : checkAllLegsFreshLoop (AccountView.dataPtr (S.slots.slotPtr 2)) fc 1 0 false sFc =
      .ok () sFr := hFreshRun
  have hDebOk' : debitLegRaw (AccountView.dataPtr (S.slots.slotPtr 1))
      (AccountView.dataPtr (S.slots.slotPtr 2)) 0 1_000_000 1 sMkt = .ok () sDeb := hDebOk
  have hFreeOk' : freeLegIfEmpty (AccountView.dataPtr (S.slots.slotPtr 2)) 0 sDeb = .ok () sPost := hFreeOk
  obtain ⟨fc1, sFc0, hAlloc2, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc1, hSt0, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc2, hSt1, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc3, hSt2, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc4, hSt3, hBuildFc⟩ := (bind_ok_iff ..).mp hBuildFc
  obtain ⟨_, sFc5, hSt4, hPureFc⟩ := (bind_ok_iff ..).mp hBuildFc
  cases hPureFc
  obtain ⟨_, sm1, hSm1, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm2, hSm2, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm3, hSm3, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm4, hSm4, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm5, hSm5, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm6, hSm6, hSetMktOk⟩ := (bind_ok_iff ..).mp hSetMktOk
  obtain ⟨_, sm7, hSm7, hSm8⟩ := (bind_ok_iff ..).mp hSetMktOk
  refine ⟨sPost, ?_, hDirtyPost, ?_, ?_, ?_, ?_, hLegAct0⟩
  · rw [bind_ok_nv hSetOk', bind_ok_nv hGCap, bind_ok_nv hGLk, bind_ok_nv hGMm, bind_ok_nv hGPnl,
      bind_ok_nv hAlloc1, bind_ok_nv (rfl : storeU64 mktArr 0 (S.slots.slotPtr 1) _ = .ok () sA1),
      ite_eq_right (by decide), ite_eq_right (by decide),
      bind_ok_nv (rfl : (pure 0 : SolanaM Ptr) sA1 = .ok 0 sA1),
      ite_eq_right (by decide),
      bind_ok_nv (rfl : (pure (0, 0) : SolanaM (Ptr × UInt64)) sA1 = .ok (0, 0) sA1)]
    dsimp only
    rw [bind_ok_nv hAlloc2, bind_ok_nv hSt0, bind_ok_nv hSt1, bind_ok_nv hSt2,
      bind_ok_nv hSt3, bind_ok_nv hSt4, bind_ok_nv hFreshRun',
      bind_ok_nv (checkedAdd64_succeeds 0 0 sFr (by decide)),
      show ((0 : UInt64) + 0) = 0 from rfl,
      bind_ok_nv (checkedAdd64_succeeds 0 0 sFr (by decide)),
      show ((0 : UInt64) + 0) = 0 from rfl,
      bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hMkP]
    simp only [show (decide ((800_000 : UInt64) > 0) || (0 : UInt64) == 0 && (0 : UInt64) == 0 ||
        (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 1_000_000)) = true from by decide, ↓reduceIte]
    rw [bind_ok_nv hSideEff, bind_ok_nv hNotOk, bind_ok_nv hFeeBps, bind_ok_nv hFeeRun,
      ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), bind_ok_nv hStFeeRd, ite_eq_right (by decide),
      bind_ok_nv hOiLFee, bind_ok_nv hOiSFee, bind_ok_nv hRLFee, bind_ok_nv hRSFee]
    simp only [show (SIDE_LONG == SIDE_LONG) = true from rfl,
      show (SIDE_LONG == SIDE_SHORT) = false from rfl,
      show ¬ ((2_000_000 : UInt64) < 2_000_000) from by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok_nv hPropOi,
      show (if (1_000_000 : UInt64) < 2_000_000 then (1_000_000 : UInt64) else 2_000_000) = 1_000_000 from by decide,
      show ((2_000_000 : UInt64) - 1_000_000) = 1_000_000 from by decide,
      bind_ok_nv hSubL, bind_ok_nv hSubS,
      bind_ok_nv hAdl1Ok, bind_ok_nv hAdl2Ok,
      ite_eq_right (by decide), bind_ok_nv (require_succeeds _ _ _ (by decide)),
      bind_ok_nv hSm1, bind_ok_nv hSm2, bind_ok_nv hSm3, bind_ok_nv hSm4,
      bind_ok_nv hSm5, bind_ok_nv hSm6, bind_ok_nv hSm7, bind_ok_nv hSm8,
      bind_ok_nv hDebOk']
    exact hFreeOk'
  · rw [hMktPost, hDebMktEq]
    dsimp only [M2, M1]
    exact hMSt
  · rw [hMktPost, hDebMktEq]
  · rw [hMktPost, hDebMktEq]
  · rw [hMktPost, hDebMktEq]

theorem m0_commit_facts :
    ∃ d' m' p',
      coreOk m0Chain lPid m0Metas [] (liquidateIx 0 0) = true ∧
      (runCore m0Chain lPid m0Metas [] (liquidateIx 0 0)).accts lDexK = some d' ∧
      (runCore m0Chain lPid m0Metas [] (liquidateIx 0 0)).accts lMktK = some m' ∧
      (runCore m0Chain lPid m0Metas [] (liquidateIx 0 0)).accts lPflK = some p' ∧
      (legAt p'.data 0).active = 0 ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).buffer = 200_000 ∧
      (Market.readBytes m'.data).rawBasisLong = 1_000_000 ∧
      (Market.readBytes m'.data).adlShort = 500_000_000 ∧
      (Market.readBytes m'.data).cumBadDebtPaid =
        (Market.readBytes (Core.Abi.mkLiqMktAcct 0 1_000_000).data).cumBadDebtPaid +
          ((Market.readBytes (Core.Abi.mkLiqMktAcct 0 1_000_000).data).buffer -
            (Market.readBytes m'.data).buffer) ∧
      (Market.readBytes m'.data).adlShort.toNat =
        adlIndexNat (Market.readBytes m'.data).oiShort.toNat (Market.readBytes m'.data).rawBasisShort.toNat ∧
      (Market.readBytes m'.data).adlLong ≤ ADL_ONE ∧
      (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes (Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000).data).vaultBalance ∧
      dexBucketsConserved (Dex.readBytes d'.data) ∧
      dexSolvent (Dex.readBytes d'.data) := by
  have S := m0_localSetup
  obtain ⟨sPost, hDisp, hDirty, hMSt, hMBuf, hMRawL, hMAdlS, hLAct0⟩ := m0_dispatch_ok
  have hOk : coreOk m0Chain lPid m0Metas [] (liquidateIx 0 0) = true :=
    coreOk_eq_true_iff.mpr ⟨sPost, hDisp⟩
  have hRunCore := runCore_eq_commitTx hDisp
  obtain ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', p', fee, hMs, _, _, _,
    hd', hm', hp', _, _, _, _, hVbEq, hFee0, hBuckImp, _⟩ :=
    liquidateBooksAndCustody_proved m0Chain lPid m0Metas [] (liquidateIx 0 0)
      S.bounds m0_vaultLive (by decide +kernel) (by decide) (by decide) hOk
  simp only [m0Metas, liquidateMode0Metas, List.map_nil, List.append_nil, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨dex2, mkt2, pfl2, liqTok2, mint2, vault2, tok2, rest2, d2', m2', hMs2, hd2', hm2',
    _, hBadEq, _, _, _, _, _, _, hSolImp, hAdlCap, _, hM0Adl⟩ :=
    liquidateBankruptSolvencyAndAdlBound_proved m0Chain lPid m0Metas [] (liquidateIx 0 0)
      S.bounds m0_vaultLive (by decide +kernel) (by decide) (by decide) hOk
  simp only [m0Metas, liquidateMode0Metas, List.map_nil, List.append_nil, List.cons.injEq] at hMs2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs2
  have hdEq : d2' = d' := Option.some.inj (hd2'.symm.trans hd')
  have hmEq : m2' = m' := Option.some.inj (hm2'.symm.trans hm')
  subst d2' m2'
  have hM0Eq : m0Chain.acctOrEmpty lMktK = Core.Abi.mkLiqMktAcct 0 1_000_000 := rfl
  have hD0Eq : m0Chain.acctOrEmpty lDexK = Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000 := rfl
  have hP0Eq : m0Chain.acctOrEmpty lPflK = Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000 := rfl
  have hCons0 : dexBucketsConserved (Dex.readBytes (m0Chain.acctOrEmpty lDexK).data) := by
    rw [hD0Eq]
    unfold dexBucketsConserved dexBucketSum
    decide +kernel
  have hSol0 : dexSolvent (Dex.readBytes (m0Chain.acctOrEmpty lDexK).data) := by
    rw [hD0Eq]
    unfold dexSolvent
    decide +kernel
  have hP := m0_data_props
  have rb1 : SlotReadback S.slots sPost ⟨1, by decide⟩ :=
    (readback_of_header ⟨S.nonDup ⟨1, by decide⟩, S.metaWritable ⟨1, by decide⟩ rfl⟩
      (m0_vaultLive.1 _ (S.metaWritable ⟨1, by decide⟩ rfl) _ rfl)
      (S.slots.hdr_unchanged_of_inDirtyDataSlots hDirty (S.nonDup ⟨1, by decide⟩))).1
  have hMktPostEq : Market.readBytes m'.data = Market.read sPost (S.slots.dataPtr 1) := by
    have hCommit : (commitTx m0Chain m0Metas [] sPost).acctOrEmpty lMktK = m' := by
      rw [← hRunCore]
      exact AgaveAuto.acctOrEmpty_eq_of_lookup hm'
    rw [← hCommit]
    exact rb1.readStruct (svm_codec Market) (Nat.le_of_eq hP.2.1.symm)
  have hLeg0PostEq : legAt p'.data 0 = Leg.read sPost (legPtrAt (S.slots.dataPtr 2) 0) := by
    obtain ⟨p2', hp2', _, _, _, _, hLegs⟩ := portfolioLayout.readBytes_commitTx S.slots rfl hDirty
      (i := ⟨2, by decide⟩) (S.nonDup ⟨2, by decide⟩) (oldAcct := Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000)
      rfl (Nat.le_of_eq hP.2.2.1.symm) (S.metaWritable ⟨2, by decide⟩ rfl) (by decide +kernel)
    rw [← hRunCore] at hp2'
    have hpEq : p2' = p' := Option.some.inj (hp2'.symm.trans hp')
    subst p2'
    exact hLegs.1 0 (by decide)
  have hMSt' : (Market.readBytes m'.data).status = STATUS_ACTIVE := by
    rw [hMktPostEq]
    exact hMSt
  have hAdlAct := hM0Adl (by decide) hMSt'
  have hFeeZ : fee = 0 := hFee0 (by decide)
  rw [hFeeZ, UInt64.sub_zero, hD0Eq] at hVbEq
  refine ⟨d', m', p', hOk, hd', hm', hp',
    (by
          rw [hLeg0PostEq]
          exact hLAct0),
    hMSt',
    (by
          rw [hMktPostEq]
          exact hMBuf),
    (by
          rw [hMktPostEq]
          exact hMRawL),
    (by
          rw [hMktPostEq]
          exact hMAdlS),
    hM0Eq ▸ hBadEq,
    hAdlAct.2.2.2.1,
    hAdlAct.2.2.2.2.1,
    hVbEq,
    hBuckImp hCons0,
    hSolImp hSol0⟩

theorem liquidateRequiresUnderMarginAndFreshNV_proved : LiquidateRequiresUnderMarginAndFreshNV := by
  obtain ⟨d', m', p', hOk, hd', hm', hp', hAct0, _, _, hRawL', _, _, _, _, hVbEq, _, _⟩ := m0_commit_facts
  have hOpen0 : isOpenLeg (legAt (Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000).data 0) = true := by
    decide +kernel
  have hRawLt : (Market.readBytes m'.data).rawBasisLong <
      (Market.readBytes (Core.Abi.mkLiqMktAcct 0 1_000_000).data).rawBasisLong := by
    rw [hRawL', m0_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  exact ⟨m0Chain, lPid, lDexK, lMktK, lPflK, lDestK, lMintK, lVaultK,
    Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000,
    Core.Abi.mkLiqMktAcct 0 1_000_000,
    Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000,
    d', m', p',
    m0_localSetup, m0_vaultLive, by decide +kernel, by decide, by decide, by decide,
    rfl, rfl, rfl, hOpen0, hOk, hd', hm', hp', hAct0, hRawLt, hVbEq⟩

theorem liquidateBankruptSolvencyAndAdlBoundNV_proved : LiquidateBankruptSolvencyAndAdlBoundNV := by
  obtain ⟨d', m', p', hOk, hd', hm', hp', _, hSt', hBuf', _, hAdlS', hBadEq, hAdlIdx, hAdlL, _, hCons', hSol'⟩ :=
    m0_commit_facts
  have hCons0 : dexBucketsConserved (Dex.readBytes (Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000).data) := by
    unfold dexBucketsConserved dexBucketSum
    decide +kernel
  have hBufLt : (Market.readBytes m'.data).buffer <
      (Market.readBytes (Core.Abi.mkLiqMktAcct 0 1_000_000).data).buffer := by
    rw [hBuf', m0_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    decide
  exact ⟨m0Chain, lPid, lDexK, lMktK, lPflK, lDestK, lMintK, lVaultK,
    Core.Abi.mkLiqDexAcct 1_200_000 200_000 1_000_000,
    Core.Abi.mkLiqMktAcct 0 1_000_000,
    Core.Abi.mkLiqVictimPflAcct 0 200_000 10_000_000_000,
    d', m', p',
    m0_localSetup, m0_vaultLive, by decide +kernel, by decide, by decide, by decide,
    rfl, rfl, rfl, hCons0, hOk, hd', hm', hp', hSt', hBufLt, hBadEq,
    (by
          rw [hAdlS']
          decide), (by
          rw [hAdlS']
          decide), hAdlIdx, hAdlL, hCons', hSol'⟩

end Percolator.Core.Proofs
