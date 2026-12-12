import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedChainComposition

/-!
Part 1 of issue 107: the I/F/B `MktInsStepLaw` for every remaining Core LiveOp.

Ops 10, 11, 12, 13 and 23 reach the market insurance fields only through
`settleAndRefreshLeg`, whose market effects are a composition of a saturating
gain credit (insurance fields unchanged), `writeOffShortfall` and
`creditMarketFromLoser` (repay `insFronted` into `insurance`), `realizeWinnerPnl`
(pool-only or bounded fronting), and the active to wind-down status flip when a
shortfall empties the buffer. `InsSettleShape` packages exactly that net effect,
and `CoreLiveOpRecord` assigns a record shape to every one of the 21 LiveOps.
-/
namespace Percolator.Verify.TypedInsCoreLiveOpsLaw

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedChainComposition (LiveOp)
open Percolator.Core.Kernels.Specs (minU minU_toNat)

private theorem law_mono_record {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hF : (acctMktInsFronted m2).toNat ≤ (acctMktInsFronted m1).toNat)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat)
    (hSum : (acctMktInsurance m1).toNat + (acctMktInsFronted m1).toNat ≤
      (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) :
    MktInsStepLaw pid sg m1 m2 := fun _ _ =>
  (show acctMktStatus m2 = acctMktStatus m1 from hS) ▸ ⟨id, fun h1 h2 =>
    Nat.eq_zero_of_le_zero ((h2.resolve_left (not_not_intro h1)) ▸ hF),
    Or.inr ⟨fun _ => ⟨hSum, Or.inl ⟨hI, hF⟩⟩, fun _ _ => hI⟩⟩

/-- Market-insurance fields unchanged with insurance cash monotone. -/
theorem mktInsStepLaw_of_keepRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) :
    MktInsStepLaw pid sg m1 m2 :=
  law_mono_record hS (Nat.le_of_eq hF) hI (by omega)

/-- The net insurance effect of `settleAndRefreshLeg`: repay `R` from fronted to
insurance and front `A` back, preserving `I + F`, preserving the fronting cap
bps, flip status only from active to wind-down, and never front from resolved.
It is a sound compositional overapproximation of `settleAndRefreshLeg`, not an
exact characterization of its net effect. -/
def InsSettleShape (m1 m2 : ChainAcct) : Prop :=
  ∃ R A : Nat,
    (acctMktInsurance m2).toNat + A = (acctMktInsurance m1).toNat + R ∧
    (acctMktInsFronted m2).toNat + R = (acctMktInsFronted m1).toNat + A ∧
    (acctMktStatus m2 = acctMktStatus m1 ∨
      (acctMktStatus m1 = STATUS_ACTIVE ∧ acctMktStatus m2 = STATUS_WINDDOWN)) ∧
    acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1 ∧
    (acctMktStatus m1 = STATUS_RESOLVED → A = 0) ∧
    (A = 0 ∨ (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat)

/-- Every settle-shaped transition satisfies the insurance step law. -/
theorem mktInsStepLaw_of_insSettleShape {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 := by
  obtain ⟨R, A, hI, hF, hSt, hBps, hResA, hCap⟩ := h
  intro _ _
  have hs1_of_res2 : acctMktStatus m2 = STATUS_RESOLVED →
      acctMktStatus m1 = STATUS_RESOLVED := fun h2 => by
    rcases hSt with hEq | ⟨hAct, hWd⟩
    · exact hEq.symm.trans h2
    · exact absurd (hWd.symm.trans h2) (by decide)
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro h1
    rcases hSt with hEq | ⟨hAct, -⟩
    · exact hEq.trans h1
    · exact absurd (hAct.symm.trans h1) (by decide)
  · intro h2 hPre
    have hs1 : acctMktStatus m1 = STATUS_RESOLVED := hs1_of_res2 h2
    have hF1 : (acctMktInsFronted m1).toNat = 0 := by
      rcases hPre with hne | hf0
      · exact absurd hs1 hne
      · exact hf0
    have hA : A = 0 := hResA hs1
    omega
  · intro _
    refine ⟨by omega, ?_⟩
    rcases hCap with hA0 | hCapPos
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, hCapPos⟩
  · intro h2 _
    have hs1 : acctMktStatus m1 = STATUS_RESOLVED := hs1_of_res2 h2
    have hA : A = 0 := hResA hs1
    omega

/-- Gain credits and margin syncs leave the insurance fields untouched. -/
theorem insSettleShape_keep {m1 m2 : ChainAcct}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1) : InsSettleShape m1 m2 :=
  ⟨0, 0, by omega, by omega, Or.inl hS, hBps, fun _ => rfl, Or.inl rfl⟩

/-- A loser repayment moves `R` from fronted back into insurance cash. -/
theorem insSettleShape_repay {m1 m2 : ChainAcct} {R : Nat}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat + R)
    (hF : (acctMktInsFronted m2).toNat + R = (acctMktInsFronted m1).toNat)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1) : InsSettleShape m1 m2 :=
  ⟨R, 0, by omega, by omega, Or.inl hS, hBps, fun _ => rfl, Or.inl rfl⟩

/-- A bounded fronting moves `A` from insurance cash into fronted. -/
theorem insSettleShape_front {m1 m2 : ChainAcct} {A : Nat}
    (hS : acctMktStatus m2 = acctMktStatus m1)
    (hI : (acctMktInsurance m2).toNat + A = (acctMktInsurance m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat + A)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1)
    (hResA : acctMktStatus m1 = STATUS_RESOLVED → A = 0)
    (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat) : InsSettleShape m1 m2 :=
  ⟨0, A, by omega, by omega, Or.inl hS, hBps, hResA, Or.inr hCap⟩

/-- The buffer-empty shortfall flip from active to wind-down. -/
theorem insSettleShape_flip {m1 m2 : ChainAcct}
    (hS1 : acctMktStatus m1 = STATUS_ACTIVE) (hS2 : acctMktStatus m2 = STATUS_WINDDOWN)
    (hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat)
    (hBps : acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1) : InsSettleShape m1 m2 :=
  ⟨0, 0, by omega, by omega, Or.inr ⟨hS1, hS2⟩, hBps, fun _ => rfl, Or.inl rfl⟩

/-- Settle shapes compose, as they must for trades touching two legs. -/
theorem insSettleShape_trans {m1 m2 m3 : ChainAcct}
    (h1 : InsSettleShape m1 m2) (h2 : InsSettleShape m2 m3) : InsSettleShape m1 m3 := by
  obtain ⟨R1, A1, hI1, hF1, hSt1, hBps1, hRes1, hCap1⟩ := h1
  obtain ⟨R2, A2, hI2, hF2, hSt2, hBps2, hRes2, hCap2⟩ := h2
  refine ⟨R1 + R2, A1 + A2, by omega, by omega, ?_, hBps2.trans hBps1, ?_, ?_⟩
  · rcases hSt1 with e1 | ⟨a1, w1⟩
    · rcases hSt2 with e2 | ⟨a2, w2⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr ⟨e1.symm.trans a2, w2⟩
    · rcases hSt2 with e2 | ⟨a2, -⟩
      · exact Or.inr ⟨a1, e2.trans w1⟩
      · exact absurd (w1.symm.trans a2) (by decide)
  · intro hs1res
    have ha1 : A1 = 0 := hRes1 hs1res
    rcases hSt1 with e1 | ⟨a1, -⟩
    · have ha2 : A2 = 0 := hRes2 (e1.trans hs1res)
      omega
    · exact absurd (a1.symm.trans hs1res) (by decide)
  · rcases hCap2 with ha2 | hcap2
    · subst ha2
      rcases hCap1 with ha1 | hcap1
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        have hFle : (acctMktInsFronted m3).toNat ≤ (acctMktInsFronted m2).toNat := by omega
        have hle := Nat.mul_le_mul hFle (Nat.le_refl BPS_DEN.toNat)
        have hSum : (acctMktInsurance m3).toNat + (acctMktInsFronted m3).toNat =
            (acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat := by omega
        rw [hSum]
        omega
    · refine Or.inr ?_
      have hb : (acctMktMaxFrontBps m2).toNat = (acctMktMaxFrontBps m1).toNat :=
        congrArg UInt16.toNat hBps1
      rw [hb] at hcap2
      exact hcap2

/-- `creditMarketFromLoser` record: repay `minU capDeb insFronted` senior. -/
theorem insSettleShape_of_creditMarketFromLoserRecord {m1 m2 : ChainAcct} {capDeb : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      insFronted := (Market.readBytes m1.data).insFronted -
        minU capDeb (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance +
        minU capDeb (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid +
        minU capDeb (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool +
        (capDeb - minU capDeb (Market.readBytes m1.data).insFronted) })
    (hNW : (acctMktInsurance m1).toNat +
      (minU capDeb (acctMktInsFronted m1)).toNat < 2 ^ 64) : InsSettleShape m1 m2 := by
  have hr := minU_toNat capDeb (acctMktInsFronted m1)
  have hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat +
      (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans (u64_add_toNat_noWrap hNW)
  have hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat -
      (minU capDeb (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hr ▸ Nat.min_le_right _ _)))
  exact insSettleShape_repay (congrArg Market.status hR) hI (by omega)
    (congrArg Market.maxFrontBps hR)

/-- Repayment transitions satisfy the step law. -/
theorem mktInsStepLaw_of_creditMarketFromLoserRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} {capDeb : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      insFronted := (Market.readBytes m1.data).insFronted -
        minU capDeb (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance +
        minU capDeb (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid +
        minU capDeb (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool +
        (capDeb - minU capDeb (Market.readBytes m1.data).insFronted) })
    (hNW : (acctMktInsurance m1).toNat +
      (minU capDeb (acctMktInsFronted m1)).toNat < 2 ^ 64) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape (insSettleShape_of_creditMarketFromLoserRecord hR hNW)

/-- `writeOffShortfall` record: charge `c` from the buffer, then repay like a loser credit. -/
theorem insSettleShape_of_writeOffShortfallRecord {m1 m2 : ChainAcct} {c : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      buffer := (Market.readBytes m1.data).buffer - c,
      cumBadDebtPaid := (Market.readBytes m1.data).cumBadDebtPaid + c,
      insFronted := (Market.readBytes m1.data).insFronted -
        minU c (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance +
        minU c (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid +
        minU c (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool +
        (c - minU c (Market.readBytes m1.data).insFronted) })
    (hNW : (acctMktInsurance m1).toNat + (minU c (acctMktInsFronted m1)).toNat < 2 ^ 64) :
    InsSettleShape m1 m2 := by
  have hr := minU_toNat c (acctMktInsFronted m1)
  have hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat +
      (minU c (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans (u64_add_toNat_noWrap hNW)
  have hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat -
      (minU c (acctMktInsFronted m1)).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hr ▸ Nat.min_le_right _ _)))
  exact insSettleShape_repay (congrArg Market.status hR) hI (by omega)
    (congrArg Market.maxFrontBps hR)

/-- Bad-debt write-off transitions satisfy the step law. -/
theorem mktInsStepLaw_of_writeOffShortfallRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} {c : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      buffer := (Market.readBytes m1.data).buffer - c,
      cumBadDebtPaid := (Market.readBytes m1.data).cumBadDebtPaid + c,
      insFronted := (Market.readBytes m1.data).insFronted -
        minU c (Market.readBytes m1.data).insFronted,
      insurance := (Market.readBytes m1.data).insurance +
        minU c (Market.readBytes m1.data).insFronted,
      cumRepaid := (Market.readBytes m1.data).cumRepaid +
        minU c (Market.readBytes m1.data).insFronted,
      realizedPool := (Market.readBytes m1.data).realizedPool +
        (c - minU c (Market.readBytes m1.data).insFronted) })
    (hNW : (acctMktInsurance m1).toNat + (minU c (acctMktInsFronted m1)).toNat < 2 ^ 64) :
    MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape (insSettleShape_of_writeOffShortfallRecord hR hNW)

/-- `realizeFrontedPnl` record: front the part of winner PnL not covered by the pool. -/
theorem insSettleShape_of_realizeWinnerPnlFrontRecord {m1 m2 : ChainAcct}
    {posPnl rPool : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      realizedPool := (Market.readBytes m1.data).realizedPool - minU posPnl rPool,
      insurance := (Market.readBytes m1.data).insurance - (posPnl - minU posPnl rPool),
      insFronted := (Market.readBytes m1.data).insFronted + (posPnl - minU posPnl rPool),
      cumFronted := (Market.readBytes m1.data).cumFronted + (posPnl - minU posPnl rPool),
      totalPosPnl := (Market.readBytes m1.data).totalPosPnl - posPnl })
    (hNR : acctMktStatus m1 ≠ STATUS_RESOLVED)
    (hLe : (posPnl - minU posPnl rPool).toNat ≤ (acctMktInsurance m1).toNat)
    (hNW : (acctMktInsFronted m1).toNat + (posPnl - minU posPnl rPool).toNat < 2 ^ 64)
    (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat) : InsSettleShape m1 m2 := by
  have hI : (acctMktInsurance m2).toNat = (acctMktInsurance m1).toNat -
      (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insurance hR)).trans
      (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe))
  have hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat +
      (posPnl - minU posPnl rPool).toNat :=
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)).trans (u64_add_toNat_noWrap hNW)
  exact insSettleShape_front (congrArg Market.status hR) (by omega) hF
    (congrArg Market.maxFrontBps hR) (fun h => absurd h hNR) hCap

/-- Fronting transitions satisfy the step law. -/
theorem mktInsStepLaw_of_realizeWinnerPnlFrontRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} {posPnl rPool : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      realizedPool := (Market.readBytes m1.data).realizedPool - minU posPnl rPool,
      insurance := (Market.readBytes m1.data).insurance - (posPnl - minU posPnl rPool),
      insFronted := (Market.readBytes m1.data).insFronted + (posPnl - minU posPnl rPool),
      cumFronted := (Market.readBytes m1.data).cumFronted + (posPnl - minU posPnl rPool),
      totalPosPnl := (Market.readBytes m1.data).totalPosPnl - posPnl })
    (hNR : acctMktStatus m1 ≠ STATUS_RESOLVED)
    (hLe : (posPnl - minU posPnl rPool).toNat ≤ (acctMktInsurance m1).toNat)
    (hNW : (acctMktInsFronted m1).toNat + (posPnl - minU posPnl rPool).toNat < 2 ^ 64)
    (hCap : (acctMktInsFronted m2).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance m2).toNat + (acctMktInsFronted m2).toNat) *
        (acctMktMaxFrontBps m1).toNat) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape
    (insSettleShape_of_realizeWinnerPnlFrontRecord hR hNR hLe hNW hCap)

/-- Pool-covered winner realization leaves the insurance fields untouched. -/
theorem insSettleShape_of_realizeWinnerPnlPoolRecord {m1 m2 : ChainAcct} {posPnl : UInt64}
    (hR : Market.readBytes m2.data = { Market.readBytes m1.data with
      realizedPool := (Market.readBytes m1.data).realizedPool - posPnl,
      totalPosPnl := (Market.readBytes m1.data).totalPosPnl - posPnl }) :
    InsSettleShape m1 m2 :=
  insSettleShape_keep (congrArg Market.status hR)
    (congrArg UInt64.toNat (congrArg Market.insurance hR))
    (congrArg UInt64.toNat (congrArg Market.insFronted hR)) (congrArg Market.maxFrontBps hR)

/-- A full `settleAndRefreshLeg` leg: gain, write-off, loser credit, realize, flip. -/
theorem insSettleShape_of_settleAndRefreshLeg {m1 mg mw mc mr m2 : ChainAcct}
    (hGain : InsSettleShape m1 mg) (hWriteOff : InsSettleShape mg mw)
    (hCredit : InsSettleShape mw mc) (hRealize : InsSettleShape mc mr)
    (hFlip : InsSettleShape mr m2) : InsSettleShape m1 m2 :=
  insSettleShape_trans
    (insSettleShape_trans
      (insSettleShape_trans (insSettleShape_trans hGain hWriteOff) hCredit) hRealize) hFlip

/-- Op 10 RefreshLeg settles one leg. -/
theorem mktInsStepLaw_of_refreshLegRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 11 Trade settles the remaining leg on both sides. -/
theorem mktInsStepLaw_of_tradeRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 12 Liquidate settles the victim leg, with the shortfall flip folded in. -/
theorem mktInsStepLaw_of_liquidateRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 13 ClearDeadLeg settles the dead leg with bankruptcy allowed. -/
theorem mktInsStepLaw_of_clearDeadLegRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 23 TradeWithMatcher settles legs in its matcher loop. -/
theorem mktInsStepLaw_of_tradeWithMatcherRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 8 DepositInsurance only tops up insurance cash. -/
theorem mktInsStepLaw_of_depositInsuranceRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hS : acctMktStatus m2 = acctMktStatus m1)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat)
    (hI : (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) :
    MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_keepRecord hS hF hI

/-- Op 9 WithdrawInsurance draws cash only under the insurance authority signature. -/
theorem mktInsStepLaw_of_withdrawInsuranceRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (hAuth : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hSig : acctMktInsuranceAuth m1 ∈ sg) (hS : acctMktStatus m2 = acctMktStatus m1)
    (hF : (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat)
    (hI : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat) :
    MktInsStepLaw pid sg m1 m2 := fun _ _ =>
  (show acctMktStatus m2 = acctMktStatus m1 from hS) ▸ ⟨id, fun h1 h2 =>
    Nat.eq_zero_of_le_zero ((h2.resolve_left (not_not_intro h1)) ▸ (Nat.le_of_eq hF)),
    Or.inl ⟨hAuth, hSig, hF, hI⟩⟩

/-- Op 16 ResolveMarket resolves and zeroes fronted. Its insurance cash is
monotone under the insurance authority, as `sweepResolvedDust` may increase it
via residual dust or orphan buffer routing when `totalPosPnl = 0`. -/
theorem mktInsStepLaw_of_resolveRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (hS2 : acctMktStatus m2 = STATUS_RESOLVED)
    (hF : (acctMktInsFronted m2).toNat = 0)
    (hI : acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) :
    MktInsStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun _ => hS2, fun _ _ => hF,
    Or.inr ⟨fun hnr => absurd hS2 hnr, fun _ hAuth => hI hAuth⟩⟩

/-- Op 14 StartWindDown is a keep or active flip shape. -/
theorem mktInsStepLaw_of_startWindDownRecord {pid : Pubkey} {sg : List Pubkey}
    {m1 m2 : ChainAcct} (h : InsSettleShape m1 m2) : MktInsStepLaw pid sg m1 m2 :=
  mktInsStepLaw_of_insSettleShape h

/-- Op 17 ClaimResolved pays from the pool and sweeps dust, zeroing fronted. -/
theorem mktInsStepLaw_of_claimResolvedRecord {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (_hS1 : acctMktStatus m1 = STATUS_RESOLVED) (hS2 : acctMktStatus m2 = STATUS_RESOLVED)
    (hF : (acctMktInsFronted m2).toNat = 0)
    (hI : acctMktInsuranceAuth m1 ≠ Pubkey.zero →
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat) :
    MktInsStepLaw pid sg m1 m2 := fun _ _ =>
  ⟨fun _ => hS2, fun _ _ => hF,
    Or.inr ⟨fun hnr => absurd hS2 hnr, fun _ hAuth => hI hAuth⟩⟩

/-- The market-insurance record shape of every Core LiveOp. -/
def CoreLiveOpRecord (op : LiveOp) (sg : List Pubkey) (m1 m2 : ChainAcct) : Prop :=
  match op with
  | .refreshLeg | .trade | .liquidate | .clearDeadLeg | .tradeWithMatcher =>
      InsSettleShape m1 m2
  | .startWindDown => InsSettleShape m1 m2
  | .depositInsurance =>
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat
  | .withdrawInsurance =>
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  | .resolveMarket =>
      acctMktStatus m2 = STATUS_RESOLVED ∧ (acctMktInsFronted m2).toNat = 0 ∧
      (acctMktInsuranceAuth m1 ≠ Pubkey.zero →
        (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat)
  | .claimResolved =>
      acctMktStatus m1 = STATUS_RESOLVED ∧ acctMktStatus m2 = STATUS_RESOLVED ∧
      (acctMktInsFronted m2).toNat = 0 ∧
      (acctMktInsuranceAuth m1 ≠ Pubkey.zero →
        (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat)
  | _ =>
      acctMktStatus m2 = acctMktStatus m1 ∧
      (acctMktInsFronted m2).toNat = (acctMktInsFronted m1).toNat ∧
      (acctMktInsurance m1).toNat ≤ (acctMktInsurance m2).toNat ∧
      acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1

/-- The step law for every Core LiveOp, with no op left out. -/
theorem mktInsStepLaw_of_any_core_liveOp {pid : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (op : LiveOp) (h : CoreLiveOpRecord op sg m1 m2) : MktInsStepLaw pid sg m1 m2 := by
  cases op
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_depositInsuranceRecord h.1 h.2.1 h.2.2
  · exact mktInsStepLaw_of_withdrawInsuranceRecord h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · exact mktInsStepLaw_of_refreshLegRecord h
  · exact mktInsStepLaw_of_tradeRecord h
  · exact mktInsStepLaw_of_liquidateRecord h
  · exact mktInsStepLaw_of_clearDeadLegRecord h
  · exact mktInsStepLaw_of_startWindDownRecord h
  · exact mktInsStepLaw_of_resolveRecord h.1 h.2.1 h.2.2
  · exact mktInsStepLaw_of_claimResolvedRecord h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_tradeWithMatcherRecord h
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1
  · exact mktInsStepLaw_of_keepRecord h.1 h.2.1 h.2.2.1

private abbrev poolStateOf (s : SvmState) (market pool : AccountView) :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat,
    (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat,
    decide (s.readU8 (market.dataPtr + MktOff.status) = STATUS_RESOLVED))

/-- Combined step where Core steps carry a LiveOp record, not a bare step law. -/
inductive CoreCombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s)
      (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId)
      (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint
        a.vault a.tokenProgram a.core) (link : s.linkedCalleeProgs = [])
      (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CoreCombinedInsStep percProgId poolKey maxFrontBps (poolStateOf s a.market a.pool)
        (poolStateOf s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts}
      (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s)
      (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) =
        s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat <
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint
        a.vault a.tokenProgram a.core) (link : s.linkedCalleeProgs = [])
      (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CoreCombinedInsStep percProgId poolKey maxFrontBps (poolStateOf s a.market a.pool)
        (poolStateOf s' a.market a.pool)
  | core {sg : List Pubkey} {op : LiveOp} {m1 m2 : ChainAcct} {S : Nat}
      (hRec : CoreLiveOpRecord op sg m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero)
      (hNoSig : poolKey ∉ sg)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CoreCombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S,
          decide (acctMktStatus m2 = STATUS_RESOLVED))

/-- Every record-carrying Core step converts to a combined step. -/
theorem coreCombinedInsStep_combinedInsStep {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {a b : Nat × Nat × Nat × Bool}
    (h : CoreCombinedInsStep percProgId poolKey maxFrontBps a b) :
    CombinedInsStep percProgId poolKey maxFrontBps a b := by
  cases h with
  | modDeposit room hi kind run parse pool core init layout link contract =>
      exact .modDeposit room hi kind run parse pool core init layout link contract
  | modWithdraw room hi kind run parse pool core own len magic mktId burn layout link contract =>
      exact .modWithdraw room hi kind run parse pool core own len magic mktId burn layout link
        contract
  | core hRec hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
      exact .coreMktStep (mktInsStepLaw_of_any_core_liveOp _ hRec) hL1 hL2 hAuthEq hPoolNZ hNoSig
        hMaxBps

/-- Core plus Insurance traces, snoc-built over the combined pool states. -/
inductive CoreCombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | refl (a : Nat × Nat × Nat × Bool) : CoreCombinedInsTrace percProgId poolKey maxFrontBps a a
  | snoc {a b c : Nat × Nat × Nat × Bool}
      (tr : CoreCombinedInsTrace percProgId poolKey maxFrontBps a b)
      (h : CoreCombinedInsStep percProgId poolKey maxFrontBps b c) :
      CoreCombinedInsTrace percProgId poolKey maxFrontBps a c

/-- A record-carrying trace converts to a combined trace. -/
theorem coreCombinedInsTrace_combinedInsTrace {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {a b : Nat × Nat × Nat × Bool}
    (h : CoreCombinedInsTrace percProgId poolKey maxFrontBps a b) :
    CombinedInsTrace percProgId poolKey maxFrontBps a b := by
  induction h with
  | refl => exact Star.refl _
  | snoc _ hStep ih => exact Star.snoc ih (coreCombinedInsStep_combinedInsStep hStep)

/-- Unconditional Core plus Insurance refinement: no step law is assumed for Core. -/
theorem coreCombinedInsTrace_refines_insPoolTrace {percProgId poolKey : Pubkey}
    {maxFrontBps : Nat} {a b : Nat × Nat × Nat × Bool}
    (hTr : CoreCombinedInsTrace percProgId poolKey maxFrontBps a b)
    (hPreResF : a.2.2.2 = true → a.2.1 = 0) : InsPoolTrace maxFrontBps a b :=
  combinedInsTrace_refines_insPoolTrace (coreCombinedInsTrace_combinedInsTrace hTr) hPreResF

/-- The resolved-state fronted-zero corollary, discharged for all Core LiveOps. -/
theorem coreCombinedInsTrace_res_implies_f_zero {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {a b : Nat × Nat × Nat × Bool}
    (hTr : CoreCombinedInsTrace percProgId poolKey maxFrontBps a b)
    (hPreResF : a.2.2.2 = true → a.2.1 = 0) (hRes : b.2.2.2 = true) : b.2.1 = 0 :=
  insPoolTrace_res_implies_f_zero (coreCombinedInsTrace_refines_insPoolTrace hTr hPreResF) hPreResF
    hRes

/-- Byte function for the concrete witness market accounts below. -/
private def witByte (ins front : UInt64) (bps : UInt16) (st : UInt8) (i : Nat) : UInt8 :=
  if i = 0 then 0x4D
  else if i = 1 then 0x4B
  else if i = 2 then 0x54
  else if i = 3 then 0x50
  else if i = 4 then st
  else if i = 6 then bps.toUInt8
  else if i = 7 then (bps >>> 8).toUInt8
  else if i = 368 then 1
  else if 184 ≤ i ∧ i < 192 then (ins >>> UInt64.ofNat (8 * (i - 184))).toUInt8
  else if 360 ≤ i ∧ i < 368 then (front >>> UInt64.ofNat (8 * (i - 360))).toUInt8
  else 0

private def witAcct (owner : Pubkey) (ins front : UInt64) (bps : UInt16) (st : UInt8) :
    ChainAcct :=
  ⟨Pubkey.zero, owner, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 => witByte ins front bps st j.val), false⟩

private theorem wit_read_any (owner : Pubkey) (ins front : UInt64) (bps : UInt16)
    (st : UInt8) (i : Nat) :
    byteArrayRead (witAcct owner ins front bps st).data i = witByte ins front bps st i := by
  by_cases hi : i < 464
  · unfold witAcct byteArrayRead
    have hsz : (ByteArray.mk (Array.ofFn fun j : Fin 464 =>
        witByte ins front bps st j.val)).size = 464 := by
      simp [ByteArray.size]
    simp only [hsz, hi, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp [hi])
  · have e0 : i ≠ 0 := by omega
    have e1 : i ≠ 1 := by omega
    have e2 : i ≠ 2 := by omega
    have e3 : i ≠ 3 := by omega
    have e4 : i ≠ 4 := by omega
    have e6 : i ≠ 6 := by omega
    have e7 : i ≠ 7 := by omega
    have e368 : i ≠ 368 := by omega
    have e184 : ¬ (184 ≤ i ∧ i < 192) := by omega
    have e360 : ¬ (360 ≤ i ∧ i < 368) := by omega
    have h0 : witByte ins front bps st i = 0 := by
      simp [witByte, e0, e1, e2, e3, e4, e6, e7, e368, e184, e360]
    have hsz : (witAcct owner ins front bps st).data.size = 464 := by
      simp [witAcct, ByteArray.size]
    unfold byteArrayRead
    simp only [hsz, show ¬ i < 464 from hi, ↓reduceDIte, h0]

/-- Witness accounts are live market accounts. -/
theorem witAcct_isLiveMktAcct (owner : Pubkey) (ins front : UInt64) (bps : UInt16)
    (st : UInt8) : isLiveMktAcct owner (witAcct owner ins front bps st) := by
  refine ⟨rfl, ?_, ?_⟩
  · have h464 : MktOff.size.toNat = 464 := rfl
    rw [h464]
    simp [witAcct, ByteArray.size]
  · simp [acctMagic, byteArrayReadU32, wit_read_any, witByte, MAGIC_MARKET]

/-- Concrete fronting witness: insurance 1000 and fronted 100 become 900 and 200
under the 5000 bps cap, from `realizeWinnerPnl` fronting in a settle. -/
theorem witness_realizeWinnerPnlFronting_mktInsStepLaw :
    MktInsStepLaw Pubkey.zero []
      (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)
      (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) := by
  have hS1 : acctMktStatus (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hS2 : acctMktStatus (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hI1 : (acctMktInsurance (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      1000 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hI2 : (acctMktInsurance (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      900 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hF1 : (acctMktInsFronted (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      100 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hF2 : (acctMktInsFronted (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      200 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hB1 : (acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      5000 := by
    simp only [acctMktMaxFrontBps, byteArrayReadU16, wit_read_any,
      show MktOff.maxFrontBps.toNat = 6 from rfl]
    decide
  have hB2 : acctMktMaxFrontBps (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) =
      acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) := by
    simp only [acctMktMaxFrontBps, byteArrayReadU16, wit_read_any,
      show MktOff.maxFrontBps.toNat = 6 from rfl]
    decide
  apply mktInsStepLaw_of_insSettleShape
  refine insSettleShape_front (A := 100) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hS2, hS1]
  · rw [hI2, hI1]
  · rw [hF2, hF1]
  · exact hB2
  · intro hres
    rw [hS1] at hres
    exact absurd hres (by decide)
  · rw [hF2, hI2, hB1]
    decide

/-- Concrete repay witness: a loser credit of 100 repays fronted 200 to 100. -/
theorem witness_creditMarketFromLoser_mktInsStepLaw :
    MktInsStepLaw Pubkey.zero []
      (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)
      (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) := by
  have hS1 : acctMktStatus (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hS2 : acctMktStatus (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hI1 : (acctMktInsurance (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      900 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hI2 : (acctMktInsurance (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      1000 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hF1 : (acctMktInsFronted (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      200 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hF2 : (acctMktInsFronted (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      100 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hB2 : acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) =
      acctMktMaxFrontBps (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) := by
    simp only [acctMktMaxFrontBps, byteArrayReadU16, wit_read_any,
      show MktOff.maxFrontBps.toNat = 6 from rfl]
    decide
  apply mktInsStepLaw_of_insSettleShape
  refine insSettleShape_repay (R := 100) ?_ ?_ ?_ ?_
  · rw [hS2, hS1]
  · rw [hI2, hI1]
  · rw [hF2, hF1]
  · exact hB2

/-- Concrete write-off witness: a buffer charge repays 100 and flips to wind-down. -/
theorem witness_writeOffShortfall_mktInsStepLaw :
    MktInsStepLaw Pubkey.zero []
      (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)
      (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN) := by
  have hSA : acctMktStatus (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hSM : acctMktStatus (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) =
      STATUS_ACTIVE := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hSW : acctMktStatus (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN) =
      STATUS_WINDDOWN := by
    simp only [acctMktStatus, wit_read_any,
      show MktOff.status.toNat = 4 from rfl]
    decide
  have hI1 : (acctMktInsurance (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      900 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hI2 : (acctMktInsurance (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      1000 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hF1 : (acctMktInsFronted (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE)).toNat =
      200 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hF2 : (acctMktInsFronted (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE)).toNat =
      100 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hB2 : acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) =
      acctMktMaxFrontBps (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) := by
    simp only [acctMktMaxFrontBps, byteArrayReadU16, wit_read_any,
      show MktOff.maxFrontBps.toNat = 6 from rfl]
    decide
  have hI3 : (acctMktInsurance (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN)).toNat =
      1000 := by
    simp only [acctMktInsurance, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insurance.toNat = 184 from rfl]
    decide
  have hF3 : (acctMktInsFronted (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN)).toNat =
      100 := by
    simp only [acctMktInsFronted, byteArrayReadU64, byteArrayReadU32, wit_read_any,
      show MktOff.insFronted.toNat = 360 from rfl]
    decide
  have hB3 : acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN) =
      acctMktMaxFrontBps (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) := by
    simp only [acctMktMaxFrontBps, byteArrayReadU16, wit_read_any,
      show MktOff.maxFrontBps.toNat = 6 from rfl]
    decide
  apply mktInsStepLaw_of_insSettleShape
  refine insSettleShape_trans (m2 := witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) ?_ ?_
  · refine insSettleShape_repay (R := 100) ?_ ?_ ?_ ?_
    · rw [hSM, hSA]
    · rw [hI2, hI1]
    · rw [hF2, hF1]
    · exact hB2
  · refine insSettleShape_flip ?_ ?_ ?_ ?_ ?_
    · exact hSM
    · exact hSW
    · rw [hI3, hI2]
    · rw [hF3, hF2]
    · exact hB3

/-- The three witnesses are not vacuous: their accounts are live markets. -/
theorem witness_accounts_live :
    isLiveMktAcct Pubkey.zero (witAcct Pubkey.zero 1000 100 5000 STATUS_ACTIVE) ∧
    isLiveMktAcct Pubkey.zero (witAcct Pubkey.zero 900 200 5000 STATUS_ACTIVE) ∧
    isLiveMktAcct Pubkey.zero (witAcct Pubkey.zero 1000 100 5000 STATUS_WINDDOWN) :=
  ⟨witAcct_isLiveMktAcct .., witAcct_isLiveMktAcct .., witAcct_isLiveMktAcct ..⟩

end Percolator.Verify.TypedInsCoreLiveOpsLaw

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsCoreLiveOpsLaw."
