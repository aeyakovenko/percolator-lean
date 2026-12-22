import Percolator.Core.Proofs.LiquidateDslNVFixM0
import LeanSVM.Verify.Hygiene

/-!
# Op 12 Mode 0 non-vacuity (`LiquidateMode0BankruptcySafetyNV`)

Two concrete transactions, checked by kernel evaluation of the whole transaction (`decide +kernel`):

* arm A: the shortfall is covered by the sibling leg's `lockedMm` (`#336` waterfall), so the buffer is
  untouched and only the sibling lock shrinks;
* arm F4: no sibling lock exists, so the buffer absorbs the shortfall and the market winds down.
-/

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels

/-- Field-wise `Leg` equality (the derived `DecidableEq Pubkey` does not reduce in the kernel). -/
def legEqb (a b : Leg) : Bool :=
  a.active == b.active && a.side == b.side && a.bankruptMark == b.bankruptMark &&
  a.postOracle == b.postOracle && a.marketId == b.marketId && a.market.w0 == b.market.w0 &&
  a.market.w1 == b.market.w1 && a.market.w2 == b.market.w2 && a.market.w3 == b.market.w3 &&
  a.rawBasis == b.rawBasis && a.entryK == b.entryK && a.posPnl == b.posPnl &&
  a.cachedMm == b.cachedMm && a.cachedIm == b.cachedIm &&
  a.lastRefreshSlot == b.lastRefreshSlot && a.lockedMm == b.lockedMm

theorem eq_of_legEqb {a b : Leg} (h : legEqb a b = true) : a = b := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _⟩, _, _, _, _, _, _, _⟩ := b
  simp only [legEqb, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Leg.mk.injEq, Pubkey.mk.injEq]
  simp only [and_assoc] at h ⊢
  exact h

private def checkA (c' : Chain) : Bool :=
  match c'.accts liqDexK, c'.accts liqMktK, c'.accts liqPflK, c'.accts liqVaultK, c'.accts liqDestK with
  | some d, some m, some p, some v, some lt =>
    decide ((Dex.readBytes d.data).vaultBalance = (Dex.readBytes liqDexA.data).vaultBalance) &&
    decide (v.splAmount = liqVaultA.splAmount) && decide (lt.splAmount = liq0DestAcct.splAmount) &&
    decide ((Market.readBytes m.data).status = STATUS_ACTIVE) &&
    decide ((Market.readBytes m.data).oiLong < (Market.readBytes liqMktA.data).oiLong) &&
    decide ((Market.readBytes m.data).buffer = (Market.readBytes liqMktA.data).buffer) &&
    decide ((Market.readBytes m.data).insurance = (Market.readBytes liqMktA.data).insurance) &&
    decide (ADL_MIN ≤ (Market.readBytes m.data).adlLong) &&
    decide (ADL_MIN ≤ (Market.readBytes m.data).adlShort) &&
    decide ((PortfolioHeader.readBytes p.data).capital = 0) &&
    decide ((legAt p.data 0).rawBasis = 0) && decide ((legAt p.data 0).active = 0) &&
    decide ((legAt p.data 1).lockedMm < (legAt liqPflA.data 1).lockedMm) &&
    legEqb { legAt p.data 1 with lockedMm := (legAt liqPflA.data 1).lockedMm } (legAt liqPflA.data 1)
  | _, _, _, _, _ => false

private def checkF4 (c' : Chain) : Bool :=
  match c'.accts liqDexK, c'.accts liqMktK, c'.accts liqPflK with
  | some _, some m, some p =>
    decide ((Market.readBytes m.data).status = STATUS_WINDDOWN) &&
    decide (0 < (Market.readBytes m.data).buffer) &&
    decide ((Market.readBytes m.data).buffer < (Market.readBytes liqMktF4.data).buffer) &&
    decide ((Market.readBytes m.data).oiLong < (Market.readBytes liqMktF4.data).oiLong) &&
    decide ((legAt p.data 0).rawBasis = 0)
  | _, _, _ => false

private theorem armA_run :
    (coreOk liqChainA liqPid liqMetasA [] (liquidateIx 0 0) &&
      checkA (runCore liqChainA liqPid liqMetasA [] (liquidateIx 0 0))) = true := by
  decide +kernel

private theorem armF4_run :
    (coreOk liqChainF4 liqPid liq0Metas [] (liquidateIx 0 0) &&
      checkF4 (runCore liqChainF4 liqPid liq0Metas [] (liquidateIx 0 0))) = true := by
  decide +kernel

theorem liquidateMode0BankruptcySafetyNV_proved : LiquidateMode0BankruptcySafetyNV := by
  obtain ⟨armA_ok, hA⟩ := Bool.and_eq_true_iff.mp armA_run
  obtain ⟨armF4_ok, hF⟩ := Bool.and_eq_true_iff.mp armF4_run
  unfold checkA at hA
  unfold checkF4 at hF
  split at hA
  case h_2 => exact absurd hA Bool.false_ne_true
  case h_1 dA' mA' pA' vA' ltA' hD hM hP hV hL =>
  split at hF
  case h_2 => exact absurd hF Bool.false_ne_true
  case h_1 dF4' mF4' pF4' hDF hMF hPF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA hF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := hA
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hF
  exact ⟨liqChainA, liqChainF4, liqPid, liqDexK, liqMktK, liqMkt2K, liqPflK, liqDestK, liqMintK,
    liqVaultK, liqDexA, liqMktA, liqPflA, liqVaultA, liq0DestAcct, dA', mA', pA', vA', ltA',
    liqMktF4, dF4', mF4', pF4', liqA_setup, liqA_vaultLive, by decide, rfl, rfl, rfl, rfl, rfl,
    by unfold dexSolvent; decide +kernel, by decide +kernel, armA_ok, hD, hM, hP, hV, hL, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, h13, eq_of_legEqb h14, liqF4_setup, liqF4_vaultLive, rfl,
    by decide +kernel, armF4_ok, hDF, hMF, hPF, f1, f2, f3, f4, f5⟩

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
