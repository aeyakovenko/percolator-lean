import Percolator.Verify.AbstractKernelSpecsMode0
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Verify.AbstractKernelSpecsMode0Settle

Kernel-pure footprints, C13/C14 ledger preservation (`DM`, `PflExact`), and Mode 0 cross-portfolio
exhaustion specs for `settleFirewallLossMode0`, `settleAndRefreshLegMode0`, and
`settleAndRefreshLegLiq` (`#336`).
-/
namespace Percolator.Verify.AbstractKernelSpecsMode0Settle

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition (MktGlobalInv)
open Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.PromiseCoreWaveHandlersTrade (DM LegMove PflExact pflExact_move legVal)
open Percolator.Verify.AbstractKernelSpecsMode0
  (drainSiblingLocksLoop_foot drainSiblingLocksLoop_spec sumOtherActiveLocksFrom)

/-! ### 1. `PflExact` Preservation Across `drainSiblingLocksLoop` -/

/-- Exact step-by-step `PflExact` preservation for `drainSiblingLocksLoop`: each step decrements
    one active leg's `lockedMm` and `PortfolioHeader.totalLockedMm` by the same `take`, leaving
    `active`, `side`, `cachedMm`, and `cachedIm` unchanged. -/
theorem drainSiblingLocksLoop_pflExact {d m p : Ptr} (pf : PFrame d m p)
    {skipIdx : UInt64} (hSkip : skipIdx.toNat < 8)
    (idx rem rem' : UInt64) {s s' : SvmState}
    (h : drainSiblingLocksLoop p skipIdx idx rem s = .ok rem' s')
    (hEx : PflExact (PortfolioHeader.read s p) fun j => Leg.read s (legPtrAt p (.ofNat j))) :
    PflExact (PortfolioHeader.read s' p) fun j => Leg.read s' (legPtrAt p (.ofNat j)) := by
  rw [drainSiblingLocksLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    exact (pure_ok_iff ..).mp h |>.2 ▸ hEx
  · rw [dite_eq_right hGe] at h
    have i8 : idx.toNat < 8 := Specs.lt8_of_not_ge hGe
    have hOfNatIdx : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    split at h
    · obtain ⟨act, sa, ha, h1⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hAct, hSa⟩ := (loadU8_ok_iff ..).mp ha
      rw [hSa] at h1
      split at h1
      · obtain ⟨lk, sl, hl, h2⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨hLk, hSl⟩ := (loadU64_ok_iff ..).mp hl
        rw [hSl] at h2
        let take : UInt64 := if rem < lk then rem else lk
        by_cases hTk : take > 0
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨_, sb, hb, h3⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨newTot, sc, hc, h4⟩ := (bind_ok_iff ..).mp h3
          obtain ⟨rem1, sr, hr, hTail⟩ := (bind_ok_iff ..).mp h4
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr] at hTail
          have fIdx := pf.leg i8
          obtain ⟨hReadIdxB, hWriteB⟩ := Leg.read_after_set_lockedMm (legPtrAt p idx) (lk - take) s sb fIdx.vl hb
          have hFitLk : ∀ g ∈ [({ off := Leg.lockedMmOff, size := 8 } : FieldSpan)],
              g.off.toNat + g.size.toNat ≤ Leg.size.toNat := fit1 (by decide)
          have hHB : PortfolioHeader.read sb p = PortfolioHeader.read s p :=
            PortfolioHeader.read_eq_of_structMemWrites fIdx.vp fIdx.vl hFitLk fIdx.pl hWriteB
          obtain ⟨tot0, st1, ht1, hc1⟩ := (bind_ok_iff ..).mp hc
          obtain ⟨hTot0, hSt1⟩ := (loadU64_ok_iff ..).mp ht1
          rw [hSt1] at hc1
          obtain ⟨newT, st2, ht2, hc2⟩ := (bind_ok_iff ..).mp hc1
          obtain ⟨hTkLeTot, hNewTEq, _, hSt2⟩ := (checkedSub64_ok_iff ..).mp ht2
          rw [hSt2] at hc2
          obtain ⟨_, sc', hwTot, hc3⟩ := (bind_ok_iff ..).mp hc2
          obtain ⟨_, hScEq⟩ := (pure_ok_iff ..).mp hc3
          rw [hScEq] at hTail
          obtain ⟨hReadHC, hWriteC⟩ :=
            PortfolioHeader.read_after_set_totalLockedMm p newT sb sc' fIdx.vp hwTot
          have hFitTot : ∀ g ∈ [({ off := PortfolioHeader.totalLockedMmOff, size := 8 } : FieldSpan)],
              g.off.toNat + g.size.toNat ≤ PortfolioHeader.size.toNat := fit1 (by decide)
          have hTot0Eq : tot0 = (PortfolioHeader.read s p).totalLockedMm :=
            hTot0.trans (congrArg PortfolioHeader.totalLockedMm hHB)
          have hTakeLeLk : take.toNat ≤ lk.toNat := by
            dsimp only [take]
            split
            · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
            · exact Nat.le_refl _
          have hLkEq : lk = (Leg.read s (legPtrAt p idx)).lockedMm := hLk
          have hActNe0 : (Leg.read s (legPtrAt p idx)).active ≠ 0 := by
            have hA : act = (Leg.read s (legPtrAt p idx)).active := hAct
            rw [← hA]
            exact bne_iff_ne.mp ‹_›
          have hExC : PflExact (PortfolioHeader.read sc' p) fun j => Leg.read sc' (legPtrAt p (.ofNat j)) := by
            refine pflExact_move i8 ?_ ?_ hEx
            · intro j hj hne
              have hj8 : (UInt64.ofNat j).toNat < 8 := Specs.ofNat_lt8 hj
              have fJ := pf.leg hj8
              have hNeU : UInt64.ofNat j ≠ idx := fun he => hne (by
                have := congrArg UInt64.toNat he
                rw [UInt64.toNat_ofNat_of_lt' (by change j < 2 ^ 64
                                                  omega)] at this
                exact this)
              have hC_B := Leg.read_eq_of_structMemWrites fJ.vl fIdx.vp hFitTot (spansDisjoint_symm fJ.pl) hWriteC
              have hDisj : spansDisjoint (legPtrAt p (UInt64.ofNat j)) Leg.size (legPtrAt p idx) Leg.size := by
                have hPi : (legPtrAt p idx).toNat = p.toNat + 144 + 104 * idx.toNat := by
                  have hV := pf.vp.2
                  have hSz : PflOff.size.toNat = 976 := by decide
                  simp only [legPtrAt, slotAddr, UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg]
                  omega
                have hPj : (legPtrAt p (UInt64.ofNat j)).toNat = p.toNat + 144 + 104 * j := by
                  have hV := pf.vp.2
                  have hSz : PflOff.size.toNat = 976 := by decide
                  simp only [legPtrAt, slotAddr, UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg,
                    UInt64.toNat_ofNat_of_lt' (by change j < 2 ^ 64
                                                  omega)]
                  omega
                have hL : Leg.size.toNat = 104 := rfl
                unfold spansDisjoint
                omega
              exact hC_B.trans (Leg.read_eq_of_structMemWrites fJ.vl fIdx.vl hFitLk hDisj hWriteB)
            · have hIdxC_B := Leg.read_eq_of_structMemWrites fIdx.vl fIdx.vp hFitTot (spansDisjoint_symm fIdx.pl) hWriteC
              rw [hOfNatIdx, hIdxC_B, hReadIdxB, hReadHC, hHB, hNewTEq, hTot0Eq]
              have hSubTot : ((PortfolioHeader.read s p).totalLockedMm - take).toNat =
                  (PortfolioHeader.read s p).totalLockedMm.toNat - take.toNat :=
                UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hTot0Eq ▸ hTkLeTot))
              have hSubLk : (lk - take).toNat = lk.toNat - take.toNat :=
                UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hTakeLeLk)
              refine ⟨?_, ?_, ?_, ?_⟩
              · dsimp only
                simp only [legVal, ite_eq_right hActNe0, hSubTot, hSubLk]
                rw [← hLkEq]
                intro hLe
                omega
              · exact fun _ => rfl
              · exact fun _ => rfl
              · intro hFlat h1
                have h0 := hFlat h1
                refine ⟨h0.1, h0.2.1, UInt64.toNat_inj.mp ?_⟩
                change (lk - take).toNat = 0
                have hLk0 : lk.toNat = 0 := by
                  rw [hLkEq, h0.2.2]
                  rfl
                rw [hSubLk, hLk0]
                omega
          exact drainSiblingLocksLoop_pflExact pf hSkip (idx + 1) rem1 rem' hTail hExC
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨rem1, _, hr, hTail⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr] at hTail
          exact drainSiblingLocksLoop_pflExact pf hSkip (idx + 1) rem1 rem' hTail hEx
      · obtain ⟨rem1, _, hr, hTail⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
        rw [hSr] at hTail
        exact drainSiblingLocksLoop_pflExact pf hSkip (idx + 1) rem1 rem' hTail hEx
    · obtain ⟨rem1, _, hr, hTail⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
      rw [hSr] at hTail
      exact drainSiblingLocksLoop_pflExact pf hSkip (idx + 1) rem1 rem' hTail hEx
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  all_goals
    have i8 := Specs.lt8_of_not_ge hGe
    have e := Specs.succ_toNat i8
    have hmax : MAX_LEGS.toNat = 8 := rfl
    change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
    omega

/-! ### 2. Mode 0 Firewall & `settleAndRefreshLegMode0` Footprints -/

theorem settleFirewallLossMode0_foot {d m p slotIdx pos loss : UInt64} {r : UInt64 × UInt64}
    {s t : SvmState} (hi : slotIdx < MAX_LEGS)
    (h : settleFirewallLossMode0 d m p slotIdx pos loss s = .ok r t) :
    SymFrame (CoreW BankruptW d m p) s t ∧ StackStep s t 0 := by
  unfold settleFirewallLossMode0 at h
  svm_symexec +split h using [@writeOffShortfall_foot, creditMarketFromLoser_foot, drainSiblingLocksLoop_foot]
  all_goals foot_done

theorem settleAndRefreshLegMode0_foot {d m p i cur r : UInt64} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 96 ≤ s.stackSp.toNat)
    (h : settleAndRefreshLegMode0 d m p i cur s = .ok r t) :
    SymFrame (CoreW BankruptW d m p) s t ∧ StackStep s t 96 := by
  unfold settleAndRefreshLegMode0 at h
  svm_symexec +split h using [mulDiv64Sat_foot, mulDiv64CeilSat_foot, creditSatGain_foot,
    settleFirewallLossMode0_foot, realizeWinnerPnl_foot, syncLegMargins_foot]
  all_goals foot_done

theorem settleAndRefreshLegLiq_foot {d m p i cur r : UInt64} {ab : Bool} {s t : SvmState}
    (hi : i < MAX_LEGS) (hr : 96 ≤ s.stackSp.toNat)
    (h : settleAndRefreshLegLiq d m p i cur ab s = .ok r t) :
    SymFrame (CoreW (bif ab then BankruptW else SolventW) d m p) s t ∧ StackStep s t 96 := by
  cases ab
  · exact settleAndRefreshLeg_foot hi hr h
  · exact settleAndRefreshLegMode0_foot hi hr h

/-! ### 3. `settleFirewallLossMode0` & `settleAndRefreshLegMode0` Accounting + C13/C14 + `#336` Spec -/

private def drainStep (p slotIdx rem3 : UInt64) : SolanaM UInt64 :=
  if rem3 > 0 then drainSiblingLocksLoop p slotIdx 0 rem3 else pure 0

private def sflMode0Model (d m p : Ptr) (slotIdx posPnl loss : UInt64) : SolanaM (UInt64 × UInt64) := do
  let lp := legPtrAt p slotIdx
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let rem3 := ((loss - pb) - fd) - ld
  let sfAfterSib ← drainStep p slotIdx rem3
  let sibDeb := rem3 - sfAfterSib
  let writeOff ← writeOffShortfall d m sfAfterSib true
  if writeOff > 0 then
    if (← Market.get_status m) == STATUS_ACTIVE && (← Market.get_buffer m) == 0 then
      Market.set_status m STATUS_WINDDOWN
  capStep d m (fd + ld + sibDeb)
  return (posPnl - pb, rem3)

private theorem ite_bind_gen {α β : Type} (c : Prop) [Decidable c]
    (A B : SolanaM α) (k : α → SolanaM β) :
    ((if c then A else B) >>= k) = (if c then A >>= k else B >>= k) := by
  by_cases hc : c
  · simp [hc]
  · simp [hc]

private theorem sflMode0_eq_model (d m p : Ptr) (slotIdx posPnl loss : UInt64) :
    settleFirewallLossMode0 d m p slotIdx posPnl loss = sflMode0Model d m p slotIdx posPnl loss := by
  unfold settleFirewallLossMode0 sflMode0Model drainStep burnStep freeStep lockStep capStep
  simp only [ite_bind_gen, bind_assoc, pure_bind]

/-- Complete Mode 0 firewall spec:
    - C13 `bucketSum`, `vaultBalance`, `MktPnlSolvent`, `MktRel` (with `badDebt` trace),
    - C14 `PflExact` preservation across `lockStep` + `drainSiblingLocksLoop`,
    - `#336` exact `writeOff = rem3 - sumOtherActiveLocksFrom s p slotIdx 0`,
      `buffer' = buffer - min(writeOff, buffer)`, `insurance` monotonicity,
      `0 < writeOff → capital = 0 ∧ ∀ active k, lockedMm = 0`, and sibling leg framing! -/
theorem settleFirewallLossMode0_spec {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (posPnl loss : UInt64)
    {s s' : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (h : settleFirewallLossMode0 d m p slotIdx posPnl loss s = .ok ret s') :
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    let rem3 := ((loss - pb) - fd) - ld
    let writeOffNat := rem3.toNat - sumOtherActiveLocksFrom s p slotIdx 0
    ret.1 = posPnl - pb ∧ ret.2 = rem3 ∧
    s'.stackSp = s.stackSp ∧
    (∃ D' M' H' L',
      Dex.read s' d = D' ∧ Market.read s' m = M' ∧
      PortfolioHeader.read s' p = H' ∧ Leg.read s' (legPtrAt p slotIdx) = L' ∧
      H'.magic = H.magic ∧ H'.dex = H.dex ∧ H'.capital = H.capital - fd ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
      D'.totalRewards = D.totalRewards ∧
      M'.totalPosPnl = M.totalPosPnl - pb ∧
      M'.buffer.toNat = M.buffer.toNat - Nat.min writeOffNat M.buffer.toNat ∧
      M.insurance ≤ M'.insurance ∧
      (M.insFronted = 0 → M'.insurance = M.insurance) ∧
      (MktPnlSolvent M → MktPnlSolvent M') ∧
      MktRel D D' M M' (writeOffNat = 0) ∧
      (rem3 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0) ∧
      (0 < writeOffNat →
        H'.capital = 0 ∧
        ∀ k < 8, (Leg.read s' (legPtrAt p (UInt64.ofNat k))).active ≠ 0 →
          (Leg.read s' (legPtrAt p (UInt64.ofNat k))).lockedMm = 0)) ∧
    (L.active ≠ 0 →
      PflExact H (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
      PflExact (PortfolioHeader.read s' p) (fun j => Leg.read s' (legPtrAt p (.ofNat j)))) ∧
    (∀ k < 8, k ≠ slotIdx.toNat →
      let l0 := Leg.read s (legPtrAt p (UInt64.ofNat k))
      let l1 := Leg.read s' (legPtrAt p (UInt64.ofNat k))
      (l0.active = 0 → l1 = l0) ∧ l1.lockedMm ≤ l0.lockedMm ∧
      { l1 with lockedMm := l0.lockedMm } = l0) := by
  have hSpFinal : s'.stackSp = s.stackSp := by
    have hF := (settleFirewallLossMode0_foot (UInt64.lt_iff_toNat_lt.mpr hi) h).2
    exact UInt64.toNat_inj.mp (Nat.le_antisymm hF.2 hF.1)
  have f := pf.leg hi
  have c0 : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sflMode0_eq_model, sflMode0Model] at h
  obtain ⟨_, s1, hBurn, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨M1, c1, hM1Eq, hpbLe⟩ := burnStep_spec f _ c0 hBurn
  obtain ⟨fc, s1a, hFc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hFcEq, hS1a⟩ := (loadU64_ok_iff ..).mp hFc
  rw [hS1a] at h
  have hFcH : fc = H.capital := hFcEq.trans (congrArg PortfolioHeader.capital c1.rh)
  subst hFcH
  obtain ⟨_, s2, hFree, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨H2, c2, hH2Eq⟩ := freeStep_spec f _ _ c1 rfl hFree
  obtain ⟨ll, s2a, hLl, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hLlEq, hS2a⟩ := (loadU64_ok_iff ..).mp hLl
  rw [hS2a] at h
  have hLlL : ll = L.lockedMm := hLlEq.trans (congrArg Leg.lockedMm c2.rl)
  subst hLlL
  obtain ⟨_, s3, hLock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨H3, L3, c3, hH3Eq, hL3Eq, hLdLe⟩ := lockStep_spec f _ _ c2 rfl hLock
  have hOth3 : ∀ k < 8, k ≠ slotIdx.toNat →
      Leg.read s3 (legPtrAt p (UInt64.ofNat k)) = Leg.read s (legPtrAt p (UInt64.ofNat k)) := by
    intro k hk hne
    exact Ctx.other_leg pf hi (Specs.ofNat_lt8 hk) (Specs.ofNat_ne hk hne).symm c3
  have hSum3 : sumOtherActiveLocksFrom s3 p slotIdx 0 = sumOtherActiveLocksFrom s p slotIdx 0 := by
    unfold sumOtherActiveLocksFrom
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk8 : k < 8 := by
      have := List.mem_range.mp hk
      omega
    dsimp only
    by_cases hks : 0 + k = slotIdx.toNat
    · simp [hks]
    · simp only [Nat.zero_add] at hks ⊢
      rw [ite_eq_right hks, ite_eq_right hks, hOth3 k hk8 hks]
  let pb : UInt64 := if loss < posPnl then loss else posPnl
  let fd : UInt64 := if loss - pb < H.capital then loss - pb else H.capital
  let ld : UInt64 := if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm
  let rem3 : UInt64 := ((loss - pb) - fd) - ld
  have hEx3 : L.active ≠ 0 →
      PflExact H (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
      PflExact H3 (fun j => Leg.read s3 (legPtrAt p (.ofNat j))) := by
    intro hAct hEx0
    have hLdLeL : ld.toNat ≤ L.lockedMm.toNat := by
      dsimp only [ld]
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    have hSubL : (L.lockedMm - ld).toNat = L.lockedMm.toNat - ld.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLdLeL)
    have hMove : LegMove H H3 L L3 := by
      rw [hH3Eq, hH2Eq, hL3Eq]
      refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_⟩
      · dsimp only
        simp only [legVal, ite_eq_right hAct]
        intro hLe
        have hSubH : (H.totalLockedMm - ld).toNat = H.totalLockedMm.toNat - ld.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hLdLeL hLe))
        change (H.totalLockedMm - ld).toNat + L.lockedMm.toNat =
          H.totalLockedMm.toNat + (L.lockedMm - ld).toNat
        rw [hSubH, hSubL]
        omega
      · intro hFl h1
        have h0 := hFl h1
        refine ⟨h0.1, h0.2.1, UInt64.toNat_inj.mp ?_⟩
        change (L.lockedMm - ld).toNat = 0
        have hL0 : L.lockedMm.toNat = 0 := by
          rw [h0.2.2]
          rfl
        rw [hSubL, hL0]
        omega
    refine pflExact_move hi (fun j hj hne => hOth3 j hj hne) ?_ hEx0
    rw [UInt64.ofNat_toNat, hL, c3.rl]
    exact hMove
  obtain ⟨sfAfterSib, s4, hDrain, h⟩ := (bind_ok_iff ..).mp h
  unfold drainStep at hDrain
  have hS4 :
      sfAfterSib.toNat = rem3.toNat - sumOtherActiveLocksFrom s p slotIdx 0 ∧
      sfAfterSib.toNat ≤ rem3.toNat ∧
      Dex.read s4 d = D ∧ Market.read s4 m = M1 ∧
      (PortfolioHeader.read s4 p).magic = H.magic ∧
      (PortfolioHeader.read s4 p).dex = H.dex ∧
      (PortfolioHeader.read s4 p).capital = H.capital - fd ∧
      Leg.read s4 (legPtrAt p slotIdx) = L3 ∧
      (L.active ≠ 0 →
        PflExact H (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
        PflExact (PortfolioHeader.read s4 p) (fun j => Leg.read s4 (legPtrAt p (.ofNat j)))) ∧
      (∀ k < 8, k ≠ slotIdx.toNat →
        let l0 := Leg.read s (legPtrAt p (UInt64.ofNat k))
        let l1 := Leg.read s4 (legPtrAt p (UInt64.ofNat k))
        (l0.active = 0 → l1 = l0) ∧ l1.lockedMm ≤ l0.lockedMm ∧
        { l1 with lockedMm := l0.lockedMm } = l0) ∧
      (0 < sfAfterSib.toNat → ∀ k < 8, k ≠ slotIdx.toNat →
        (Leg.read s4 (legPtrAt p (UInt64.ofNat k))).active ≠ 0 →
        (Leg.read s4 (legPtrAt p (UInt64.ofNat k))).lockedMm = 0) := by
    by_cases hRemPos : rem3 > 0
    · rw [ite_eq_left hRemPos] at hDrain
      obtain ⟨hSfNat, hSfLe, _, hD4, hM4, hH4, hL4, _, hLegs4⟩ :=
        drainSiblingLocksLoop_spec pf hi 0 rem3 sfAfterSib c3.rd c3.rm c3.rh c3.rl hDrain
      have hEx4 : L.active ≠ 0 →
          PflExact H (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
          PflExact (PortfolioHeader.read s4 p) (fun j => Leg.read s4 (legPtrAt p (.ofNat j))) :=
        fun hA hE => drainSiblingLocksLoop_pflExact pf hi 0 rem3 sfAfterSib hDrain (c3.rh ▸ hEx3 hA hE)
      refine ⟨hSum3 ▸ hSfNat, hSfLe, hD4, hM4, by rw [hH4, hH3Eq, hH2Eq],
        by rw [hH4, hH3Eq, hH2Eq], by rw [hH4, hH3Eq, hH2Eq], hL4, hEx4, ?_, ?_⟩
      · intro k hk hne
        have hLk := hLegs4 k hk
        rw [hOth3 k hk hne] at hLk
        exact ⟨hLk.2.1, hLk.2.2.1, hLk.2.2.2.1⟩
      · intro hPos k hk hne hAct4
        have hLk := hLegs4 k hk
        have hActEq : (Leg.read s4 (legPtrAt p (UInt64.ofNat k))).active =
            (Leg.read s3 (legPtrAt p (UInt64.ofNat k))).active := by
          have := congrArg Leg.active hLk.2.2.2.1
          exact this
        exact hLk.2.2.2.2 hPos (Nat.zero_le _) hne (hActEq ▸ hAct4)
    · rw [ite_eq_right hRemPos] at hDrain
      obtain ⟨hSf0, hS4Eq⟩ := (pure_ok_iff ..).mp hDrain
      have hRem0 : rem3 = 0 := u64_eq_zero_of_not_pos hRemPos
      rw [hSf0, hS4Eq]
      refine ⟨by rw [hRem0]; simp, by rw [hRem0]; exact Nat.le_refl _, c3.rd, c3.rm,
        by rw [c3.rh, hH3Eq, hH2Eq], by rw [c3.rh, hH3Eq, hH2Eq], by rw [c3.rh, hH3Eq, hH2Eq],
        c3.rl, fun hA hE => c3.rh ▸ hEx3 hA hE, ?_, fun hPos => by
          have h0 : (0 : UInt64).toNat = 0 := rfl
          omega⟩
      intro k hk hne
      rw [hOth3 k hk hne]
      refine ⟨fun _ => rfl, UInt64.le_refl _, ?_⟩
      cases Leg.read s (legPtrAt p (UInt64.ofNat k))
      rfl
  obtain ⟨hSfNat, hSfLe, hD4, hM4, hH4Mag, hH4Dex, hH4Cap, hL4, hEx4, hLegs4, hZeroSib4⟩ := hS4
  have c4 : Ctx s4 s4 d m p (legPtrAt p slotIdx) D M1 (PortfolioHeader.read s4 p) L3 :=
    ⟨hD4, hM4, rfl, hL4, MemStackOr.refl _ _⟩
  obtain ⟨writeOff, s5, hWo, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hWoEq, _, D5, M5, c5, hD5Eq, hM5Eq, hb5, hv5, hs5, hi5, hd5⟩ :=
    writeOff_unified f sfAfterSib writeOff true c4 hWo
  rw [hWoEq] at h
  have hAfterWd : ∃ (s6 : SvmState) (M6 : Market),
      Ctx s4 s6 d m p (legPtrAt p slotIdx) D5 M6 (PortfolioHeader.read s4 p) L3 ∧
      M6.totalPosPnl = M5.totalPosPnl ∧ M6.buffer = M5.buffer ∧
      M6.insurance = M5.insurance ∧ M6.insFronted = M5.insFronted ∧
      M6.realizedPool = M5.realizedPool ∧ M6.cumRepaid = M5.cumRepaid ∧
      (MktPnlSolvent M5 → MktPnlSolvent M6) ∧
      MktRel D D5 M1 M6 (sfAfterSib = 0) ∧
      (do
        capStep d m (fd + ld + (rem3 - sfAfterSib))
        return (posPnl - pb, rem3)) s6 = .ok ret s' := by
    have hRel5 : MktRel D D5 M1 M5 (sfAfterSib = 0) := by
      refine ⟨fun hI => ?_, by rw [hD5Eq, hM5Eq]; rfl, fun hz => ?_, .inl (by rw [hM5Eq]), hi5,
        ⟨sfAfterSib, id, by rw [hM5Eq], by rw [hM5Eq]⟩, ?_⟩
      · rw [hM5Eq]
        exact credit_mkt_inv_spec hI
      · rw [hM5Eq, hz]
        simp [minU_zero_left]
      · by_cases hz : sfAfterSib = 0
        · rw [hD5Eq, hz]
          simp only [minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
          exact .refl _
        · exact hd5.mono fun _ hk => Or.inr (Or.inr ⟨hk, hz⟩)
    by_cases hWoPos : sfAfterSib > 0
    · rw [ite_eq_left hWoPos] at h
      obtain ⟨st5, sa5, hSt5, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hSt5Eq, hSa5⟩ := (loadU8_ok_iff ..).mp hSt5
      rw [hSa5] at h
      obtain ⟨bf5, sb5, hBf5, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hBf5Eq, hSb5⟩ := (loadU64_ok_iff ..).mp hBf5
      rw [hSb5] at h
      by_cases hFlip : ((st5 == STATUS_ACTIVE) && (bf5 == 0)) = true
      · rw [ite_eq_left hFlip] at h
        obtain ⟨_, s6, hSetSt, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hRead6, hWrite6⟩ := Market.read_after_set_status m STATUS_WINDDOWN s5 s6 f.vm hSetSt
        have c6 : Ctx s4 s6 d m p (legPtrAt p slotIdx) D5 { M5 with status := STATUS_WINDDOWN }
            (PortfolioHeader.read s4 p) L3 :=
          c5.wM f (by decide) (by decide) (c5.rm ▸ hRead6) hWrite6
        have hAct5 : M5.status = STATUS_ACTIVE := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hFlip
          exact (hSt5Eq.trans (congrArg Market.status c5.rm)).symm.trans hFlip.1
        refine ⟨s6, { M5 with status := STATUS_WINDDOWN }, c6, rfl, rfl, rfl, rfl, rfl, rfl, id,
          ⟨fun hI => ?_, hRel5.keys, fun hz => absurd hz (UInt64.pos_iff_ne_zero.mp hWoPos),
            hRel5.mono.trans (.inr ⟨hAct5, rfl⟩),
            hRel5.ins.trans (.setStatus (fun e => absurd (hAct5.symm.trans e) (by decide)) (by decide)),
            hRel5.badDebt, hRel5.dex⟩, h⟩
        have v := hRel5.inv hI
        exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
          fun hw => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from hw) (by decide)⟩
      · rw [ite_eq_right hFlip] at h
        exact ⟨s5, M5, c5, rfl, rfl, rfl, rfl, rfl, rfl, id, hRel5, h⟩
    · rw [ite_eq_right hWoPos] at h
      exact ⟨s5, M5, c5, rfl, rfl, rfl, rfl, rfl, rfl, id, hRel5, h⟩
  obtain ⟨s6, M6, c6, hM6Pnl, hM6Buf, hM6Ins, hM6Fr, hM6Rp, _, hM6Sol, hRel6, h⟩ := hAfterWd
  obtain ⟨_, s7, hCap, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨D7, M7, c7, _, hD7Eq, hM7Eq, hb7, hv7, hs7, hi7, hd7⟩ := capStep_spec f _ c6 hCap
  obtain ⟨hRetEq, hS7Eq⟩ := (pure_ok_iff ..).mp h
  rw [← hS7Eq] at c7
  have c47 := c7
  have hBuf7 : M7.buffer.toNat = M.buffer.toNat - Nat.min (rem3.toNat - sumOtherActiveLocksFrom s p slotIdx 0) M.buffer.toNat := by
    rw [hM7Eq, hM6Buf, hM5Eq, hM1Eq]
    dsimp only
    have hMinLe : (minU sfAfterSib M.buffer).toNat ≤ M.buffer.toNat := by
      simp only [minU]
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    have hMinEq : (minU sfAfterSib M.buffer).toNat = Nat.min sfAfterSib.toNat M.buffer.toNat := by
      simp only [minU]
      split
      · exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›))).symm
      · exact (Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹_›))).symm
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hMinLe), hMinEq, hSfNat]
  have hIns7 : M.insurance ≤ M7.insurance ∧ (M.insFronted = 0 → M7.insurance = M.insurance) := by
    have hFr5 : M5.insFronted ≤ M.insFronted := by
      rw [hM5Eq, hM1Eq]
      dsimp only
      have hLe : (minU (minU sfAfterSib M.buffer) M.insFronted).toNat ≤ M.insFronted.toNat := by
        simp only [minU]
        split
        · rename_i hLt
          exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt)
        · exact Nat.le_refl _
      exact UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)]
        omega)
    have hIns5 : M.insurance ≤ M5.insurance := by
      have hI := hi5.mono
      rw [hM1Eq] at hI
      exact hI
    have hIns7ge5 : M5.insurance ≤ M7.insurance := by
      have hI := hi7.mono
      rw [hM6Ins] at hI
      exact hI
    refine ⟨UInt64.le_trans hIns5 hIns7ge5, fun hFr0 => ?_⟩
    have hM5Fr0 : M5.insFronted = 0 := UInt64.toNat_inj.mp (by
      have hLe := UInt64.le_iff_toNat_le.mp hFr5
      rw [hFr0] at hLe
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega)
    have hM6Fr0 : M6.insFronted = 0 := hM6Fr.trans hM5Fr0
    rw [hM7Eq, hM6Fr0, hM6Ins, hM5Eq, hM1Eq]
    dsimp only
    rw [hFr0]
    simp only [minU_zero_right, UInt64.add_zero]
  have hRel7 : MktRel D D7 M M7 ((rem3.toNat - sumOtherActiveLocksFrom s p slotIdx 0) = 0) := by
    have hSfEq0 : (rem3.toNat - sumOtherActiveLocksFrom s p slotIdx 0 = 0) ↔ sfAfterSib = 0 := by
      rw [← hSfNat]
      exact ⟨fun h => UInt64.toNat_inj.mp h, fun h => by rw [h]; rfl⟩
    rw [hSfEq0]
    have hRel17 : MktRel D D7 M1 M7 (sfAfterSib = 0) :=
      ⟨fun hI => by
          rw [hM7Eq]
          exact credit_mkt_inv_spec (hRel6.inv hI),
        (by rw [hD7Eq, hM7Eq]; rfl : settlementKeys D7 M7 = settlementKeys D5 M6).trans hRel6.keys,
        fun hz => by
          rw [hM7Eq, hM6Buf]
          exact hRel6.buf hz,
        hRel6.mono.trans (.inl (by rw [hM7Eq])),
        hRel6.ins.trans hi7,
        by
          obtain ⟨cB, hB1, hB2, hB3⟩ := hRel6.badDebt
          exact ⟨cB, hB1, (by rw [hM7Eq] : M7.buffer = M6.buffer).trans hB2,
            (by rw [hM7Eq] : M7.cumBadDebtPaid = M6.cumBadDebtPaid).trans hB3⟩,
        hRel6.dex.trans (hd7.mono fun _ hk => Or.inr (Or.inl hk))⟩
    have hM1M : M1 = { M with totalPosPnl := M.totalPosPnl - pb } := hM1Eq
    have hInv1 : MktGlobalInv M → MktGlobalInv M1 := by
      intro hI
      rw [hM1M]
      exact hI
    have hKeys1 : settlementKeys D M1 = settlementKeys D M := by
      rw [hM1M]
      rfl
    have hBuf1 : M1.buffer = M.buffer := by rw [hM1M]
    have hSt1 : M1.status = M.status := by rw [hM1M]
    have hIns1 : InsRel M M1 := .ofEq (by rw [hM1M])
    have hBad1 : M1.cumBadDebtPaid = M.cumBadDebtPaid := by rw [hM1M]
    refine ⟨fun hI => hRel17.inv (hInv1 hI), hRel17.keys.trans hKeys1,
      fun hz => (hRel17.buf hz).trans hBuf1,
      (.inl hSt1).trans hRel17.mono,
      hIns1.trans hRel17.ins, ?_, hRel17.dex⟩
    obtain ⟨cB, hB1, hB2, hB3⟩ := hRel17.badDebt
    exact ⟨cB, hB1, hB2.trans (by rw [hBuf1]), hB3.trans (by rw [hBuf1, hBad1])⟩
  have hOth47 : ∀ k < 8, k ≠ slotIdx.toNat →
      Leg.read s' (legPtrAt p (UInt64.ofNat k)) = Leg.read s4 (legPtrAt p (UInt64.ofNat k)) :=
    fun k hk hne => Ctx.other_leg pf hi (Specs.ofNat_lt8 hk) (Specs.ofNat_ne hk hne).symm c47
  have hEx7 : L.active ≠ 0 →
      PflExact H (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
      PflExact (PortfolioHeader.read s' p) (fun j => Leg.read s' (legPtrAt p (.ofNat j))) := by
    intro hA hE
    have hE4 := hEx4 hA hE
    have hAll8 : ∀ j < 8, Leg.read s' (legPtrAt p (.ofNat j)) = Leg.read s4 (legPtrAt p (.ofNat j)) := by
      intro j hj
      by_cases hjs : j = slotIdx.toNat
      · subst hjs
        rw [UInt64.ofNat_toNat, c47.rl, hL4]
      · exact hOth47 j hj hjs
    have hEqSum (g : Leg → UInt64) :
        ((List.range 8).map fun j => legVal g (Leg.read s' (legPtrAt p (.ofNat j)))).sum =
        ((List.range 8).map fun j => legVal g (Leg.read s4 (legPtrAt p (.ofNat j)))).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [hAll8 j (List.mem_range.mp hj)]
    rw [c47.rh]
    refine ⟨hE4.1.trans (hEqSum Leg.lockedMm).symm,
      hE4.2.1.trans (hEqSum Leg.cachedMm).symm,
      hE4.2.2.1.trans (hEqSum Leg.cachedIm).symm, ?_⟩
    intro j hj
    have hE4j := hE4.2.2.2 j hj
    rw [hAll8 j hj]
    exact hE4j
  refine ⟨congrArg Prod.fst hRetEq, congrArg Prod.snd hRetEq, hSpFinal,
    ⟨D7, M7, PortfolioHeader.read s4 p, L3, c47.rd, c47.rm, c47.rh, c47.rl,
      hH4Mag, hH4Dex, hH4Cap, hL3Eq,
      hb7.trans hb5, hv7.trans hv5,
      by rw [hD7Eq, hD5Eq], by rw [hM7Eq, hM6Pnl, hM5Eq, hM1Eq]; rfl,
      hBuf7, hIns7.1, hIns7.2,
      fun hs => hs7 (hM6Sol (hs5 (by
        rw [hM1Eq]
        unfold MktPnlSolvent at hs ⊢
        dsimp only
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpbLe)]
        omega))),
      hRel7,
      fun hRemNe => ⟨by rw [hH4Cap]; grind [minU], by rw [hL3Eq]; grind [minU]⟩,
      fun hWoPos => ?_⟩,
    hEx7, fun k hk hne => ?_⟩
  · have hRemDef : ((loss - minU loss posPnl) - minU (loss - minU loss posPnl) H.capital) -
        minU ((loss - minU loss posPnl) - minU (loss - minU loss posPnl) H.capital) L.lockedMm = rem3 := rfl
    rw [hRemDef] at hWoPos
    have hRemNe : rem3 ≠ 0 := fun h0 => by
      rw [h0] at hWoPos
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    have hSfPos : 0 < sfAfterSib.toNat := by omega
    refine ⟨by rw [hH4Cap]; grind [minU], fun k hk hActK => ?_⟩
    by_cases hks : k = slotIdx.toNat
    · subst hks
      rw [UInt64.ofNat_toNat, c47.rl, hL3Eq]
      dsimp only
      grind [minU]
    · rw [hOth47 k hk hks] at hActK ⊢
      exact hZeroSib4 hSfPos k hk hks hActK
  · rw [hOth47 k hk hne]
    exact hLegs4 k hk hne

end Percolator.Verify.AbstractKernelSpecsMode0Settle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractKernelSpecsMode0Settle."

