import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.PromiseCoreWaveHandlersLiqFee
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Verify.AbstractKernelSpecsMode0

Kernel-pure specs, footprints, runtime metadata preservation, and C13/C14 ledger proofs for
Op 12 Mode 0 sibling-lock waterfall (`#336`: `drainSiblingLocksLoop`, `settleFirewallLossMode0`,
`settleAndRefreshLegMode0`, `settleAndRefreshLegLiq`).
-/
namespace Percolator.Verify.AbstractKernelSpecsMode0

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractVaultSpecs (RtMeta RtPres)
open Percolator.Verify.PromiseCoreKernelFootprints
  (Rec CoreW BankruptW SolventW wspan_leg wspan_off writeOffShortfall_foot creditMarketFromLoser_foot
   mulDiv64Sat_foot mulDiv64CeilSat_foot creditSatGain_foot realizeWinnerPnl_foot
   syncLegMargins_foot settleAndRefreshLeg_foot)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee (settleAndRefreshLeg_rt)

/-! ### 1. Footprints & Runtime Metadata Preservation -/

private theorem writeU64_rec_foot {p ptr : Ptr} {v : UInt64} {s : SvmState}
    (hIn : ∀ x, WSpan ptr 8 x → Rec p 976 x) :
    SymFrame (Rec p 976) s (s.writeU64 ptr v) := by
  have hS : storeU64 ptr 0 v s = .ok () (s.writeU64 ptr v) := by
    simp [storeU64, UInt64.add_zero]
  svm_symexec hS
  exact hframe.weaken fun x hx => hIn x (by simpa only [UInt64.add_zero] using hx)

private theorem legLockedMm_in_rec {p idx : Ptr} (hi : idx < MAX_LEGS) :
    ∀ x, WSpan (legPtrAt p idx + Leg.lockedMmOff) 8 x → Rec p 976 x := by
  intro x hx
  have hL := (wspan_leg hi (by decide)).mp hx
  have h96 : Leg.lockedMmOff.toNat = 96 := rfl
  exact Rec.iff_sub.mpr (by omega)

private theorem hdrTotalLockedMm_in_rec (p : Ptr) :
    ∀ x, WSpan (p + PortfolioHeader.totalLockedMmOff) 8 x → Rec p 976 x := by
  intro x hx
  have hO := (wspan_off (m := p) (c := PortfolioHeader.totalLockedMmOff) (k := 8) (by decide)).mp hx
  have hOff : PortfolioHeader.totalLockedMmOff.toNat + 8 ≤ 976 := by decide
  exact Rec.iff_sub.mpr (by omega)

theorem drainSiblingLocksLoop_foot (p skip idx rem r : UInt64) {s t : SvmState}
    (h : drainSiblingLocksLoop p skip idx rem s = .ok r t) :
    SymFrame (Rec p 976) s t ∧ StackStep s t 0 := by
  rw [drainSiblingLocksLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    exact (pure_ok_iff ..).mp h |>.2 ▸ ⟨SymFrame.refl _ _, StackStep.refl _ _⟩
  · rw [dite_eq_right hGe] at h
    have i8 := Specs.lt8_of_not_ge hGe
    have hi : idx < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr i8
    split at h
    · obtain ⟨act, sa, ha, h1⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hSa⟩ := (loadU8_ok_iff ..).mp ha
      rw [hSa] at h1
      split at h1
      · obtain ⟨lk, sl, hl, h2⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨_, hSl⟩ := (loadU64_ok_iff ..).mp hl
        rw [hSl] at h2
        let take : UInt64 := if rem < lk then rem else lk
        by_cases hTk : take > 0
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨_, sb, hb, h3⟩ := (bind_ok_iff ..).mp h2
          have hSb : sb = s.writeU64 (legPtrAt p idx + Leg.lockedMmOff) (lk - take) :=
            (storeU64_ok_iff ..).mp hb
          obtain ⟨_, sc, hc, h4⟩ := (bind_ok_iff ..).mp h3
          obtain ⟨_, _, hv, hc1⟩ := (bind_ok_iff ..).mp hc
          obtain ⟨_, hSv⟩ := (loadU64_ok_iff ..).mp hv
          rw [hSv] at hc1
          obtain ⟨d, _, hd, hc2⟩ := (bind_ok_iff ..).mp hc1
          obtain ⟨_, _, _, hSd⟩ := (checkedSub64_ok_iff ..).mp hd
          rw [hSd] at hc2
          obtain ⟨_, sw, hw, hc3⟩ := (bind_ok_iff ..).mp hc2
          have hSw : sw = sb.writeU64 (p + PortfolioHeader.totalLockedMmOff) d :=
            (storeU64_ok_iff ..).mp hw
          obtain ⟨_, hSc⟩ := (pure_ok_iff ..).mp hc3
          rw [hSc] at h4
          obtain ⟨rem', sr, hr, hTail⟩ := (bind_ok_iff ..).mp h4
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr] at hTail
          obtain ⟨fTail, stTail⟩ := drainSiblingLocksLoop_foot p skip (idx + 1) rem' r hTail
          rw [hSw, hSb] at fTail stTail
          have hf1 := writeU64_rec_foot (p := p) (v := lk - take) (s := s) (legLockedMm_in_rec hi)
          have hf2 := writeU64_rec_foot (p := p) (v := d)
            (s := s.writeU64 (legPtrAt p idx + Leg.lockedMmOff) (lk - take))
            (hdrTotalLockedMm_in_rec p)
          exact ⟨((hf1.trans hf2).trans fTail).weaken (fun _ hx =>
            hx.elim (fun h12 => h12.elim id id) id), stTail⟩
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr] at hTail
          exact drainSiblingLocksLoop_foot p skip (idx + 1) rem' r hTail
      · obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
        rw [hSr] at hTail
        exact drainSiblingLocksLoop_foot p skip (idx + 1) rem' r hTail
    · obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
      rw [hSr] at hTail
      exact drainSiblingLocksLoop_foot p skip (idx + 1) rem' r hTail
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

theorem drainSiblingLocksLoop_rt (p skip idx rem r : UInt64) {s t : SvmState}
    (h : drainSiblingLocksLoop p skip idx rem s = .ok r t) : RtMeta s t := by
  rw [drainSiblingLocksLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    exact (pure_ok_iff ..).mp h |>.2 ▸ ⟨rfl, rfl, rfl, rfl⟩
  · rw [dite_eq_right hGe] at h
    split at h
    · obtain ⟨_, _, ha, h1⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hSa⟩ := (loadU8_ok_iff ..).mp ha
      rw [hSa] at h1
      split at h1
      · obtain ⟨lk, _, hl, h2⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨_, hSl⟩ := (loadU64_ok_iff ..).mp hl
        rw [hSl] at h2
        let take : UInt64 := if rem < lk then rem else lk
        by_cases hTk : take > 0
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨_, sb, hb, h3⟩ := (bind_ok_iff ..).mp h2
          have hSb := (storeU64_ok_iff ..).mp hb
          obtain ⟨_, _, hc, h4⟩ := (bind_ok_iff ..).mp h3
          obtain ⟨_, _, hv, hc1⟩ := (bind_ok_iff ..).mp hc
          obtain ⟨_, hSv⟩ := (loadU64_ok_iff ..).mp hv
          rw [hSv] at hc1
          obtain ⟨_, _, hd, hc2⟩ := (bind_ok_iff ..).mp hc1
          obtain ⟨_, _, _, hSd⟩ := (checkedSub64_ok_iff ..).mp hd
          rw [hSd] at hc2
          obtain ⟨_, sw, hw, hc3⟩ := (bind_ok_iff ..).mp hc2
          have hSw := (storeU64_ok_iff ..).mp hw
          obtain ⟨_, hSc⟩ := (pure_ok_iff ..).mp hc3
          rw [hSc] at h4
          obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h4
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr, hSw, hSb] at hTail
          have hRt := drainSiblingLocksLoop_rt p skip (idx + 1) rem' r hTail
          exact hRt
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTk, ↓reduceIte] at h2
          obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
          rw [hSr] at hTail
          exact drainSiblingLocksLoop_rt p skip (idx + 1) rem' r hTail
      · obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
        rw [hSr] at hTail
        exact drainSiblingLocksLoop_rt p skip (idx + 1) rem' r hTail
    · obtain ⟨rem', _, hr, hTail⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hSr⟩ := (pure_ok_iff ..).mp hr
      rw [hSr] at hTail
      exact drainSiblingLocksLoop_rt p skip (idx + 1) rem' r hTail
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

private theorem drain_pres (p skip idx rem : UInt64) : RtPres (drainSiblingLocksLoop p skip idx rem) :=
  fun _ r _ h => drainSiblingLocksLoop_rt p skip idx rem r h

private theorem writeOff_pres (d m sf : UInt64) (ab : Bool) : RtPres (writeOffShortfall d m sf ab) := by
  rt_pres []
private theorem creditLoser_pres (d m a : UInt64) : RtPres (creditMarketFromLoser d m a) := by
  rt_pres []
private theorem sync_pres (m p i c : UInt64) : RtPres (syncLegMargins m p i c) := by rt_pres []
private theorem winner_pres (d m f a : UInt64) : RtPres (realizeWinnerPnl d m f a) := by rt_pres []
private theorem firewallMode0_pres (d m p i a b : UInt64) :
    RtPres (settleFirewallLossMode0 d m p i a b) := by
  rt_pres [drain_pres _ _ _ _, writeOff_pres _ _ _ _, creditLoser_pres _ _ _]

theorem settleAndRefreshLegMode0_rt {d m p i cur r : UInt64} {s t : SvmState}
    (h : settleAndRefreshLegMode0 d m p i cur s = .ok r t) : RtMeta s t :=
  (by rt_pres [sync_pres _ _ _ _, winner_pres _ _ _ _, firewallMode0_pres _ _ _ _ _ _] :
    RtPres (settleAndRefreshLegMode0 d m p i cur)) s r t h

theorem settleAndRefreshLegLiq_rt {d m p i cur r : UInt64} {ab : Bool} {s t : SvmState}
    (h : settleAndRefreshLegLiq d m p i cur ab s = .ok r t) : RtMeta s t := by
  cases ab
  · exact settleAndRefreshLeg_rt h
  · exact settleAndRefreshLegMode0_rt h

/-! ### 2. `drainSiblingLocksLoop` Functional + C14 Spec -/

/-- Sum of `lockedMm` over active sibling legs `k ≠ skipIdx` with `idx ≤ k < 8`. -/
def sumOtherActiveLocksFrom (s : SvmState) (p skipIdx : Ptr) (idx : Nat) : Nat :=
  ((List.range (8 - idx)).map fun d =>
    let k := idx + d
    if k = skipIdx.toNat then 0
    else
      let l := Leg.read s (legPtrAt p (UInt64.ofNat k))
      if l.active ≠ 0 then l.lockedMm.toNat else 0).sum

private theorem sumOtherActiveLocksFrom_step (s : SvmState) (p skipIdx : Ptr) (idx : Nat)
    (hi : idx < 8) :
    sumOtherActiveLocksFrom s p skipIdx idx =
      (if idx = skipIdx.toNat then 0
       else
         let l := Leg.read s (legPtrAt p (UInt64.ofNat idx))
         if l.active ≠ 0 then l.lockedMm.toNat else 0) +
      sumOtherActiveLocksFrom s p skipIdx (idx + 1) := by
  unfold sumOtherActiveLocksFrom
  have hSub : 8 - idx = (8 - (idx + 1)) + 1 := by omega
  rw [hSub, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  simp only [Nat.add_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply, Nat.succ_eq_add_one, show idx + (d + 1) = idx + 1 + d by omega]

private theorem leg_disj_of_ne {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64}
    (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j) :
    spansDisjoint (legPtrAt p i) Leg.size (legPtrAt p j) Leg.size := by
  have hNeN : i.toNat ≠ j.toNat := fun e => hne (UInt64.toNat_inj.mp e)
  have hFi := (pf.leg hi).vl
  have hFj := (pf.leg hj).vl
  have hPi : (legPtrAt p i).toNat = p.toNat + 144 + 104 * i.toNat := by
    have hV := pf.vp.2
    have hSz : PflOff.size.toNat = 976 := by decide
    simp only [legPtrAt, slotAddr, UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg]
    omega
  have hPj : (legPtrAt p j).toNat = p.toNat + 144 + 104 * j.toNat := by
    have hV := pf.vp.2
    have hSz : PflOff.size.toNat = 976 := by decide
    simp only [legPtrAt, slotAddr, UInt64.toNat_add, UInt64.toNat_mul, Specs.c_hdr, Specs.c_leg]
    omega
  have hL : Leg.size.toNat = 104 := rfl
  unfold spansDisjoint
  omega

theorem drainSiblingLocksLoop_spec {d m p : Ptr} (pf : PFrame d m p)
    {skipIdx : UInt64} (hSkip : skipIdx.toNat < 8)
    (idx rem rem' : UInt64) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p skipIdx) = L)
    (h : drainSiblingLocksLoop p skipIdx idx rem s = .ok rem' s') :
    rem'.toNat = rem.toNat - sumOtherActiveLocksFrom s p skipIdx idx.toNat ∧
    rem'.toNat ≤ rem.toNat ∧
    s'.stackSp = s.stackSp ∧
    Dex.read s' d = D ∧ Market.read s' m = M ∧
    PortfolioHeader.read s' p = { H with totalLockedMm := H.totalLockedMm - (rem - rem') } ∧
    Leg.read s' (legPtrAt p skipIdx) = L ∧
    (rem - rem').toNat ≤ H.totalLockedMm.toNat ∧
    (∀ k : Nat, k < 8 →
      let l0 := Leg.read s (legPtrAt p (UInt64.ofNat k))
      let l1 := Leg.read s' (legPtrAt p (UInt64.ofNat k))
      ((k < idx.toNat ∨ k = skipIdx.toNat) → l1 = l0) ∧
      (l0.active = 0 → l1 = l0) ∧
      l1.lockedMm ≤ l0.lockedMm ∧
      { l1 with lockedMm := l0.lockedMm } = l0 ∧
      (0 < rem'.toNat → idx.toNat ≤ k → k ≠ skipIdx.toNat → l0.active ≠ 0 → l1.lockedMm = 0)) ∧
    sumOtherActiveLocksFrom s' p skipIdx idx.toNat =
      sumOtherActiveLocksFrom s p skipIdx idx.toNat - rem.toNat := by
  have f := pf.leg hSkip
  rw [drainSiblingLocksLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨hRem, hSt⟩ := (pure_ok_iff ..).mp h
    rw [hRem, hSt]
    have hGe8 : 8 ≤ idx.toNat := UInt64.le_iff_toNat_le.mp hGe
    have hSum0 : sumOtherActiveLocksFrom s p skipIdx idx.toNat = 0 := by
      unfold sumOtherActiveLocksFrom
      rw [show 8 - idx.toNat = 0 by omega]
      rfl
    refine ⟨by omega, Nat.le_refl _, rfl, hD, hM, by simpa using hH, hL, by simp, fun k hk => ?_,
      by omega⟩
    refine ⟨fun _ => rfl, fun _ => rfl, UInt64.le_refl _, ?_, fun _ hGeK => by omega⟩
    cases Leg.read s (legPtrAt p (UInt64.ofNat k))
    rfl
  · rw [dite_eq_right hGe] at h
    have i8 : idx.toNat < 8 := Specs.lt8_of_not_ge hGe
    have hIdxSucc : (idx + 1).toNat = idx.toNat + 1 := Specs.succ_toNat i8
    have hOfNatIdx : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hSumStep := sumOtherActiveLocksFrom_step s p skipIdx idx.toNat i8
    rw [hOfNatIdx] at hSumStep
    have hCombine : ∀ (rem1 : UInt64) (s1 : SvmState),
        drainSiblingLocksLoop p skipIdx (idx + 1) rem1 s1 = .ok rem' s' →
        rem1.toNat = rem.toNat - (if idx.toNat = skipIdx.toNat then 0
          else if (Leg.read s (legPtrAt p idx)).active ≠ 0 then
            (Leg.read s (legPtrAt p idx)).lockedMm.toNat
          else 0) →
        rem1.toNat ≤ rem.toNat →
        s1.stackSp = s.stackSp →
        Dex.read s1 d = D → Market.read s1 m = M →
        PortfolioHeader.read s1 p = { H with totalLockedMm := H.totalLockedMm - (rem - rem1) } →
        Leg.read s1 (legPtrAt p skipIdx) = L →
        (rem - rem1).toNat ≤ H.totalLockedMm.toNat →
        (∀ k : Nat, k < 8 →
          let l0 := Leg.read s (legPtrAt p (UInt64.ofNat k))
          let l1 := Leg.read s1 (legPtrAt p (UInt64.ofNat k))
          (k ≠ idx.toNat ∨ k = skipIdx.toNat → l1 = l0) ∧
          (l0.active = 0 → l1 = l0) ∧
          l1.lockedMm ≤ l0.lockedMm ∧
          { l1 with lockedMm := l0.lockedMm } = l0 ∧
          (k = idx.toNat → k ≠ skipIdx.toNat → 0 < rem1.toNat → l0.active ≠ 0 → l1.lockedMm = 0)) →
        (if idx.toNat = skipIdx.toNat then 0
          else if (Leg.read s1 (legPtrAt p idx)).active ≠ 0 then
            (Leg.read s1 (legPtrAt p idx)).lockedMm.toNat
          else 0) =
          (if idx.toNat = skipIdx.toNat then 0
            else if (Leg.read s (legPtrAt p idx)).active ≠ 0 then
              (Leg.read s (legPtrAt p idx)).lockedMm.toNat
            else 0) - rem.toNat →
        rem'.toNat = rem.toNat - sumOtherActiveLocksFrom s p skipIdx idx.toNat ∧
        rem'.toNat ≤ rem.toNat ∧
        s'.stackSp = s.stackSp ∧
        Dex.read s' d = D ∧ Market.read s' m = M ∧
        PortfolioHeader.read s' p = { H with totalLockedMm := H.totalLockedMm - (rem - rem') } ∧
        Leg.read s' (legPtrAt p skipIdx) = L ∧
        (rem - rem').toNat ≤ H.totalLockedMm.toNat ∧
        (∀ k : Nat, k < 8 →
          let l0 := Leg.read s (legPtrAt p (UInt64.ofNat k))
          let l1 := Leg.read s' (legPtrAt p (UInt64.ofNat k))
          ((k < idx.toNat ∨ k = skipIdx.toNat) → l1 = l0) ∧
          (l0.active = 0 → l1 = l0) ∧
          l1.lockedMm ≤ l0.lockedMm ∧
          { l1 with lockedMm := l0.lockedMm } = l0 ∧
          (0 < rem'.toNat → idx.toNat ≤ k → k ≠ skipIdx.toNat → l0.active ≠ 0 → l1.lockedMm = 0)) ∧
        sumOtherActiveLocksFrom s' p skipIdx idx.toNat =
          sumOtherActiveLocksFrom s p skipIdx idx.toNat - rem.toNat := by
      intro rem1 s1 hTail hRem1Nat hRem1Le hSp1 hD1 hM1 hH1 hL1 hSub1Le hLegs1 hTerm
      obtain ⟨hTailRem, hTailLe, hSpTail, hD2, hM2, hH2, hL2, hSub2Le, hLegsTail, hSumTail⟩ :=
        drainSiblingLocksLoop_spec pf hSkip (idx + 1) rem1 rem' hD1 hM1 hH1 hL1 hTail
      have hSumEq1 : sumOtherActiveLocksFrom s1 p skipIdx (idx + 1).toNat =
          sumOtherActiveLocksFrom s p skipIdx (idx.toNat + 1) := by
        rw [hIdxSucc]
        unfold sumOtherActiveLocksFrom
        congr 1
        apply List.map_congr_left
        intro d hd
        have hdLt : idx.toNat + 1 + d < 8 := by
          have := List.mem_range.mp hd
          omega
        dsimp only
        rw [(hLegs1 (idx.toNat + 1 + d) hdLt).1 (Or.inl (by omega))]
      have hSub1LeOrig := hSub1Le
      have hSubTotLe : (rem - rem').toNat ≤ H.totalLockedMm.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hTailLe hRem1Le))]
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRem1Le)] at hSub1Le
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hTailLe)] at hSub2Le
        dsimp only at hSub2Le
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSub1LeOrig),
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRem1Le)] at hSub2Le
        omega
      have hH2Final : PortfolioHeader.read s' p = { H with totalLockedMm := H.totalLockedMm - (rem - rem') } := by
        rw [hH2]
        dsimp only
        congr 1
        apply UInt64.toNat_inj.mp
        have h1 : (rem - rem1).toNat = rem.toNat - rem1.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hRem1Le)
        have h2 : (rem1 - rem').toNat = rem1.toNat - rem'.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hTailLe)
        have h3 : (rem - rem').toNat = rem.toNat - rem'.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hTailLe hRem1Le))
        have hSub1 : (H.totalLockedMm - (rem - rem1)).toNat = H.totalLockedMm.toNat - (rem - rem1).toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSub1LeOrig)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSub2Le),
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hSubTotLe), hSub1, h1, h2, h3]
        omega
      have hSumDeb : sumOtherActiveLocksFrom s' p skipIdx idx.toNat =
          sumOtherActiveLocksFrom s p skipIdx idx.toNat - rem.toNat := by
        have hStep' := sumOtherActiveLocksFrom_step s' p skipIdx idx.toNat i8
        rw [hOfNatIdx] at hStep'
        have hIdxFix : Leg.read s' (legPtrAt p idx) = Leg.read s1 (legPtrAt p idx) := by
          have h := (hLegsTail idx.toNat i8).1 (Or.inl (by omega))
          rwa [hOfNatIdx] at h
        rw [hIdxSucc] at hSumTail hSumEq1
        rw [hStep', hIdxFix, hTerm, hSumTail, hSumEq1, hRem1Nat, hSumStep]
        have arith : ∀ q r S : Nat, q - r + (S - (r - q)) = q + S - r := fun q r S => by omega
        exact arith _ _ _
      refine ⟨?_, Nat.le_trans hTailLe hRem1Le, hSpTail.trans hSp1, hD2, hM2, hH2Final, hL2, hSubTotLe,
        fun k hk => ?_, hSumDeb⟩
      · dsimp only at hSumStep
        rw [hTailRem, hSumEq1, hRem1Nat, hSumStep]
        omega
      · have hL1k := hLegs1 k hk
        have hLT := hLegsTail k hk
        have hAct1Eq : (Leg.read s1 (legPtrAt p (UInt64.ofNat k))).active =
            (Leg.read s (legPtrAt p (UInt64.ofNat k))).active := by
          have := congrArg Leg.active hL1k.2.2.2.1
          exact this
        refine ⟨fun hCond => ?_, fun hAct0 => ?_, UInt64.le_trans hLT.2.2.1 hL1k.2.2.1, ?_,
          fun hPos hGeI hNeS hAct0 => ?_⟩
        · rcases hCond with hLt | hEqS
          · rw [hLT.1 (Or.inl (by omega)), hL1k.1 (Or.inl (by omega))]
          · rw [hLT.1 (Or.inr hEqS), hL1k.1 (Or.inr hEqS)]
        · rw [hLT.2.1 (hAct1Eq.trans hAct0), hL1k.2.1 hAct0]
        · have hRec := hLT.2.2.2.1
          have hRec1 := hL1k.2.2.2.1
          cases hA : Leg.read s' (legPtrAt p (UInt64.ofNat k))
          cases hB : Leg.read s1 (legPtrAt p (UInt64.ofNat k))
          cases hC : Leg.read s (legPtrAt p (UInt64.ofNat k))
          rw [hA, hB] at hRec
          rw [hB, hC] at hRec1
          injection hRec
          injection hRec1
          subst_vars
          rfl
        · by_cases hEqI : k = idx.toNat
          · rw [hLT.1 (Or.inl (by omega))]
            exact hL1k.2.2.2.2 hEqI hNeS (by omega) hAct0
          · exact hLT.2.2.2.2 hPos (by omega) hNeS (hAct1Eq.symm ▸ hAct0)
    by_cases hDo : (decide (rem > 0) && (idx != skipIdx)) = true
    · simp only [hDo, ↓reduceIte] at h
      have hNeSkip : idx ≠ skipIdx := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hDo
        exact hDo.2
      have hNeSkipNat : idx.toNat ≠ skipIdx.toNat := fun he => hNeSkip (UInt64.toNat_inj.mp he)
      have hRemPos : 0 < rem.toNat := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hDo
        exact UInt64.lt_iff_toNat_lt.mp hDo.1
      obtain ⟨act, sa, ha, h1⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hAct, hSa⟩ := (loadU8_ok_iff ..).mp ha
      rw [hSa] at h1
      have hActEq : act = (Leg.read s (legPtrAt p idx)).active := hAct
      by_cases hActNz : (act != 0) = true
      · simp only [hActNz, ↓reduceIte] at h1
        have hActNe0 : (Leg.read s (legPtrAt p idx)).active ≠ 0 := by
          rw [← hActEq]
          exact bne_iff_ne.mp hActNz
        obtain ⟨lk, sl, hl, h2⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨hLk, hSl⟩ := (loadU64_ok_iff ..).mp hl
        rw [hSl] at h2
        have hLkEq : lk = (Leg.read s (legPtrAt p idx)).lockedMm := hLk
        let take : UInt64 := if rem < lk then rem else lk
        have hTakeNat : take.toNat = Nat.min rem.toNat lk.toNat := by
          dsimp only [take]
          split
          · rename_i hLt
            exact (Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))).symm
          · rename_i hGeL
            exact (Nat.min_eq_right (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGeL))).symm
        by_cases hTkPos : take > 0
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTkPos, ↓reduceIte] at h2
          obtain ⟨_, sb, hb, h3⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨newTot, sc, hc, h4⟩ := (bind_ok_iff ..).mp h3
          obtain ⟨rem1, sr, hr, hTail⟩ := (bind_ok_iff ..).mp h4
          obtain ⟨hRem1Eq, hSrEq⟩ := (pure_ok_iff ..).mp hr
          rw [hRem1Eq, hSrEq] at hTail
          have hTakeLeRem : take ≤ rem := UInt64.le_iff_toNat_le.mpr (hTakeNat ▸ Nat.min_le_left _ _)
          have hTakeLeLk : take ≤ lk := UInt64.le_iff_toNat_le.mpr (hTakeNat ▸ Nat.min_le_right _ _)
          have hRem1Nat : (rem - take).toNat = rem.toNat - take.toNat :=
            UInt64.toNat_sub_of_le _ _ hTakeLeRem
          have hRemSubEq : rem - (rem - take) = take := by
            apply UInt64.toNat_inj.mp
            have hLe1 : (rem - take).toNat ≤ rem.toNat := by omega
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe1), hRem1Nat]
            have hTLe : take.toNat ≤ rem.toNat := hTakeNat ▸ Nat.min_le_left _ _
            omega
          have fIdx := pf.leg i8
          obtain ⟨hReadIdxB, hWriteB⟩ := Leg.read_after_set_lockedMm (legPtrAt p idx) (lk - take) s sb fIdx.vl hb
          have hSpB : sb.stackSp = s.stackSp := ((storeU64_ok_iff ..).mp hb) ▸ rfl
          have hFitLk : ∀ g ∈ [({ off := Leg.lockedMmOff, size := 8 } : FieldSpan)],
              g.off.toNat + g.size.toNat ≤ Leg.size.toNat := fit1 (by decide)
          have hDisjLeg := leg_disj_of_ne pf i8 hSkip hNeSkip
          have hDB : Dex.read sb d = D :=
            (Dex.read_eq_of_structMemWrites f.vd fIdx.vl hFitLk fIdx.dl hWriteB).trans hD
          have hMB : Market.read sb m = M :=
            (Market.read_eq_of_structMemWrites f.vm fIdx.vl hFitLk fIdx.ml hWriteB).trans hM
          have hHB : PortfolioHeader.read sb p = H :=
            (PortfolioHeader.read_eq_of_structMemWrites f.vp fIdx.vl hFitLk fIdx.pl hWriteB).trans hH
          have hLB : Leg.read sb (legPtrAt p skipIdx) = L :=
            (Leg.read_eq_of_structMemWrites f.vl fIdx.vl hFitLk (spansDisjoint_symm hDisjLeg) hWriteB).trans hL
          obtain ⟨tot0, st1, ht1, hc1⟩ := (bind_ok_iff ..).mp hc
          obtain ⟨hTot0, hSt1⟩ := (loadU64_ok_iff ..).mp ht1
          rw [hSt1] at hc1
          obtain ⟨newT, st2, ht2, hc2⟩ := (bind_ok_iff ..).mp hc1
          obtain ⟨hTkLeTot, hNewTEq, _, hSt2⟩ := (checkedSub64_ok_iff ..).mp ht2
          rw [hSt2] at hc2
          obtain ⟨_, sc', hwTot, hc3⟩ := (bind_ok_iff ..).mp hc2
          obtain ⟨_, hScEq⟩ := (pure_ok_iff ..).mp hc3
          rw [hScEq] at hTail
          have hTot0Eq : tot0 = H.totalLockedMm := hTot0.trans (congrArg PortfolioHeader.totalLockedMm hHB)
          obtain ⟨hReadHC, hWriteC⟩ :=
            PortfolioHeader.read_after_set_totalLockedMm p newT sb sc' f.vp hwTot
          have hSpC : sc'.stackSp = s.stackSp :=
            ((((storeU64_ok_iff ..).mp hwTot) ▸ rfl) : sc'.stackSp = sb.stackSp).trans hSpB
          have hFitTot : ∀ g ∈ [({ off := PortfolioHeader.totalLockedMmOff, size := 8 } : FieldSpan)],
              g.off.toNat + g.size.toNat ≤ PortfolioHeader.size.toNat := fit1 (by decide)
          have hDC : Dex.read sc' d = D :=
            (Dex.read_eq_of_structMemWrites f.vd f.vp hFitTot f.dp hWriteC).trans hDB
          have hMC : Market.read sc' m = M :=
            (Market.read_eq_of_structMemWrites f.vm f.vp hFitTot f.mp hWriteC).trans hMB
          have hHC : PortfolioHeader.read sc' p = { H with totalLockedMm := H.totalLockedMm - take } := by
            rw [hReadHC, hHB, hNewTEq, hTot0Eq]
          have hLC : Leg.read sc' (legPtrAt p skipIdx) = L :=
            (Leg.read_eq_of_structMemWrites f.vl f.vp hFitTot (spansDisjoint_symm f.pl) hWriteC).trans hLB
          have hHC' := by
            have h0 := hHC
            rw [← hRemSubEq] at h0
            exact h0
          have hTk' : (rem - (rem - take)).toNat ≤ H.totalLockedMm.toNat := by
            rw [hRemSubEq, ← hTot0Eq]
            exact hTkLeTot
          have hTerm : (if idx.toNat = skipIdx.toNat then 0
              else if (Leg.read sc' (legPtrAt p idx)).active ≠ 0 then
                (Leg.read sc' (legPtrAt p idx)).lockedMm.toNat
              else 0) =
              (if idx.toNat = skipIdx.toNat then 0
                else if (Leg.read s (legPtrAt p idx)).active ≠ 0 then
                  (Leg.read s (legPtrAt p idx)).lockedMm.toNat
                else 0) - rem.toNat := by
            have hIdxC : Leg.read sc' (legPtrAt p idx) =
                { Leg.read s (legPtrAt p idx) with lockedMm := lk - take } :=
              (Leg.read_eq_of_structMemWrites fIdx.vl f.vp hFitTot (spansDisjoint_symm fIdx.pl) hWriteC).trans
                hReadIdxB
            rw [ite_eq_right hNeSkipNat, ite_eq_right hNeSkipNat, hIdxC]
            dsimp only
            rw [ite_eq_left hActNe0, ite_eq_left hActNe0, ← hLkEq, UInt64.toNat_sub_of_le _ _ hTakeLeLk, hTakeNat]
            have hM : rem.toNat.min lk.toNat = if rem.toNat ≤ lk.toNat then rem.toNat else lk.toNat := rfl
            rw [hM]
            split <;> omega
          refine hCombine (rem - take) sc' hTail ?_ (by omega) hSpC hDC hMC hHC' hLC hTk' (fun k hk => ?_) hTerm
          · simp only [hNeSkipNat, ↓reduceIte, hRem1Nat, hTakeNat, hLkEq]
            rw [ite_eq_left hActNe0]
            have hM : rem.toNat.min (Leg.read s (legPtrAt p idx)).lockedMm.toNat =
                if rem.toNat ≤ (Leg.read s (legPtrAt p idx)).lockedMm.toNat then rem.toNat
                else (Leg.read s (legPtrAt p idx)).lockedMm.toNat := rfl
            rw [hM]
            split
            · omega
            · omega
          · have hK8 : (UInt64.ofNat k).toNat < 8 := Specs.ofNat_lt8 hk
            have fK := pf.leg hK8
            have hLegK_C_eq_B : Leg.read sc' (legPtrAt p (UInt64.ofNat k)) =
                Leg.read sb (legPtrAt p (UInt64.ofNat k)) :=
              Leg.read_eq_of_structMemWrites fK.vl f.vp hFitTot (spansDisjoint_symm fK.pl) hWriteC
            by_cases hKIdx : k = idx.toNat
            · subst hKIdx
              rw [hOfNatIdx] at hLegK_C_eq_B
              rw [hOfNatIdx, hLegK_C_eq_B, hReadIdxB]
              have hSubLk : (lk - take).toNat = lk.toNat - take.toNat := UInt64.toNat_sub_of_le _ _ hTakeLeLk
              refine ⟨fun hC => ?_, fun hA => absurd hA hActNe0,
                UInt64.le_iff_toNat_le.mpr (by
                  rw [← hLkEq, hSubLk]
                  omega), ?_,
                fun _ _ hPos1 _ => UInt64.toNat_inj.mp (by
                  change (lk - take).toNat = 0
                  have hM : take.toNat = if rem.toNat ≤ lk.toNat then rem.toNat else lk.toNat := hTakeNat
                  rw [hSubLk, hM]
                  rw [hRem1Nat, hM] at hPos1
                  split at hPos1
                  · omega
                  · rename_i hN
                    rw [ite_eq_right hN]
                    omega)⟩
              · rcases hC with h1 | h2
                · exact absurd rfl h1
                · exact absurd h2 hNeSkipNat
              · cases Leg.read s (legPtrAt p idx)
                rfl
            · have hNeU : UInt64.ofNat k ≠ idx := fun he => hKIdx (by
                have := congrArg UInt64.toNat he
                rw [UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64
                                                  omega)] at this
                exact this)
              have hLegK_B_eq_S : Leg.read sb (legPtrAt p (UInt64.ofNat k)) =
                  Leg.read s (legPtrAt p (UInt64.ofNat k)) :=
                Leg.read_eq_of_structMemWrites fK.vl fIdx.vl hFitLk
                  (leg_disj_of_ne pf hK8 i8 hNeU) hWriteB
              rw [hLegK_C_eq_B, hLegK_B_eq_S]
              refine ⟨fun _ => rfl, fun _ => rfl, UInt64.le_refl _, ?_, fun hK => absurd hK hKIdx⟩
              cases Leg.read s (legPtrAt p (UInt64.ofNat k))
              rfl
        · simp only [show (if rem < lk then rem else lk) = take from rfl, hTkPos, ↓reduceIte] at h2
          obtain ⟨rem1, s1, hr, hTail⟩ := (bind_ok_iff ..).mp h2
          obtain ⟨hRem1Eq, hS1Eq⟩ := (pure_ok_iff ..).mp hr
          rw [hRem1Eq, hS1Eq] at hTail
          have hTk0 : take.toNat = 0 := by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            have : ¬ (0 < take.toNat) := fun h => hTkPos (UInt64.lt_iff_toNat_lt.mpr (h0 ▸ h))
            omega
          have hLk0 : (Leg.read s (legPtrAt p idx)).lockedMm = 0 := UInt64.toNat_inj.mp (by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            rw [hTakeNat] at hTk0
            have hM : rem.toNat.min lk.toNat = if rem.toNat ≤ lk.toNat then rem.toNat else lk.toNat := rfl
            rw [hM] at hTk0
            split at hTk0
            · omega
            · rw [h0, ← hLkEq]
              exact hTk0)
          refine hCombine rem s hTail (by simp [hNeSkipNat, hActNe0, hLk0]) (Nat.le_refl _) rfl
            hD hM (by simpa using hH) hL (by simp) (fun k hk => ?_) (by simp [hLk0])
          refine ⟨fun _ => rfl, fun _ => rfl, UInt64.le_refl _, ?_, fun hKIdx _ _ _ => ?_⟩
          · cases Leg.read s (legPtrAt p (UInt64.ofNat k))
            rfl
          · subst hKIdx
            rw [hOfNatIdx]
            exact hLk0
      · simp only [hActNz, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨rem1, s1, hr, hTail⟩ := (bind_ok_iff ..).mp h1
        obtain ⟨hRem1Eq, hS1Eq⟩ := (pure_ok_iff ..).mp hr
        rw [hRem1Eq, hS1Eq] at hTail
        have hAct0 : (Leg.read s (legPtrAt p idx)).active = 0 := by
          rw [← hActEq]
          exact Classical.byContradiction fun hne => hActNz (bne_iff_ne.mpr hne)
        refine hCombine rem s hTail (by simp [hNeSkipNat, hAct0]) (Nat.le_refl _) rfl
          hD hM (by simpa using hH) hL (by simp) (fun k hk => ?_) (by simp [hAct0])
        refine ⟨fun _ => rfl, fun _ => rfl, UInt64.le_refl _, ?_, fun hKIdx _ _ hA => ?_⟩
        · cases Leg.read s (legPtrAt p (UInt64.ofNat k))
          rfl
        · subst hKIdx
          rw [hOfNatIdx] at hA
          exact absurd hAct0 hA
    · simp only [hDo, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rem1, s1, hr, hTail⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hRem1Eq, hS1Eq⟩ := (pure_ok_iff ..).mp hr
      rw [hRem1Eq, hS1Eq] at hTail
      have hOr : rem = 0 ∨ idx = skipIdx := by
        rw [Bool.and_eq_true] at hDo
        by_cases hR : rem = 0
        · exact Or.inl hR
        · right
          have hRpos : decide (rem > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by
            have : rem.toNat ≠ 0 := fun e => hR (UInt64.toNat_inj.mp e)
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega))
          exact Classical.byContradiction fun hne => hDo ⟨hRpos, bne_iff_ne.mpr hne⟩
      refine hCombine rem s hTail ?_ (Nat.le_refl _) rfl hD hM (by simpa using hH) hL (by simp)
        (fun k hk => ?_) (by
          rcases hOr with hR0 | hEqS
          · subst hR0
            simp
          · subst hEqS
            simp)
      · rcases hOr with hR0 | hEqS
        · subst hR0
          simp
        · subst hEqS
          simp
      · refine ⟨fun _ => rfl, fun _ => rfl, UInt64.le_refl _, ?_, fun hKIdx hNeS hPos1 _ => ?_⟩
        · cases Leg.read s (legPtrAt p (UInt64.ofNat k))
          rfl
        · rcases hOr with hR0 | hEqS
          · subst hR0
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega
          · subst hEqS
            exact absurd hKIdx hNeS
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have i8 := Specs.lt8_of_not_ge hGe
  have e := Specs.succ_toNat i8
  have hmax : MAX_LEGS.toNat = 8 := rfl
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]
  omega

end Percolator.Verify.AbstractKernelSpecsMode0

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractKernelSpecsMode0."
