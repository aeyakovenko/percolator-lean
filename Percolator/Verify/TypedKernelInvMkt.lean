/-
  Percolator.Verify.TypedKernelInvMkt
  Market-side shared-kernel invariants (`MktGlobalInv`, `DexBucketsConserved`, `mktFrozenFields`)
  over the `Ctx` / `MemStackOr` frames of `TypedKernelSpecs`.
-/
import LeanSVM
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedChainComposition

namespace Percolator.Core.Kernels.Specs.InvMkt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

theorem u64_eq_zero_of_toNat {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

theorem credit_mkt_inv {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                          insurance := M.insurance + minU capDeb M.insFronted,
                          cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                          realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } :=
  credit_mkt_inv_spec hI

theorem creditMarketFromLoser_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧
      D'.quoteMint = D.quoteMint ∧ D'.vaultPda = D.vaultPda ∧ D'.vaultBalance = D.vaultBalance ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat ∧
      D'.totalCapital = D.totalCapital ∧ D'.totalRewards = D.totalRewards ∧ D'.totalBuffer = D.totalBuffer ∧
      (capDeb.toNat ≤ D.totalCapital.toNat →
        DexBucketsConserved { D' with totalCapital := D.totalCapital - capDeb }) := by
  obtain ⟨D', M', c, rfl, rfl, _, hsum⟩ := creditMarketFromLoser_spec f capDeb s s' hD hM hH hL h
  refine ⟨_, _, c, credit_mkt_inv hI, rfl, rfl, rfl, rfl, hsum, rfl, rfl, rfl, fun hle => ?_⟩
  unfold DexBucketsConserved at hC ⊢
  dsimp only at hsum ⊢
  rw [toNat_sub_eq hle]
  omega

def KeepsInv (D : Dex) (M : Market) (D' : Dex) (M' : Market) : Prop :=
  MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧ D'.quoteMint = D.quoteMint ∧
    D'.vaultPda = D.vaultPda ∧ D'.vaultBalance = D.vaultBalance ∧ DexBucketsConserved D'

theorem KeepsInv.refl {D : Dex} {M : Market} (hI : MktGlobalInv M) (hC : DexBucketsConserved D) :
    KeepsInv D M D M := ⟨hI, rfl, rfl, rfl, rfl, hC⟩

private theorem keeps_of_rel {D D' : Dex} {M M' : Market} (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hm : MktRel D D' M M') (hv : D'.vaultBalance = D.vaultBalance) (hb : bucketSum D' = bucketSum D) :
    KeepsInv D M D' M' := by
  refine ⟨hm.1 hI, hm.2.1, hm.2.2.1, hm.2.2.2, hv, ?_⟩
  unfold DexBucketsConserved bucketSum at *
  grind

theorem realizeFrontedPnl_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp)
    (posPnl rPool totPnl availIns ret : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') :
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' := by
  obtain ⟨_, ⟨_, rfl, _⟩ | ⟨_, hg1, hg2, D', M', H', c, rfl, rfl, _, _, _, hb, hv, _⟩⟩ :=
    realizeFrontedPnl_spec f posPnl rPool totPnl availIns ret s s' hD hM hH hL h
  · exact ⟨D, M, H, ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩, KeepsInv.refl hI hC⟩
  · exact ⟨_, _, _, c, keeps_of_rel hI hC ⟨fun _ => fronted_mkt_inv_s hI hRP hAv ⟨hg1, hg2⟩, rfl, rfl, rfl⟩ hv hb⟩

theorem realizeWinnerPnl_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' ∧ (ret = posPnl ∨ ret = 0) := by
  have hwo := realizeWinnerPnl_spec f posPnl ret s s' hD hM hH hL hSp h
  obtain ⟨D', M', H', c, -, hb, hv, -, hmRel⟩ :=
    winner_norm_rel hwo fun hr hm0 => hM ▸ realizeWinnerPnl_mf0 h hr (hM ▸ hm0)
  exact ⟨D', M', H', c, keeps_of_rel hI hC hmRel hv hb, hwo.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩

theorem sr_of_sp {s s' : SvmState} {n : Nat} (h : StackRoom s n) (e : s'.stackSp = s.stackSp) :
    StackRoom s' n := by
  unfold StackRoom at *
  rwa [e]

/-! ### 2. `closeSingleLegSide` -/
def sOi (l : Bool) : UInt64 := if l then Market.oiLongOff else Market.oiShortOff
def sRaw (l : Bool) : UInt64 := if l then Market.rawBasisLongOff else Market.rawBasisShortOff
def sAdl (l : Bool) : UInt64 := if l then Market.adlLongOff else Market.adlShortOff

private theorem wr_mkt (l : Bool) {d m p lp : Ptr} (f : Frame d m p lp) {s s1 sn : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L) {o v : UInt64}
    (ho : (o = sOi l ∨ o = sRaw l) ∨ o = sAdl l ∧ v ≤ ADL_ONE) (hk : storeU64 m o v s1 = .ok () sn) :
    ∃ M2, Ctx s sn d m p lp D M2 H L ∧ mktFrozenFields M2 = mktFrozenFields M ∧
      (MktGlobalInv M → MktGlobalInv M2) := by
  cases l <;> simp only [sOi, sRaw, sAdl, Bool.false_eq_true, ↓reduceIte] at ho <;>
    rcases ho with (rfl | rfl) | ⟨rfl, hv⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_oiShort _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, id⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, id⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, fun hI => ⟨hI.1, hv, hI.2.2⟩⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_oiLong _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, id⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, id⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_adlLong _ _ _ _ f.vm hk
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, rfl, fun hI => ⟨hv, hI.2.1, hI.2.2⟩⟩

private theorem close_side_gen (l : Bool) {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) (h : closeSingleLegSide m (sOi l) (sRaw l) (sAdl l) rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have tl {s1 : SvmState} {M1 : Market} {oi' r' : UInt64} (c1 : Ctx s s1 d m p (legPtrAt p slotIdx) D M1 H L)
      (hS : StackRoom s1 8) (hI1 : MktGlobalInv M1) (hFr : mktFrozenFields M1 = mktFrozenFields M)
      (h : (do storeU64 m (sRaw l) r'
               let a ← deriveAdlU64 oi' r'
               storeU64 m (sAdl l) a : SolanaM Unit) s1 = .ok () s') :
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
    bdn _ _ hkR
    obtain ⟨M2, c2, hf2, hg2⟩ := wr_mkt l f c1 (Or.inl (Or.inr rfl)) hkR
    bdn a _ hkA
    obtain ⟨_, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp hS (storeU64_sp hkR)) hkA
    obtain ⟨M3, c3, hf3, hg3⟩ := wr_mkt l f (c2.stackOnly f hst.2.1)
      (Or.inr ⟨rfl, UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hA)⟩) h
    refine ⟨M3, c3, ⟨hg3 (hg2 hI1), hf3.trans (hf2.trans hFr), rfl, rfl, rfl, hC⟩, fun hT => ?_⟩
    have hs := legSum_upd Leg.lockedMm pf hi c3
    rw [hL, c3.rl] at hs
    omega
  have finW {sO : SvmState} {oi r' : UInt64} (cO : Ctx s sO d m p (legPtrAt p slotIdx) D M H L) (hRO : StackRoom sO 8)
      (oiRed : UInt64)
      (h : (do let oi' ← checkedSub64 oi oiRed
               storeU64 m (sOi l) oi'
               storeU64 m (sRaw l) r'
               let a ← deriveAdlU64 oi' r'
               storeU64 m (sAdl l) a : SolanaM Unit) sO = .ok () s') :
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
    bdn oi' _ hkS
    obtain ⟨_, _, _, hsS⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hkS
    rw [hsS] at h
    bdn _ _ hk3
    obtain ⟨M1, c1, hf1, hg1⟩ := wr_mkt l f cO (Or.inl (Or.inl rfl)) hk3
    exact tl c1 (sr_of_sp hRO (storeU64_sp hk3)) (hg1 hI) hf1 h
  unfold closeSingleLegSide at h
  ctx_peel h
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h
    ctx_peel h
    bdn _ _ hks
    obtain ⟨_, _, _, hsr⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    rw [hsr] at h
    exact tl c (hSp.mono (by omega)) hI rfl h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    ctx_peel h
    bdn _ _ hks
    obtain ⟨_, _, _, hsr⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    rw [hsr] at h
    split at h
    · simp only [pure_bind] at h
      exact finW c (hSp.mono (by omega)) _ h
    · split at h
      · simp only [pure_bind] at h
        exact finW c (hSp.mono (by omega)) _ h
      · bdn oiRed sM hkM
        obtain ⟨_, _, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkM
        exact finW (c.stackOnly f hst.2.1)
          (MathSpecs.StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1) _ h

theorem closeSingleLegSide_long_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  close_side_gen true pf hi rawB w s s' hD hM hH hL hSp hI hC h

theorem closeSingleLegSide_short_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  close_side_gen false pf hi rawB w s s' hD hM hH hL hSp hI hC h

theorem closeSingleLegSide_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (sideLong : Bool) (rawB : UInt64) (w : Bool) (s s' : SvmState) {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : (if sideLong then closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w
          else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w)
        s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  cases sideLong
  · exact closeSingleLegSide_short_preserves_inv pf hi rawB w s s' hD hM hH hL hSp hI hC h
  · exact closeSingleLegSide_long_preserves_inv pf hi rawB w s s' hD hM hH hL hSp hI hC h

/-! ### 3. `sweepResolvedDust` -/
theorem sw_pubkeyIsZero_state {p : Ptr} {r : Bool} {s s' : SvmState} (h : pubkeyIsZero p s = .ok r s') :
    s' = s := PeelFrameAuto.pureM_pubkeyIsZero p s r s' h

theorem sw_KeepsInv_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2⟩

private theorem sweep_tail {d m p lp : Ptr} (f : Frame d m p lp) {s s' sX : SvmState} {D DX : Dex} {M MX : Market}
    {H : PortfolioHeader} {L : Leg} (hi hr : Bool) (c : Ctx s sX d m p lp DX MX H L) (kX : KeepsInv D M DX MX)
    (h : (if MX.status == STATUS_RESOLVED then do
      Market.set_insFronted m 0
      if !hi && hr then do
        let oI ← Market.get_insurance m
        if oI > 0 then do
          Market.set_insurance m 0
          let _ ← Dex.sub_totalInsurance d oI
          let _ ← Market.add_rewardAccrued m oI
          let _ ← Dex.add_totalRewards d oI
          pure ()
        else pure ()
      else pure ()
      let hasBufAuth := !(← pubkeyIsZero (Market.ptr_bufferAuth m))
      if !hasBufAuth then do
        let oB ← Market.get_buffer m
        if oB > 0 then
          if hr then do
            Market.set_buffer m 0
            let _ ← Dex.sub_totalBuffer d oB
            let _ ← Market.add_rewardAccrued m oB
            let _ ← Dex.add_totalRewards d oB
            pure ()
          else if hi then do
            Market.set_buffer m 0
            let _ ← Dex.sub_totalBuffer d oB
            let _ ← Market.add_insurance m oB
            let _ ← Dex.add_totalInsurance d oB
            pure ()
          else pure ()
        else pure ()
      else pure ()
    else pure () : SolanaM Unit) sX = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  repeat' (first | ctx_peel_step h | split at h)
  all_goals fin
  all_goals obtain ⟨k1, k2, k3, k4, k5, k6⟩ := kX
  all_goals refine ⟨_, _, c, ?_, k2, k3, k4, k5, ?_⟩
  all_goals
    first
    | exact k1
    | exact k6
    | (unfold MktGlobalInv DexBucketsConserved at *
       grind)

theorem sweepResolvedDust_preserves_inv {d m p lp : Ptr} (f : Frame d m p lp) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : sweepResolvedDust d m s = .ok () s') : ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    rename_i _ b1
    by_cases hd : M.realizedPool > 0 <;> simp only [hd, ↓reduceIte] at h
    · ctx_peel h
      by_cases h1 : (!b1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      · ctx_peel h
        refine sweep_tail f (!b1) (!v_) c
          (by
            refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
            all_goals
              first
              | exact hI
              | exact hC
              | (unfold MktGlobalInv DexBucketsConserved at *
                 grind))
          (by simpa [*] using h)
      · by_cases h2 : (!v_) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        · ctx_peel h
          refine sweep_tail f (!b1) (!v_) c
            (by
              refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
              all_goals
                first
                | exact hI
                | exact hC
                | (unfold MktGlobalInv DexBucketsConserved at *
                   grind))
            (by simpa [*] using h)
        · ctx_peel h
          refine sweep_tail f (!b1) (!v_) c
            (by
              refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
              all_goals
                first
                | exact hI
                | exact hC
                | (unfold MktGlobalInv DexBucketsConserved at *
                   grind))
            (by simpa [*] using h)
    · ctx_peel h
      refine sweep_tail f (!b1) (!v_) c
        (by
          refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
          all_goals
            first
            | exact hI
            | exact hC
            | (unfold MktGlobalInv DexBucketsConserved at *
               grind))
        (by simpa [*] using h)
  · fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩

theorem sweepResolvedDust_preserves_inv_lock {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : sweepResolvedDust d m s = .ok () s') :
    ∃ D' M', Ctx s s' d m p (legPtrAt p slotIdx) D' M' H L ∧ KeepsInv D M D' M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  obtain ⟨D', M', c2, hk⟩ := sweepResolvedDust_preserves_inv (pf.leg hi) s s' hD hM hH hL hI hC h
  refine ⟨D', M', c2, hk, fun hT => ?_⟩
  have hs := legSum_upd Leg.lockedMm pf hi c2
  rw [hL, c2.rl] at hs
  omega

/-! ### 4. `settleAndRefreshLeg` -/
theorem st_keeps_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 := sw_KeepsInv_trans h1 h2

theorem st_keeps_totPnl {D : Dex} {M : Market} (x : UInt64) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) : KeepsInv D M D { M with totalPosPnl := x } :=
  ⟨hI, rfl, rfl, rfl, rfl, hC⟩

theorem st_keeps_wind {D : Dex} {M : Market} (hI : MktGlobalInv M) (hC : DexBucketsConserved D) :
    KeepsInv D M D { M with status := STATUS_WINDDOWN } :=
  ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
    fun h => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from h) (by decide)⟩, rfl, rfl, rfl, rfl, hC⟩

theorem st_sfl_inv {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧ KeepsInv D M D' M' :=
  let ⟨_, _, _, _, D', M', H', L', c, _, _, _, hv, _, _, hb, _, _, _⟩ :=
    settleFirewallLoss_spec f posPnl loss allowBankrupt s s' ret hD hM hH hL h
  ⟨D', M', H', L', c, keeps_of_rel hI hC
    (c.rd ▸ c.rm ▸ settleFirewallLoss_mktRel f posPnl loss allowBankrupt s s' ret hD hM hH hL h) hv hb⟩

theorem settleAndRefreshLeg_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p) :=
  let ⟨⟨D', M', H', L', _, _, _, _, _, c, _, hb, hv, _, _, hlk, hm⟩, _⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  ⟨D', M', H', L', c, keeps_of_rel hI hC hm hv hb, hlk⟩

theorem st_core_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8)) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    ∃ D' M' H' L', Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' :=
  let ⟨D', M', H', L', c, hk, _⟩ :=
    settleAndRefreshLeg_preserves_inv pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW hI hC h
  ⟨D', M', H', L', c, hk⟩

end Percolator.Core.Kernels.Specs.InvMkt
