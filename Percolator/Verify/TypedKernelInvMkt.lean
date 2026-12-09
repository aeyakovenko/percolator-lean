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

private theorem u64_sub_add {a b x : UInt64} (hle : x.toNat ≤ a.toNat) (had : b.toNat + x.toNat < 2 ^ 64) :
    (a - x).toNat + (b + x).toNat = a.toNat + b.toNat := by
  rw [toNat_sub_eq hle, toNat_add_eq had]
  omega

/-! ### 1. `creditMarketFromLoser`, `realizeFrontedPnl`, `realizeWinnerPnl` -/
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
  show (D.totalCapital - capDeb).toNat + _ + _ + _ + _ = _
  rw [toNat_sub_eq hle]
  dsimp only at hsum ⊢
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
  unfold DexBucketsConserved at hC ⊢
  unfold bucketSum at hb
  rw [hv]
  omega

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

private theorem set_adl_inv (l : Bool) {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp)
    {D : Dex} {M M0 : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 8) (hI : MktGlobalInv M)
    (hFr : mktFrozenFields M = mktFrozenFields M0) (oi' r' : UInt64)
    (h : (do let a ← deriveAdlU64 oi' r'
             storeU64 m (sAdl l) a : SolanaM Unit) s = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M0 := by
  bdn a _ hkA
  obtain ⟨_, hA, hst⟩ := deriveAdlU64_spec hSp hkA
  have hA' : a ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hA)
  have c := c.stackOnly f hst.2.1
  cases l <;> unfold sAdl at h
  · obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, ⟨hI.1, hA', hI.2.2⟩, hFr⟩
  · obtain ⟨r, w⟩ := Market.read_after_set_adlLong _ _ _ _ f.vm h
    rw [c.rm] at r
    exact ⟨_, c.wM f (by decide) (by decide) r w, ⟨hA', hI.2.1, hI.2.2⟩, hFr⟩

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
  have fin {s1 : SvmState} {M1 : Market} (c1 : Ctx s s1 d m p (legPtrAt p slotIdx) D M1 H L)
      (hSp1 : StackRoom s1 8) (hI1 : MktGlobalInv M1) (hFr : mktFrozenFields M1 = mktFrozenFields M)
      (oi' r' : UInt64)
      (h1 : (do let a ← deriveAdlU64 oi' r'
                storeU64 m (sAdl l) a : SolanaM Unit) s1 = .ok () s') :
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
    obtain ⟨M', c2, hg, ha⟩ := set_adl_inv l f c1 hSp1 hI1 hFr oi' r' h1
    refine ⟨M', c2, ⟨hg, ha, rfl, rfl, rfl, hC⟩, fun hT => ?_⟩
    have hs := legSum_upd Leg.lockedMm pf hi c2
    rw [hL, c2.rl] at hs
    omega
  have setRaw {s1 : SvmState} {M1 : Market} (c1 : Ctx s s1 d m p (legPtrAt p slotIdx) D M1 H L) (v : UInt64)
      {sn : SvmState} (hk : storeU64 m (sRaw l) v s1 = .ok () sn) :
      ∃ M2, Ctx s sn d m p (legPtrAt p slotIdx) D M2 H L ∧
        (MktGlobalInv M1 → MktGlobalInv M2) ∧ mktFrozenFields M2 = mktFrozenFields M1 := by
    cases l <;> unfold sRaw at hk
    · obtain ⟨r, wR⟩ := Market.read_after_set_rawBasisShort _ _ _ _ f.vm hk
      rw [c1.rm] at r
      exact ⟨_, c1.wM f (by decide) (by decide) r wR, id, rfl⟩
    · obtain ⟨r, wR⟩ := Market.read_after_set_rawBasisLong _ _ _ _ f.vm hk
      rw [c1.rm] at r
      exact ⟨_, c1.wM f (by decide) (by decide) r wR, id, rfl⟩
  have setOi {s1 : SvmState} {M1 : Market} (c1 : Ctx s s1 d m p (legPtrAt p slotIdx) D M1 H L) (v : UInt64)
      {sn : SvmState} (hk : storeU64 m (sOi l) v s1 = .ok () sn) :
      ∃ M2, Ctx s sn d m p (legPtrAt p slotIdx) D M2 H L ∧
        (MktGlobalInv M1 → MktGlobalInv M2) ∧ mktFrozenFields M2 = mktFrozenFields M1 := by
    cases l <;> unfold sOi at hk
    · obtain ⟨r, wO⟩ := Market.read_after_set_oiShort _ _ _ _ f.vm hk
      rw [c1.rm] at r
      exact ⟨_, c1.wM f (by decide) (by decide) r wO, id, rfl⟩
    · obtain ⟨r, wO⟩ := Market.read_after_set_oiLong _ _ _ _ f.vm hk
      rw [c1.rm] at r
      exact ⟨_, c1.wM f (by decide) (by decide) r wO, id, rfl⟩
  unfold closeSingleLegSide at h
  bdn oi s1 hk1
  obtain ⟨_, hs1⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk1
  rw [hs1] at h
  bdn rw0 s2 hk2
  obtain ⟨_, hs2⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk2
  rw [hs2] at h
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h
    pure_peel h
    bdn r' sSr hks
    obtain ⟨_, _, _, hsr⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    rw [hsr] at h
    bdn _ s3 hkr
    obtain ⟨M2, c2, hi2, hf2⟩ := setRaw c r' hkr
    exact fin c2 (sr_of_sp (hSp.mono (by omega)) (storeU64_sp hkr)) (hi2 hI) hf2 oi r' h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    bdn r' sSr hks
    obtain ⟨_, _, _, hsr⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    rw [hsr] at h
    have finW {sO} (cO : Ctx s sO d m p (legPtrAt p slotIdx) D M H L) (hRO : StackRoom sO 8) (oiRed : UInt64)
        (h : (do let oi' ← checkedSub64 oi oiRed
                 storeU64 m (sOi l) oi'
                 storeU64 m (sRaw l) r'
                 let a ← deriveAdlU64 oi' r'
                 storeU64 m (sAdl l) a : SolanaM Unit) sO = .ok () s') :
        ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
          (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
      bdn oi' sSs hkS
      obtain ⟨_, _, _, hsS⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hkS
      rw [hsS] at h
      bdn _ s3 hk3
      obtain ⟨M1, c1, hi1, hf1⟩ := setOi cO oi' hk3
      bdn _ s4 hkR
      obtain ⟨M2, c2, hi2, hf2⟩ := setRaw c1 r' hkR
      exact fin c2 (sr_of_sp (sr_of_sp hRO (storeU64_sp hk3)) (storeU64_sp hkR)) (hi2 (hi1 hI)) (hf2.trans hf1) oi' r' h
    by_cases c1 : (oi == 0 || rw0 == 0) = true <;> simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
    · bdn v0 _ hkp
      obtain ⟨hv, hsp⟩ := (pure_ok_iff _ _ _ _).mp hkp
      rw [hv, hsp] at h
      exact finW c (hSp.mono (by omega)) 0 h
    · by_cases c2 : (rawB == rw0) = true <;> simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
      · bdn v0 _ hkp
        obtain ⟨hv, hsp⟩ := (pure_ok_iff _ _ _ _).mp hkp
        rw [hv, hsp] at h
        exact finW c (hSp.mono (by omega)) oi h
      · bdn oiRed sM hkM
        obtain ⟨_, _, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkM
        exact finW (c.stackOnly f hst.2.1)
          (MathSpecs.StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1) oiRed h

theorem closeSingleLegSide_long_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  close_side_gen true pf hi rawB w s s' hD hM hH hL hSp hI hC h

theorem closeSingleLegSide_short_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  close_side_gen false pf hi rawB w s s' hD hM hH hL hSp hI hC h

theorem closeSingleLegSide_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (sideLong : Bool) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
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

private theorem dex_mv {D D' : Dex} {a b x : UInt64} (hC : DexBucketsConserved D)
    (hVb : D'.vaultBalance = D.vaultBalance) (hle : x.toNat ≤ a.toNat) (had : b.toNat + x.toNat < 2 ^ 64)
    (hSum : (a - x).toNat + (b + x).toNat = a.toNat + b.toNat → bucketSum D' = bucketSum D) :
    DexBucketsConserved D' := by
  have hb := hSum (u64_sub_add hle had)
  unfold DexBucketsConserved at hC ⊢
  unfold bucketSum at hb
  rw [hVb]
  omega

theorem sweepResolvedDust_preserves_inv {d m p lp : Ptr} (f : Frame d m p lp) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : sweepResolvedDust d m s = .ok () s') : ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  by_cases h0 : (M.totalPosPnl == 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  · bdn b1 _ hk1
    rw [sw_pubkeyIsZero_state hk1] at h
    bdn b2 _ hk2
    rw [sw_pubkeyIsZero_state hk2] at h
    ctx_peel h
    have stepBuf (hi hr ba : Bool) {sY DY MY} (c : Ctx s sY d m p lp DY MY H L) (kY : KeepsInv D M DY MY)
        (h : (if !(!ba) then do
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
          else pure () : SolanaM Unit) sY = .ok () s') :
        ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
      split at h
      · ctx_peel h
        by_cases hp : MY.buffer > 0 <;> simp only [hp, ↓reduceIte] at h
        · split at h
          · ctx_peel h
            fin
            exact ⟨_, _, c, kY.1, kY.2.1, kY.2.2.1, kY.2.2.2.1, kY.2.2.2.2.1,
              dex_mv kY.2.2.2.2.2 rfl (by assumption)
                (by assumption : DY.totalRewards.toNat + MY.buffer.toNat < 2 ^ 64)
                (fun hsu => by
                  unfold bucketSum
                  dsimp only
                  omega)⟩
          · split at h
            · ctx_peel h
              fin
              exact ⟨_, _, c, kY.1, kY.2.1, kY.2.2.1, kY.2.2.2.1, kY.2.2.2.2.1,
                dex_mv kY.2.2.2.2.2 rfl (by assumption)
                  (by assumption : DY.totalInsurance.toNat + MY.buffer.toNat < 2 ^ 64)
                  (fun hsu => by
                    unfold bucketSum
                    dsimp only
                    omega)⟩
            · fin
              exact ⟨_, _, c, kY⟩
        · fin
          exact ⟨_, _, c, kY⟩
      · fin
        exact ⟨_, _, c, kY⟩
    have tailK (hi hr : Bool) {sX DX MX} (c : Ctx s sX d m p lp DX MX H L) (kX : KeepsInv D M DX MX)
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
      by_cases hs : MX.status == STATUS_RESOLVED <;> simp only [hs, ↓reduceIte] at h
      · ctx_peel h
        have k0 : KeepsInv D M DX { MX with insFronted := 0 } :=
          ⟨⟨kX.1.1, kX.1.2.1, kX.1.2.2.1, Or.inr rfl, fun _ => rfl, kX.1.2.2.2.2.2⟩, kX.2⟩
        by_cases hc : !hi && hr <;> simp only [hc, ↓reduceIte] at h
        · ctx_peel h
          by_cases hp : MX.insurance > 0 <;> simp only [hp, ↓reduceIte] at h
          · ctx_peel h
            exact stepBuf hi hr _ c ⟨k0.1, k0.2.1, k0.2.2.1, k0.2.2.2.1, k0.2.2.2.2.1,
              dex_mv k0.2.2.2.2.2 rfl (by assumption)
                (by assumption : DX.totalRewards.toNat + MX.insurance.toNat < 2 ^ 64)
                (fun hsu => by
                  dsimp [bucketSum] at *
                  omega)⟩ h
          · bdn ba _ hkA
            rw [sw_pubkeyIsZero_state hkA] at h
            exact stepBuf hi hr ba c k0 h
        · bdn ba _ hkA
          rw [sw_pubkeyIsZero_state hkA] at h
          exact stepBuf hi hr ba c k0 h
      · fin
        exact ⟨_, _, c, kX⟩
    by_cases hd : M.realizedPool > 0 <;> simp only [hd, ↓reduceIte] at h
    · ctx_peel h
      have hI1 : MktGlobalInv { M with realizedPool := 0 } :=
        ⟨hI.1, hI.2.1, hI.2.2.1, Or.inl rfl, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
      have hle : M.realizedPool.toNat ≤ D.totalResidual.toNat := by assumption
      by_cases h1 : (!b1) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      · ctx_peel h
        exact tailK true (!b2) c ⟨hI1, rfl, rfl, rfl, rfl,
          dex_mv hC rfl hle (by assumption)
            (fun hsu => by
              simp only [bucketSum] at *
              omega)⟩ (by simpa [h1] using h)
      · by_cases h2 : (!b2) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        · ctx_peel h
          exact tailK false true c ⟨hI1, rfl, rfl, rfl, rfl,
            dex_mv hC rfl hle (by assumption)
              (fun hsu => by
                simp only [bucketSum] at *
                omega)⟩ (by simpa [h1, h2] using h)
        · ctx_peel h
          exact tailK false false c ⟨hI1, rfl, rfl, rfl, rfl,
            dex_mv hC rfl hle (by assumption)
              (fun hsu => by
                simp only [bucketSum] at *
                omega)⟩ (by simpa [h1, h2] using h)
    · ctx_peel h
      exact tailK (!b1) (!b2) c (KeepsInv.refl hI hC) h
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
  ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩, rfl, rfl, rfl, rfl, hC⟩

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