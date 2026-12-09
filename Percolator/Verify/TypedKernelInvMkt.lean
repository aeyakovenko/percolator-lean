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

/-! ### 1. `deriveAdlU64` & `creditMarketFromLoser` -/
theorem deriveAdlU64_le_one {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') : r ≤ ADL_ONE :=
  UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ (deriveAdlU64_spec hSp h).2.1)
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

/-! ### 2. `realizeFrontedPnl` / `realizeWinnerPnl` -/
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
theorem fronted_mkt_inv {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - minU pos rPool,
                          insurance := M.insurance - (pos - minU pos rPool),
                          insFronted := M.insFronted + (pos - minU pos rPool),
                          cumFronted := M.cumFronted + (pos - minU pos rPool),
                          totalPosPnl := M.totalPosPnl - pos } :=
  fronted_mkt_inv_s hI hRP hAv hg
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
  · exact ⟨_, _, _, c, keeps_of_rel hI hC ⟨fun _ => fronted_mkt_inv hI hRP hAv ⟨hg1, hg2⟩, rfl, rfl, rfl⟩ hv hb⟩
theorem winner_direct_mkt_inv {M : Market} {pos : UInt64} (hI : MktGlobalInv M)
    (hpR : pos.toNat ≤ M.realizedPool.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } :=
  winner_direct_mkt_inv_s hI hpR
theorem frontedFinish_inv {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) (hAv : M.maxFrontBps = 0 → avail = 0)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    (ret = pos ∧ Ctx s s' d m p lp D M H L ∧ KeepsInv D M D M) ∨
    (ret = 0 ∧ ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M') := by
  obtain ⟨_, ⟨hr0, rfl, _⟩ | ⟨hr0, _⟩⟩ :=
    realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s' c.rd c.rm c.rh c.rl h
  · exact Or.inl ⟨hr0, c, KeepsInv.refl hI hC⟩
  · obtain ⟨D', M', H', c', hk⟩ :=
      realizeFrontedPnl_preserves_mktInv f pos _ _ avail ret s1 s' c.rd c.rm c.rh c.rl hI hC rfl hAv h
    exact Or.inr ⟨hr0, D', M', H', c.trans c', hk⟩
theorem realizeWinnerPnl_preserves_mktInv {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hSp : StackRoom s 8) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ KeepsInv D M D' M' ∧ (ret = posPnl ∨ ret = 0) := by
  have hwo := realizeWinnerPnl_spec f posPnl ret s s' hD hM hH hL hSp h
  obtain ⟨D', M', H', c, -, hb, hv, -, hmRel⟩ :=
    winner_norm_rel hwo fun hr hm0 => hM ▸ realizeWinnerPnl_mf0 h hr (hM ▸ hm0)
  exact ⟨D', M', H', c, keeps_of_rel hI hC hmRel hv hb,
    hwo.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)⟩
theorem sr_of_sp {s s' : SvmState} {n : Nat} (h : StackRoom s n) (e : s'.stackSp = s.stackSp) :
    StackRoom s' n := by
  unfold StackRoom at *
  rwa [e]

/-! ### 3. `closeSingleLegSide` -/
private def sOi (l : Bool) : UInt64 := if l then Market.oiLongOff else Market.oiShortOff
private def sRaw (l : Bool) : UInt64 := if l then Market.rawBasisLongOff else Market.rawBasisShortOff
private def sAdl (l : Bool) : UInt64 := if l then Market.adlLongOff else Market.adlShortOff
private def sGetOi (l : Bool) (M : Market) : UInt64 := if l then M.oiLong else M.oiShort
private def sGetRaw (l : Bool) (M : Market) : UInt64 := if l then M.rawBasisLong else M.rawBasisShort
private def sUpdOi (l : Bool) (M : Market) (v : UInt64) : Market :=
  if l then { M with oiLong := v } else { M with oiShort := v }
private def sUpdRaw (l : Bool) (M : Market) (v : UInt64) : Market :=
  if l then { M with rawBasisLong := v } else { M with rawBasisShort := v }
private def sUpdAdl (l : Bool) (M : Market) (v : UInt64) : Market :=
  if l then { M with adlLong := v } else { M with adlShort := v }
private theorem sRdOi (l : Bool) (m : Ptr) (s : SvmState) :
    s.readU64 (m + sOi l) = sGetOi l (Market.read s m) := by cases l <;> rfl
private theorem sRdRaw (l : Bool) (m : Ptr) (s : SvmState) :
    s.readU64 (m + sRaw l) = sGetRaw l (Market.read s m) := by cases l <;> rfl
private theorem sSet_wM {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) {D : Dex} {M M' : Market}
    {H : PortfolioHeader} {L : Leg} {sp : FieldSpan} (c : Ctx s0 s d m p lp D M H L)
    (hs : Market.read s' m = M' ∧ StructMemWrites m [sp] s s')
    (h1 : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat := by decide) (h2 : sp ∈ Market.fieldSpans := by decide) :
    Ctx s0 s' d m p lp D M' H L := c.wM f h1 h2 hs.1 hs.2
private theorem sSetOi {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (l : Bool) (v : UInt64) (c : Ctx s0 s d m p lp D M H L)
    (h : storeU64 m (sOi l) v s = .ok () s') : Ctx s0 s' d m p lp D (sUpdOi l M v) H L := by
  cases l
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_oiShort _ _ _ _ f.vm h)
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_oiLong _ _ _ _ f.vm h)
private theorem sSetRaw {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (l : Bool) (v : UInt64) (c : Ctx s0 s d m p lp D M H L)
    (h : storeU64 m (sRaw l) v s = .ok () s') : Ctx s0 s' d m p lp D (sUpdRaw l M v) H L := by
  cases l
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_rawBasisShort _ _ _ _ f.vm h)
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_rawBasisLong _ _ _ _ f.vm h)
private theorem sSetAdl {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (l : Bool) (v : UInt64) (c : Ctx s0 s d m p lp D M H L)
    (h : storeU64 m (sAdl l) v s = .ok () s') : Ctx s0 s' d m p lp D (sUpdAdl l M v) H L := by
  cases l
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_adlShort _ _ _ _ f.vm h)
  · exact c.rm ▸ sSet_wM f c (Market.read_after_set_adlLong _ _ _ _ f.vm h)
private theorem sAdlInv (l : Bool) {M : Market} (v : UInt64) (hv : v ≤ ADL_ONE) (h : MktGlobalInv M) :
    MktGlobalInv (sUpdAdl l M v) ∧ mktFrozenFields (sUpdAdl l M v) = mktFrozenFields M := by
  cases l
  · exact ⟨⟨h.1, hv, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, rfl⟩
  · exact ⟨⟨hv, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, rfl⟩
private theorem sInv (l : Bool) {M : Market} (a b c : UInt64) (hc : c ≤ ADL_ONE) (h : MktGlobalInv M) :
    MktGlobalInv (sUpdAdl l (sUpdRaw l (sUpdOi l M a) b) c) ∧
    mktFrozenFields (sUpdAdl l (sUpdRaw l (sUpdOi l M a) b) c) = mktFrozenFields M := by
  cases l
  · exact ⟨⟨h.1, hc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, rfl⟩
  · exact ⟨⟨hc, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, rfl⟩
private theorem close_tail_gen (l : Bool) {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L)
    (hSp : StackRoom s1 8) (hI : MktGlobalInv M) (oiRed r' : UInt64)
    (h : (do let oi' ← checkedSub64 (sGetOi l M) oiRed; storeU64 m (sOi l) oi'; storeU64 m (sRaw l) r'
             let a ← deriveAdlU64 oi' r'; storeU64 m (sAdl l) a : SolanaM Unit) s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M := by
  bdn oi' _ hks
  obtain ⟨_, _, _, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
  bdn _ s2 hk1
  have c := sSetOi f l oi' c hk1
  bdn _ s3 hk2
  have c := sSetRaw f l r' c hk2
  bdn a _ hkA
  obtain ⟨_, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (sr_of_sp hSp (storeU64_sp hk1)) (storeU64_sp hk2)) hkA
  obtain ⟨hi, hf⟩ := sInv l oi' r' a (UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hA)) hI
  exact ⟨_, sSetAdl f l a (c.stackOnly f hst.2.1) h, hi, hf⟩
private theorem closeSingleLegSide_gen (l : Bool) {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) (h : closeSingleLegSide m (sOi l) (sRaw l) (sAdl l) rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have fin' : (∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧
        mktFrozenFields M' = mktFrozenFields M) →
      ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
        (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
    fun ⟨M', c2, hg, ha⟩ => ⟨M', c2, ⟨hg, ha, rfl, rfl, rfl, hC⟩, fun hT => by
      have hs := legSum_upd Leg.lockedMm pf hi c2
      rw [hL, c2.rl] at hs
      omega⟩
  unfold closeSingleLegSide at h
  bdn oi _ hk1
  obtain ⟨hv1, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk1
  rw [sRdOi, hM] at hv1
  subst hv1
  bdn rw0 _ hk2
  obtain ⟨hv2, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hk2
  rw [sRdRaw, hM] at hv2
  subst hv2
  cases w
  · simp only [Bool.not_false, ↓reduceIte] at h
    bdn _ _ hkq
    obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hkq
    bdn r' _ hks
    obtain ⟨_, _, _, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    bdn _ _ hkst
    have c := sSetRaw f l r' c hkst
    bdn a _ hkA
    obtain ⟨_, hA, hst⟩ := deriveAdlU64_spec (sr_of_sp (hSp.mono (by omega)) (storeU64_sp hkst)) hkA
    obtain ⟨hi', hf'⟩ := sAdlInv l (M := sUpdRaw l M r') a (UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hA))
      (by cases l <;> exact hI)
    exact fin' ⟨_, sSetAdl f l a (c.stackOnly f hst.2.1) h, hi', hf'.trans (by cases l <;> rfl)⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    bdn r' _ hks
    obtain ⟨_, _, _, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hks
    by_cases c1 : (sGetOi l M == 0 || sGetRaw l M == 0) = true <;> simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
    · bdn _ _ hkp
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
      exact fin' (close_tail_gen l f c (hSp.mono (by omega)) hI _ r' h)
    · by_cases c2 : (rawB == sGetRaw l M) = true <;> simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
      · bdn _ _ hkp
        obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hkp
        exact fin' (close_tail_gen l f c (hSp.mono (by omega)) hI _ r' h)
      · bdn oiRed _ hkR
        obtain ⟨_, _, hst⟩ := mulDiv64_step (hSp.mono (by omega)) hkR
        exact fin' (close_tail_gen l f (c.stackOnly f hst.2.1)
          (MathSpecs.StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1) hI _ r' h)
theorem close_tail_long {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 8) (hI : MktGlobalInv M)
    (oiRed r' : UInt64)
    (h : (do let oi' ← checkedSub64 M.oiLong oiRed; storeU64 m Market.oiLongOff oi'
             storeU64 m Market.rawBasisLongOff r'; let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlLongOff a : SolanaM Unit) s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M :=
  close_tail_gen true f c hSp hI oiRed r' h
theorem closeSingleLegSide_long_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  closeSingleLegSide_gen true pf hi rawB w s s' hD hM hH hL hSp hI hC h
theorem close_tail_short {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 8) (hI : MktGlobalInv M)
    (oiRed r' : UInt64)
    (h : (do let oi' ← checkedSub64 M.oiShort oiRed; storeU64 m Market.oiShortOff oi'
             storeU64 m Market.rawBasisShortOff r'; let a ← deriveAdlU64 oi' r'
             storeU64 m Market.adlShortOff a : SolanaM Unit) s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M :=
  close_tail_gen false f c hSp hI oiRed r' h
theorem closeSingleLegSide_short_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (rawB : UInt64) (w : Bool) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 16)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB w s = .ok () s') :
    ∃ M', Ctx s s' d m p (legPtrAt p slotIdx) D M' H L ∧ KeepsInv D M D M' ∧
      (H.totalLockedMm.toNat = legSum Leg.lockedMm s p → H.totalLockedMm.toNat = legSum Leg.lockedMm s' p) :=
  closeSingleLegSide_gen false pf hi rawB w s s' hD hM hH hL hSp hI hC h

/-! ### 4. `sweepResolvedDust` -/
theorem sw_pubkeyIsZero_state {p : Ptr} {r : Bool} {s s' : SvmState} (h : pubkeyIsZero p s = .ok r s') :
    s' = s := PeelFrameAuto.pureM_pubkeyIsZero p s r s' h
theorem sw_KeepsInv_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2⟩
def sw_buf (d m : Ptr) (hasInsAuth hasRewRec : Bool) : SolanaM Unit := do
  if !(!(← pubkeyIsZero (Market.ptr_bufferAuth m))) then
    let orphanBuf ← Market.get_buffer m
    if orphanBuf > 0 then
      if hasRewRec then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_rewardAccrued m orphanBuf
        let _ ← Dex.add_totalRewards d orphanBuf
      else if hasInsAuth then
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_insurance m orphanBuf
        let _ ← Dex.add_totalInsurance d orphanBuf
private theorem cons_sub_add {a b x : UInt64} (hle : x.toNat ≤ a.toNat) (had : b.toNat + x.toNat < 2 ^ 64) :
    (a - x).toNat + (b + x).toNat = a.toNat + b.toNat := u64_sub_add hle had
theorem sw_buf_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_buf d m hi hr s1 = .ok () s') : ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_buf at h
  ctx_peel h
  cases v_ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  · fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩
  · ctx_peel h
    by_cases hp : M.buffer > 0 <;> simp only [hp, ↓reduceIte] at h
    · by_cases hrr : hr = true <;> simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h
      · ctx_peel h
        fin
        have := u64_sub_add (by assumption) (by assumption)
        exact ⟨_, _, c, hI, rfl, rfl, rfl, rfl, by unfold DexBucketsConserved at hC ⊢; dsimp only at *; omega⟩
      · by_cases hii : hi = true <;> simp only [hii, Bool.false_eq_true, ↓reduceIte] at h
        · ctx_peel h
          fin
          have := u64_sub_add (by assumption) (by assumption)
          exact ⟨_, _, c, hI, rfl, rfl, rfl, rfl, by unfold DexBucketsConserved at hC ⊢; dsimp only at *; omega⟩
        · fin
          exact ⟨D, M, c, KeepsInv.refl hI hC⟩
    · fin
      exact ⟨D, M, c, KeepsInv.refl hI hC⟩
theorem sw_then {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 s' : SvmState}
    {D0 D1 : Dex} {M0 M1 : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D1 M1 H L)
    (k : KeepsInv D0 M0 D1 M1) (h : sw_buf d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D0 M0 D' M' :=
  let ⟨D2, M2, c2, k2⟩ := sw_buf_inv f hi hr c k.1 k.2.2.2.2.2 h
  ⟨D2, M2, c2, sw_KeepsInv_trans k k2⟩
def sw_tail2 (d m : Ptr) (hi hr : Bool) : SolanaM Unit :=
  if (!hi && hr) = true then do
    let orphanIns ← Market.get_insurance m
    if orphanIns > 0 then do
      Market.set_insurance m 0
      let _ ← Dex.sub_totalInsurance d orphanIns
      let _ ← Market.add_rewardAccrued m orphanIns
      let _ ← Dex.add_totalRewards d orphanIns
      sw_buf d m hi hr
    else sw_buf d m hi hr
  else sw_buf d m hi hr
theorem sw_tail2_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_tail2 d m hi hr s1 = .ok () s') : ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_tail2 at h
  by_cases hc : (!hi && hr) = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    by_cases hp : M.insurance > 0 <;> simp only [hp, ↓reduceIte] at h
    · ctx_peel h
      have := u64_sub_add (by assumption) (by assumption)
      exact sw_then f hi hr c ⟨hI, rfl, rfl, rfl, rfl, by unfold DexBucketsConserved at hC ⊢; dsimp only at *; omega⟩ h
    · exact sw_then f hi hr c (KeepsInv.refl hI hC) h
  · exact sw_then f hi hr c (KeepsInv.refl hI hC) h
theorem sw_front0_inv {M : Market} (hI : MktGlobalInv M) : MktGlobalInv { M with insFronted := 0 } :=
  ⟨hI.1, hI.2.1, hI.2.2.1, Or.inr rfl, fun _ => rfl, hI.2.2.2.2.2⟩
def sw_tail (d m : Ptr) (hi hr : Bool) : SolanaM Unit := do
  if (← Market.get_status m) == STATUS_RESOLVED then
    Market.set_insFronted m 0
    sw_tail2 d m hi hr
theorem sw_tail_inv {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) {s' : SvmState}
    (h : sw_tail d m hi hr s1 = .ok () s') : ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
  unfold sw_tail at h
  ctx_peel h
  by_cases hs : (M.status == STATUS_RESOLVED) = true <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    obtain ⟨D2, M2, c2, k2⟩ := sw_tail2_inv f hi hr c (sw_front0_inv hI) hC h
    exact ⟨D2, M2, c2, sw_KeepsInv_trans ⟨sw_front0_inv hI, rfl, rfl, rfl, rfl, hC⟩ k2⟩
  · fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩
theorem sw_then_tail {d m p lp : Ptr} (f : Frame d m p lp) (hi hr : Bool) {s s1 s' : SvmState}
    {D0 D1 : Dex} {M0 M1 : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D1 M1 H L)
    (k : KeepsInv D0 M0 D1 M1) (h : sw_tail d m hi hr s1 = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D0 M0 D' M' :=
  let ⟨D2, M2, c2, k2⟩ := sw_tail_inv f hi hr c k.1 k.2.2.2.2.2 h
  ⟨D2, M2, c2, sw_KeepsInv_trans k k2⟩
theorem sw_R0_inv {M : Market} (hI : MktGlobalInv M) : MktGlobalInv { M with realizedPool := 0 } :=
  ⟨hI.1, hI.2.1, hI.2.2.1, Or.inl rfl, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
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
    by_cases hd : M.realizedPool > 0 <;> simp only [hd, ↓reduceIte] at h
    · ctx_peel h
      have hle : M.realizedPool.toNat ≤ D.totalResidual.toNat := by assumption
      have hI1 := sw_R0_inv hI
      have finIns : ∀ {sX : SvmState},
          Ctx s sX d m p lp { D with totalResidual := D.totalResidual - M.realizedPool }
            { M with realizedPool := 0 } H L →
          (do let _ ← Market.add_insurance m M.realizedPool; let _ ← Dex.add_totalInsurance d M.realizedPool
              sw_tail d m (!b1) (!b2)) sX = .ok () s' →
          ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := fun cX h => by
        have c := cX
        adM Market.read_after_add_insurance
        adD Dex.read_after_add_totalInsurance
        have := u64_sub_add hle (by assumption)
        exact sw_then_tail f (!b1) (!b2) c
          ⟨hI1, rfl, rfl, rfl, rfl, by unfold DexBucketsConserved at hC ⊢; dsimp only at *; omega⟩ h
      by_cases h1 : (!b1) = true
      · rw [ite_eq_left h1] at h
        exact finIns c h
      · rw [ite_eq_right h1] at h
        by_cases h2 : (!b2) = true
        · rw [ite_eq_left h2] at h
          adM Market.read_after_add_rewardAccrued
          adD Dex.read_after_add_totalRewards
          have := u64_sub_add hle (by assumption)
          exact sw_then_tail f (!b1) (!b2) c
            ⟨hI1, rfl, rfl, rfl, rfl, by unfold DexBucketsConserved at hC ⊢; dsimp only at *; omega⟩ h
        · rw [ite_eq_right h2] at h
          exact finIns c h
    · exact sw_tail_inv f (!b1) (!b2) c hI hC h
  · fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩

/-! ### 5. `settleAndRefreshLeg` -/
theorem st_keeps_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 := sw_KeepsInv_trans h1 h2
theorem st_inv_totPnl {M : Market} {x : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with totalPosPnl := x } := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
theorem st_inv_wind {M : Market} (hI : MktGlobalInv M) : MktGlobalInv { M with status := STATUS_WINDDOWN } :=
  ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
   fun h => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from h) (by decide)⟩
theorem st_keeps_totPnl {D : Dex} {M : Market} (x : UInt64) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D) : KeepsInv D M D { M with totalPosPnl := x } :=
  ⟨st_inv_totPnl hI, rfl, rfl, rfl, rfl, hC⟩
theorem st_keeps_wind {D : Dex} {M : Market} (hI : MktGlobalInv M) (hC : DexBucketsConserved D) :
    KeepsInv D M D { M with status := STATUS_WINDDOWN } := ⟨st_inv_wind hI, rfl, rfl, rfl, rfl, hC⟩
theorem st_inv_bc {M : Market} {x y : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with buffer := x, cumBadDebtPaid := y } :=
  ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
theorem st_wo_inv {M : Market} {sf : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with buffer := M.buffer - minU sf M.buffer,
                          cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                          insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                          insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                          cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                          realizedPool := M.realizedPool +
                            (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } :=
  credit_mkt_inv (capDeb := minU sf M.buffer) (st_inv_bc hI)
theorem st_sfl_inv {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (hI : MktGlobalInv M) (hC : DexBucketsConserved D)
    (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧ KeepsInv D M D' M' :=
  let ⟨_, _, _, _, D', M', H', L', c, _, _, _, hv, _, _, hb, _, _, _⟩ :=
    settleFirewallLoss_spec f posPnl loss allowBankrupt s s' ret hD hM hH hL h
  let hm := settleFirewallLoss_mktRel f posPnl loss allowBankrupt s s' ret hD hM hH hL h
  ⟨D', M', H', L', c, keeps_of_rel hI hC (c.rd ▸ c.rm ▸ hm) hv hb⟩
theorem st_tailK_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8)) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    ∃ D' M' H' L', Ctx s1 s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' :=
  let ⟨_, D', M', H', L', c, hb, hv, _, _, hm⟩ :=
    tailK_spec pf hi curSlot pp r0 r s1 s' hD hM hH hL hSp hRW h
  ⟨D', M', H', L', c, keeps_of_rel hI hC hm hv hb⟩
theorem st_finK_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8)) (hI : MktGlobalInv M)
    (hC : DexBucketsConserved D)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    ∃ D' M' H' L', Ctx s1 s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ KeepsInv D M D' M' :=
  let ⟨_, D', M', H', L', c, hb, hv, _, _, hm⟩ :=
    finK_spec pf hi curSlot kSide pp r0 r s1 s' hD hM hH hL hSp hRW h
  ⟨D', M', H', L', c, keeps_of_rel hI hC hm hv hb⟩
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
  let ⟨⟨D', M', H', L', _, _, _, _, _, c, _, hb, hv, _, _, _, hm⟩, _⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  ⟨D', M', H', L', c, keeps_of_rel hI hC hm hv hb⟩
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

/-! ### 6. Combined `closeSingleLegSide` / `sweepResolvedDust` -/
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

end Percolator.Core.Kernels.Specs.InvMkt
