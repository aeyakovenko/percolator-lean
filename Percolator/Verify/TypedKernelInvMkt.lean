/-
  Percolator.Verify.TypedKernelInvMkt
  Market-side shared-kernel invariants (`MktGlobalInv`, `DexBucketsConserved`, `mktFrozenFields`)
  over the `Ctx` / `MemStackOr` frames of `TypedKernelSpecs`.
-/
import Percolator.Verify.TypedKernelSpecs

namespace Percolator.Core.Kernels.Specs.InvMkt

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

theorem u64_eq_zero_of_toNat {x : UInt64} (h : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp h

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
  refine ⟨_, _, c, credit_mkt_inv_spec hI, rfl, rfl, rfl, rfl, hsum, rfl, rfl, rfl, fun hle => ?_⟩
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
    (hm : MktRel D D' M M' stable) (hv : D'.vaultBalance = D.vaultBalance) (hb : bucketSum D' = bucketSum D) :
    KeepsInv D M D' M' := by
  have keys := hm.keys
  simp only [settlementKeys, Prod.mk.injEq] at keys
  obtain ⟨_, mint, vault, _, _, _, _, _, frozen⟩ := keys
  refine ⟨hm.inv hI, frozen, mint, vault, hv, ?_⟩
  unfold DexBucketsConserved bucketSum at *
  grind

theorem sr_of_sp {s s' : SvmState} {n : Nat} (h : StackRoom s n) (e : s'.stackSp = s.stackSp) :
    StackRoom s' n := StackRoom.of_sp_eq h e

/-! ### 2. `closeSingleLegSide` -/
def sOi (l : Bool) : UInt64 := if l then Market.oiLongOff else Market.oiShortOff
def sRaw (l : Bool) : UInt64 := if l then Market.rawBasisLongOff else Market.rawBasisShortOff
def sAdl (l : Bool) : UInt64 := if l then Market.adlLongOff else Market.adlShortOff

def closedSide (long : Bool) (m : Market) (raw oi adl : UInt64) : Market :=
  if long then { m with oiLong := oi, rawBasisLong := m.rawBasisLong - raw, adlLong := adl }
  else { m with oiShort := oi, rawBasisShort := m.rawBasisShort - raw, adlShort := adl }

private theorem adl_read {oi raw a : UInt64} {s t : SvmState}
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : deriveAdlU64 oi raw s = .ok a t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧ a ≤ ADL_ONE ∧
      ∀ m, SpanValid m Market.size → Market.read t m = Market.read s m :=
  let ⟨f, step, bound⟩ := deriveAdl_frame lo hi run
  ⟨f, step, bound, fun _ vm => Market.read_eq_of_memStackOr vm (f.to_memStackOr hi) fun _ _ => id⟩

theorem closeSide_effect (long : Bool) {m raw : Ptr} {w : Bool} {s t : SvmState}
    (vm : SpanValid m Market.size) (room : StackRoom s 16)
    (run : closeSingleLegSide m (sOi long) (sRaw long) (sAdl long) raw w s = .ok () t) :
    ∃ oi adl, adl ≤ ADL_ONE ∧ Market.read t m = closedSide long (Market.read s m) raw oi adl ∧
      StructMemWrites m Market.fieldSpans s t ∧ StackStep s t 16 := by
  have lo := room.1
  have hi := room.2
  have field (off : Ptr) (ok : ⟨off, 8⟩ ∈ Market.fieldSpans) {x : Ptr} (mem : SymExec.WSpan (m + off) 8 x) :
      inFieldSpans m Market.fieldSpans x :=
    ⟨_, ok, (SymExec.WSpan.iff_inSpan (Nat.le_of_lt (vm.subspan (Market.fieldSpans_fit _ ok)).2)).mp mem⟩
  have same {u v : SvmState} (fr : SymExec.SymFrame (fun _ => False) u v) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
      Market.read v m = Market.read u m := Market.read_eq_of_memStackOr vm (fr.to_memStackOr hi) fun _ _ => id
  let oiValue {oi raw a : UInt64} {s t : SvmState} (_ : deriveAdlU64 oi raw s = .ok a t) := oi
  have w_adlShort (u : SvmState) (v : UInt64) := Market.set_adlShort_read m v (s := u)
    (s' := u.writeU64 (m + Market.adlShortOff) v) vm rfl
  have w_adlLong (u : SvmState) (v : UInt64) := Market.set_adlLong_read m v (s := u)
    (s' := u.writeU64 (m + Market.adlLongOff) v) vm rfl
  have w_rawBasisShort (u : SvmState) (v : UInt64) := Market.set_rawBasisShort_read m v (s := u)
    (s' := u.writeU64 (m + Market.rawBasisShortOff) v) vm rfl
  have w_rawBasisLong (u : SvmState) (v : UInt64) := Market.set_rawBasisLong_read m v (s := u)
    (s' := u.writeU64 (m + Market.rawBasisLongOff) v) vm rfl
  have w_oiShort (u : SvmState) (v : UInt64) := Market.set_oiShort_read m v (s := u)
    (s' := u.writeU64 (m + Market.oiShortOff) v) vm rfl
  have w_oiLong (u : SvmState) (v : UInt64) := Market.set_oiLong_read m v (s := u)
    (s' := u.writeU64 (m + Market.oiLongOff) v) vm rfl
  cases long <;> simp only [sOi, sRaw, sAdl, closedSide, Bool.false_eq_true, ↓reduceIte] at run ⊢
  all_goals
    svm_symexec +split run using [closeSingleLegSide, adl_read]
    all_goals
      refine ⟨oiValue hderiveAdlU64, _, by assumption, ?_, ?_, hstack.mono (by omega)⟩
      · dsimp only [oiValue]
        have adlRead := hderiveAdlU64_2 m vm
        try clear hreq
        try have mulRead := same (SymExec.SymFrame.of_mulDiv64 (by omega) hmulDiv) hi
        simp only [*]
        try rfl
      · apply (hframe.to_memStackOr hi).weaken
        intro x hx
        repeat' first | exact False.elim hx | exact field _ (by decide) hx | rcases hx with hx | hx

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
  have run : closeSingleLegSide m (sOi sideLong) (sRaw sideLong) (sAdl sideLong) rawB w s = .ok () s' := by
    cases sideLong <;> exact h
  obtain ⟨oi, adl, bound, read, mem, _⟩ := closeSide_effect sideLong pf.vm hSp run
  rw [hM] at read
  have f := pf.leg hi
  have ctx : Ctx s s' d m p (legPtrAt p slotIdx) D _ H L :=
    ⟨(Dex.read_eq_of_structMemWrites f.vd f.vm Market.fieldSpans_fit f.dm mem).trans hD, read,
      (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vm Market.fieldSpans_fit (spansDisjoint_symm f.mp) mem).trans
        hH,
      (Leg.read_eq_of_structMemWrites f.vl f.vm Market.fieldSpans_fit (spansDisjoint_symm f.ml) mem).trans hL,
      MemStackOr.weaken (fun _ h => Or.inr (Or.inl h)) mem⟩
  refine ⟨_, ctx, ?_, fun _ => ?_⟩
  · cases sideLong
    · exact ⟨⟨hI.1, bound, hI.2.2⟩, rfl, rfl, rfl, rfl, hC⟩
    · exact ⟨⟨bound, hI.2⟩, rfl, rfl, rfl, rfl, hC⟩
  · have sum := legSum_upd Leg.lockedMm pf hi ctx
    rw [ctx.rl, hL] at sum
    omega

/-! ### 3. `sweepResolvedDust` -/
theorem sw_pubkeyIsZero_state {p : Ptr} {r : Bool} {s s' : SvmState} (h : pubkeyIsZero p s = .ok r s') :
    s' = s := PeelFrameAuto.pureM_pubkeyIsZero p s r s' h

theorem sw_KeepsInv_trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : KeepsInv D M D1 M1)
    (h2 : KeepsInv D1 M1 D2 M2) : KeepsInv D M D2 M2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2⟩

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
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market} (c : Ctx s st d m p lp DX MX H L)
        (kX : KeepsInv D M DX MX) (h : tail st = .ok () s') :
        ∃ D' M', Ctx s s' d m p lp D' M' H L ∧ KeepsInv D M D' M' := by
      rw [← tailEq] at h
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
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      refine finish c ?_ h
      refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
      all_goals first | assumption | grind [MktGlobalInv, DexBucketsConserved]
  · fin
    exact ⟨D, M, c, KeepsInv.refl hI hC⟩

/-! ### 4. `settleAndRefreshLeg` -/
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
  ⟨D', M', H', L', c, keeps_of_rel hI hC hm hv hb, hlk.sum pf hi c⟩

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
