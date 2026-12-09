/- Liquidation phase boundaries, stack budgets, and state invariants. -/
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.MathAuto
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedLiqMeta
import LeanSVM.Verify.SymExec

namespace Percolator.Verify.TypedLiqPhases

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedKernelInvPfl
open LeanSVM.Verify.MathAuto (toNat_sub_eq)
open Percolator.Verify.TypedChainComposition (MktGlobalInv DexBucketsConserved mktFrozenFields)

local macro "adlBody " m:term:max side:term:max rawClose:term:max k:(term:max)? : term => do
  let tail ← match k with
    | some k => pure #[← `(Lean.Parser.Term.doSeqItem| $k:term)]
    | none => pure #[]
  `(do
    let oiL ← Market.get_oiLong $m
    let oiS ← Market.get_oiShort $m
    let rL  ← Market.get_rawBasisLong $m
    let rS  ← Market.get_rawBasisShort $m
    let minOi := if oiL < oiS then oiL else oiS
    let oiSide  := if $side == SIDE_LONG then oiL else oiS
    let rawSide := if $side == SIDE_LONG then rL  else rS
    let effProp ← proportionalOiForRawU64 $rawClose oiSide rawSide
    let eff := if effProp < minOi then effProp else minOi
    let rL' ← checkedSub64 rL (if $side == SIDE_LONG  then $rawClose else 0)
    let rS' ← checkedSub64 rS (if $side == SIDE_SHORT then $rawClose else 0)
    let remOi := minOi - eff
    let sameSideRem := if $side == SIDE_LONG then rL' else rS'
    let belowFloor :=
      (eff == minOi && sameSideRem > 0) ||
      (eff < minOi &&
       ((rL' > 0 && (← deriveAdlU64 remOi rL') < ADL_MIN) ||
        (rS' > 0 && (← deriveAdlU64 remOi rS') < ADL_MIN)))
    if belowFloor then
      Market.set_status $m STATUS_WINDDOWN
      if $side == SIDE_LONG then
        closeSingleLegSide $m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff $rawClose true
      else
        closeSingleLegSide $m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff $rawClose true
    else
      let oiL' := oiL - eff
      let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      Market.set_oiLong $m oiL'
      Market.set_oiShort $m oiS'
      Market.set_rawBasisLong $m rL'
      Market.set_rawBasisShort $m rS'
      Market.set_adlLong $m (← deriveAdlU64 oiL' rL')
      Market.set_adlShort $m (← deriveAdlU64 oiS' rS')
    $tail:doSeqItem*)

/-- Mode-0 proportional-OI and ADL updates on an active market. -/
def adlActive (mData : Ptr) (side : UInt8) (rawClose : UInt64) : SolanaM Unit :=
  adlBody mData side rawClose

/-- Active-market ADL with the handler's debit and free continuation. -/
def adlActiveK (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) : SolanaM Unit :=
  adlBody mData side rawClose k

theorem ite_bind_solana {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]

theorem adlActiveK_eq (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) :
    adlActiveK mData side rawClose k = (adlActive mData side rawClose >>= fun _ => k) := by
  unfold adlActiveK adlActive
  simp only [bind_assoc, ite_bind_solana]

set_option hygiene false in
/-- `M`-struct setter step that also threads `StackRoom` through the (stack-neutral) store. -/
local macro "setMs " readback:ident stackSp:ident : tactic =>
  `(tactic| (bd
             have hsp := $stackSp _ _ _ _ hk
             obtain ⟨r, w⟩ := $readback _ _ _ _ f.vm hk
             rw [c.rm] at r
             have c := c.wM f (by decide) (by decide) r w
             have hSp := hSp.of_sp_eq hsp))

/-- Tail of `adlActive`: guard + six stores (parameterised by the joined values). -/
def adlTail (mData : Ptr) (oiL' oiS' rL' rS' : UInt64) : SolanaM Unit := do
  SolanaM.require (decide (oiL' ≤ rL') && decide (oiS' ≤ rS')) PErr.invalidParams
  Market.set_oiLong mData oiL'
  Market.set_oiShort mData oiS'
  Market.set_rawBasisLong mData rL'
  Market.set_rawBasisShort mData rS'
  let a ← deriveAdlU64 oiL' rL'
  Market.set_adlLong mData a
  let b ← deriveAdlU64 oiS' rS'
  Market.set_adlShort mData b

theorem adlTail_inv {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (hSp : StackRoom s1 16)
    (hI : MktGlobalInv M) (oiL' oiS' rL' rS' : UInt64)
    (h : adlTail m oiL' oiS' rL' rS' s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hI
  unfold adlTail at h
  bd
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp hk
  have hs' := hs.symm
  subst hs'
  setMs Market.read_after_set_oiLong Market.set_oiLong_stackSp
  setMs Market.read_after_set_oiShort Market.set_oiShort_stackSp
  setMs Market.read_after_set_rawBasisLong Market.set_rawBasisLong_stackSp
  setMs Market.read_after_set_rawBasisShort Market.set_rawBasisShort_stackSp
  bd
  obtain ⟨-, hA, hst⟩ := deriveAdlU64_spec (hSp.mono (by omega)) hk
  have c := c.stackOnly f hst.2.1
  have hSp := StackStep.room_after (need := 8) (k := 8) (hSp.mono (by omega)) hst.1
  setMs Market.read_after_set_adlLong Market.set_adlLong_stackSp
  bd
  obtain ⟨-, hB, hst2⟩ := deriveAdlU64_spec hSp hk
  have c := c.stackOnly f hst2.2.1
  obtain ⟨r, w⟩ := Market.read_after_set_adlShort _ _ _ _ f.vm h
  rw [c.rm] at r
  exact ⟨_, c.wM f (by decide) (by decide) r w, ⟨UInt64.le_iff_toNat_le.mpr (by rwa [c_adl_one]),
    UInt64.le_iff_toNat_le.mpr (by rwa [c_adl_one]), h3, h4, h5, h6⟩, rfl⟩

/-- `deriveAdlU64` as a `svm_symexec` stack rule. -/
private theorem adl_rule {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') : StackStep s s' 8 := (deriveAdlU64_spec hSp h).2.2.1

/-- `deriveAdlU64` followed by the `adl` store lowers the stack by at most `8`. -/
theorem adl_store_step (oi r : UInt64) (m adlOff : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : (do storeU64 m adlOff (← deriveAdlU64 oi r) : SolanaM Unit) s = .ok () s') : StackStep s s' 8 := by
  svm_symexec h using [adl_rule]
  exact hstack

/-- `adlTail` lowers the stack pointer by at most `16` bytes. -/
theorem adlTail_stack (m : Ptr) (oiL' oiS' rL' rS' : UInt64) {s s' : SvmState} (hSp : StackRoom s 16)
    (h : adlTail m oiL' oiS' rL' rS' s = .ok () s') : StackStep s s' 16 := by
  unfold adlTail at h
  svm_symexec h using [adl_rule]
  exact hstack

/-- Tail of the wind-down `closeSingleLegSide`: three stores and one `deriveAdlU64`. -/
theorem cs_tail (m oiOff rawOff adlOff oiRed oi r' : UInt64) {s s' : SvmState} (hSp : StackRoom s 8)
    (h : (do let oi' ← checkedSub64 oi oiRed
             storeU64 m oiOff oi'
             storeU64 m rawOff r'
             storeU64 m adlOff (← deriveAdlU64 oi' r') : SolanaM Unit) s = .ok () s') : StackStep s s' 8 := by
  svm_symexec h using [adl_rule]
  exact hstack

/-- `closeSingleLegSide` lowers the stack pointer by at most `16` bytes. -/
theorem closeSingleLegSide_stack (m oiOff rawOff adlOff rawB : UInt64) (w : Bool) {s s' : SvmState}
    (hSp : StackRoom s 16) (h : closeSingleLegSide m oiOff rawOff adlOff rawB w s = .ok () s') :
    StackStep s s' 16 := by
  unfold closeSingleLegSide at h
  svm_symexec +split h using [adl_rule]
  all_goals exact hstack.mono (by omega)

theorem stackLe {s1 s2 s3 s4 : SvmState} (h1 : StackStep s1 s2 8) (h2 : StackStep s2 s3 8)
    (h3 : StackStep s3 s4 8) : StackStep s1 s4 24 := (h1.trans h2).trans h3

theorem adlActive_inv {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s0 s1 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s1 d m p (legPtrAt p slotIdx) D M H L) (hSp : StackRoom s1 48)
    (hI : MktGlobalInv M) (hC : DexBucketsConserved D) (side : UInt8) (rawClose : UInt64)
    (h : adlActive m side rawClose s1 = .ok () s') :
    ∃ M', Ctx s0 s' d m p (legPtrAt p slotIdx) D M' H L ∧ MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields M ∧
      StackStep s1 s' 40 := by
  have f := pf.leg hi
  unfold adlActive at h
  gtM Market.get_oiLong_ok_iff
  gtM Market.get_oiShort_ok_iff
  gtM Market.get_rawBasisLong_ok_iff
  gtM Market.get_rawBasisShort_ok_iff
  dsimp only at h
  obtain ⟨eP, sP, hP, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hst⟩ := proportionalOiForRawU64_spec (hSp.mono (by omega)) hP
  have c1 := c.stackOnly f hst.2.1
  have hSp1 : StackRoom sP 40 := hst.1.room_after hSp
  obtain ⟨rL', s3, hk3, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨-, -, -, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk3
  obtain ⟨rS', s4, hk4, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  obtain ⟨-, -, -, rfl⟩ := (checkedSub64_ok_iff _ _ _ _ _ _).mp hk4
  obtain ⟨a1, s5, hk5, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, -, hst5⟩ := deriveAdlU64_spec (hSp1.mono (by omega)) hk5
  have c5 := c1.stackOnly f hst5.2.1
  have hSp5 : StackRoom s5 24 := hst5.1.room_after (hSp1.mono (by omega))
  obtain ⟨a2, s6, hk6, h6⟩ := (bind_ok_iff _ _ _ _ _).mp h5
  obtain ⟨-, -, hst6⟩ := deriveAdlU64_spec (hSp5.mono (by omega)) hk6
  have c6 := c5.stackOnly f hst6.2.1
  have hSp6 : StackRoom s6 16 := hst6.1.room_after hSp5
  have hSt6 : StackStep s1 s6 24 := stackLe hst.1 hst5.1 hst6.1
  generalize hmn : (if M.oiLong < M.oiShort then M.oiLong else M.oiShort) = mn at h6
  generalize heff : (if eP < mn then eP else mn) = eff at h6
  by_cases hbf : (((eff == mn) && decide ((if (side == SIDE_LONG) = true then rL' else rS') > 0)) ||
    (decide (eff < mn) && (decide (rL' > 0) && decide (a1 < ADL_MIN) ||
      decide (rS' > 0) && decide (a2 < ADL_MIN)))) = true
  · simp only [hbf, ↓reduceIte] at h6
    obtain ⟨_, s7, hk7, h7⟩ := (bind_ok_iff _ _ _ _ _).mp h6
    have hsp7 := Market.set_status_stackSp _ _ _ _ hk7
    obtain ⟨r7, w7⟩ := Market.read_after_set_status m STATUS_WINDDOWN s6 s7 f.vm hk7
    rw [c6.rm] at r7
    have c7 := c6.wM f (by decide) (by decide) r7 w7
    have hSp7 : StackRoom s7 16 := sr_of_sp hSp6 hsp7
    have hI7 : MktGlobalInv { M with status := STATUS_WINDDOWN } :=
      ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, fun hs => absurd hs (by decide : STATUS_WINDDOWN ≠ _)⟩
    obtain ⟨M', cClose, hK, -⟩ :=
      closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG) rawClose true s7 s' c7.rd c7.rm c7.rh c7.rl
        hSp7 hI7 hC h7
    have hStClose : StackStep s7 s' 16 := by
      by_cases hSL : (side == SIDE_LONG) = true <;> simp only [hSL, Bool.false_eq_true, ↓reduceIte] at h7 <;>
        exact closeSingleLegSide_stack _ _ _ _ _ _ hSp7 h7
    exact ⟨M', c7.trans cClose, hK.1, hK.2.1, (StackStep.of_sp hSt6 hsp7).trans hStClose⟩
  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h6
    obtain ⟨M', c', hM', hA'⟩ := adlTail_inv f c6 hSp6 hI _ _ _ _ h6
    exact ⟨M', c', hM', hA', hSt6.trans (adlTail_stack _ _ _ _ _ hSp6 h6)⟩

/-! ### Shared phase-conclusion shape -/

/-- The three state predicates carried by every liquidation phase. -/
def LiqInv (d m p : Ptr) (s : SvmState) : Prop :=
  MktGlobalInv (Market.read s m) ∧ DexBucketsConserved (Dex.read s d) ∧ PflMmExactRead s p

/-- What every liquidation phase guarantees: under `LiqInv` the post-state satisfies `LiqInv` with unchanged
    market authority keys, and memory changed only inside the `Dex`/`Market`/portfolio footprint (plus the stack). -/
def LiqKeeps (d m p : Ptr) (s s' : SvmState) : Prop :=
  LiqInv d m p s → LiqInv d m p s' ∧ mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) ∧
    MemStackOr s s' (PflFoot d m p)

theorem LiqKeeps.refl (d m p : Ptr) (s : SvmState) : LiqKeeps d m p s s :=
  fun h => ⟨h, rfl, MemStackOr.refl _ _⟩

theorem LiqKeeps.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : LiqKeeps d m p s1 s2)
    (h2 : LiqKeeps d m p s2 s3) : LiqKeeps d m p s1 s3 := fun h => by
  obtain ⟨i2, k2, w2⟩ := h1 h
  obtain ⟨i3, k3, w3⟩ := h2 i2
  exact ⟨i3, k3.trans k2, MemStackOr.trans_same w2 w3⟩

/-- A `PflKernelInv` step (credit/debit/…, writing only `activeLegs` in the market) is a `LiqKeeps` step. -/
theorem LiqKeeps.of_pfl {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') : LiqKeeps d m p s s' := by
  obtain ⟨hP, hD, ⟨a, hM⟩, hW⟩ := h
  exact fun ⟨hI, hC, hPf⟩ => ⟨⟨by rwa [hM], by rwa [hD], hP hPf⟩, (congrArg _ hM).trans rfl, hW⟩

/-- A context step that only changes the market and leaves `Dex`/header/leg bit-for-bit unchanged is a
    `LiqKeeps` step as soon as the market record keeps its invariant and authority keys. -/
theorem LiqKeeps.of_mktCtx {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} {M' : Market}
    (c : Ctx s s' d m p (legPtrAt p slotIdx) (Dex.read s d) M' (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)))
    (hK : LiqInv d m p s → MktGlobalInv M' ∧ mktFrozenFields M' = mktFrozenFields (Market.read s m)) :
    LiqKeeps d m p s s' := by
  intro hInv
  obtain ⟨hI', hA⟩ := hK hInv
  obtain ⟨-, hC, hPf⟩ := hInv
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl] at hs
  refine ⟨⟨c.rm ▸ hI', c.rd ▸ hC, ?_⟩, c.rm ▸ hA, MemStackOr.weaken (fun x hx => wall_pflFoot pf hi hx) c.w⟩
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh]
  omega

/-! ### Phase 3: mode-0 branch -/

/-- The mode-0 branch of `handleLiquidate` (market-status dispatch) followed by the victim-leg debit / free. -/
def mode0Phase (mData fData : Ptr) (slotIdx : UInt64) (side : UInt8) (rawClose curSlot : UInt64) :
    SolanaM Unit := do
  if (← Market.get_status mData) == STATUS_WINDDOWN then
    if side == SIDE_LONG then
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
    else
      closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
  else
    adlActive mData side rawClose
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- The `debitLegRaw` + `freeLegIfEmpty` tail. -/
theorem debitFree_keeps {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (rawClose curSlot : UInt64) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : (do debitLegRaw m p slotIdx rawClose curSlot
             freeLegIfEmpty p slotIdx : SolanaM Unit) s = .ok () s') :
    LiqKeeps d m p s s' := by
  obtain ⟨u, s1, hk1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hP, -, hD, hM, -, -, hW⟩ := freeLegIfEmpty_preserves_lockedMm pf hi s1 s' h2
  have hL := legPtrAt_toNat pf hi
  have : Leg.size.toNat = 104 := rfl
  have : PflOff.size.toNat = 976 := rfl
  refine (LiqKeeps.of_pfl (debitLegRaw_preserves_inv pf hi s s1 hSp hk1)).trans fun ⟨hI, hC, hPf⟩ =>
    ⟨⟨by rwa [hM], by rwa [hD], hP hPf⟩, by rw [hM], MemStackOr.weaken (fun x hx => Or.inr (Or.inr ?_)) hW⟩
  unfold inSpan at hx ⊢
  omega

/-- **Phase 3 (`liq_mode0_phase_preserves`)**: the mode-0 ADL/OI branch (`WINDDOWN` single-leg close or the active
    proportional OI reduction with `deriveAdlU64`, `ADL_MIN` dust snap and the six market stores), followed by
    `debitLegRaw` and `freeLegIfEmpty`, preserves `MktGlobalInv`, the market authority keys,
    `DexBucketsConserved` and the victim's `PflMmExact`, writing only inside the `Dex`/`Market`/portfolio footprint. -/
theorem liq_mode0_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 128)
    (h : mode0Phase m p slotIdx side rawClose curSlot s = .ok () s') :
    LiqKeeps d m p s s' := by
  have c : Ctx s s d m p (legPtrAt p slotIdx) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p slotIdx)) := Ctx.init
  unfold mode0Phase at h
  obtain ⟨st, s1, hk1, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨-, hs1⟩ := (Market.get_status_ok_iff _ _ _ _).mp hk1
  have hs1' := hs1.symm
  subst hs1'
  -- common wrapper for the three market-update arms
  have wrap : ∀ {sB : SvmState}, LiqKeeps d m p s sB → StackStep s sB 48 →
      (do debitLegRaw m p slotIdx rawClose curSlot
          freeLegIfEmpty p slotIdx : SolanaM Unit) sB = .ok () s' → LiqKeeps d m p s s' := fun {sB} kB stB hB =>
    kB.trans (debitFree_keeps pf hi rawClose curSlot (StackStep.room_after (need := 40) (k := 48)
      (hSp.mono (by omega)) stB) hB)
  split at h1 -- WINDDOWN: a `closeSingleLegSide` arm (either side, wind-down flag set), else active ADL
  · rw [← ite_bind_solana] at h1
    obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    refine wrap (fun hInv => ?_) ?_ h2
    · obtain ⟨M', c2, hK, -⟩ := closeSingleLegSide_preserves_inv pf hi (side == SIDE_LONG) rawClose true s sB
        rfl rfl rfl rfl (hSp.mono (by omega)) hInv.1 hInv.2.1 hkc
      exact LiqKeeps.of_mktCtx pf hi c2 (fun _ => ⟨hK.1, hK.2.1⟩) hInv
    · by_cases hl : (side == SIDE_LONG) = true <;> simp only [hl, ↓reduceIte, Bool.false_eq_true] at hkc <;>
        exact (closeSingleLegSide_stack _ _ _ _ _ _ (hSp.mono (by omega)) hkc).mono (by omega)
  · obtain ⟨u, sB, hkc, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
    intro hInv
    obtain ⟨M', c2, hM', hA', stA⟩ := adlActive_inv pf hi c (hSp.mono (by omega)) hInv.1 hInv.2.1 side rawClose hkc
    exact wrap (LiqKeeps.of_mktCtx pf hi c2 (fun _ => ⟨hM', hA'⟩)) (stA.mono (by omega)) h2 hInv

/-! ### Phase 2: fee / CPI block -/

local macro "feeBody " dData:term:max fData:term:max lp:term:max freeCap:term:max legLock:term:max
    liqFee:term:max tokProg:term:max vaultPda:term:max mint:term:max liqTok:term:max dexKeyPtr:term:max
    k:(term:max)? : term => do
  let tail ← match k with
    | some k => pure #[← `(Lean.Parser.Term.doSeqItem| $k:term)]
    | none => pure #[]
  `(do
    if $liqFee > 0 then
      let feeFree := if $liqFee < $freeCap then $liqFee else $freeCap
      let feeLock := $liqFee - feeFree
      if feeFree > 0 then
        PortfolioHeader.set_capital $fData ($freeCap - feeFree)
      if feeLock > 0 then
        Leg.set_lockedMm $lp ($legLock - feeLock)
        let _ ← PortfolioHeader.sub_totalLockedMm $fData feeLock
      let _ ← Dex.sub_totalCapital $dData $liqFee
      let _ ← Dex.sub_vaultBalance $dData $liqFee
      let dec  ← Dex.get_decimals $dData
      let bump ← Dex.get_vaultBump $dData
      LeanSVM.CPI.tokenTransferCheckedSigned $tokProg $vaultPda $mint $liqTok $vaultPda $liqFee dec
        TAG_DEX_VAULT $dexKeyPtr bump
    $tail:doSeqItem*)

/-- Debit free capital, locked margin and dex buckets before the signed fee transfer. -/
def liqFeeBlock (dData fData lp : Ptr) (freeCap legLock liqFee : UInt64)
    (tokProg vaultPda mint liqTok dexKeyPtr : Ptr) : SolanaM Unit :=
  feeBody dData fData lp freeCap legLock liqFee tokProg vaultPda mint liqTok dexKeyPtr

/-- The two dex-bucket debits and the two reads that feed the SPL transfer. -/
theorem dexSubs_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s1 sF : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s1 d m p lp D M H L) (fee : UInt64)
    (T : UInt8 → UInt8 → SolanaM Unit)
    (h : (do let _ ← Dex.sub_totalCapital d fee
             let _ ← Dex.sub_vaultBalance d fee
             let dec ← Dex.get_decimals d
             let bump ← Dex.get_vaultBump d
             T dec bump : SolanaM Unit) s1 = .ok () sF) :
    ∃ sD : SvmState, Ctx s0 sD d m p lp
      ({ D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee } : Dex) M H L ∧
      fee.toNat ≤ D.totalCapital.toNat ∧ fee.toNat ≤ D.vaultBalance.toNat ∧
      sD.stackSp = s1.stackSp ∧ T D.decimals D.vaultBump sD = .ok () sF := by
  bd
  have e1 : _ := subU64At_sp hk
  obtain ⟨r, rv, rn, ro, w⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd hk
  rw [c.rd] at r rv rn ro
  have c := c.wD f (by decide) (by decide) r w
  bd
  have e2 : _ := subU64At_sp hk
  obtain ⟨r', rv', rn', ro', w'⟩ := Dex.read_after_sub_vaultBalance _ _ _ _ _ _ f.vd hk
  rw [c.rd] at r' rv' rn' ro'
  have c := c.wD f (by decide) (by decide) r' w'
  getD Dex.get_decimals_ok_iff
  getD Dex.get_vaultBump_ok_iff
  exact ⟨_, c, ro, ro', by rw [e2, e1], h⟩

/-- The fee amount charged against free capital (the rest comes out of the victim leg's lock). -/
def feeFreeOf (liqFee freeCap : UInt64) : UInt64 := if liqFee < freeCap then liqFee else freeCap

/-- Dex record after the fee: `C` and `V` both drop by the fee. -/
def feeDex (D : Dex) (fee : UInt64) : Dex :=
  { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee }

theorem liqFeeBlock_readback {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.magic = (PortfolioHeader.read s p).magic ∧ H'.dex = (PortfolioHeader.read s p).dex ∧
      L'.active = (Leg.read s (legPtrAt p slotIdx)).active ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  let ff := feeFreeOf liqFee freeCap
  let fl := liqFee - ff
  have hff : ff.toNat = min liqFee.toNat freeCap.toNat := by
    unfold ff feeFreeOf
    split <;> u64_arith
  have hfl : fl.toNat = liqFee.toNat - ff.toNat := toNat_sub_eq (by omega)
  have sub_add {x y : UInt64} (hxy : y.toNat ≤ x.toNat) : (x - y).toNat + y.toNat = x.toNat := by
    rw [toNat_sub_eq hxy, Nat.sub_add_cancel hxy]
  let H := PortfolioHeader.read s p
  let L := Leg.read s (legPtrAt p slotIdx)
  let lp := legPtrAt p slotIdx
  let T := fun dec bump => LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee dec TAG_DEX_VAULT t5 bump
  let next := do
    let _ ← Dex.sub_totalCapital d liqFee
    let _ ← Dex.sub_vaultBalance d liqFee
    let dec ← Dex.get_decimals d
    let bump ← Dex.get_vaultBump d
    T dec bump
  let f := pf.leg hi
  have eq_zero {x : UInt64} (hx : ¬ 0 < x) : x = 0 :=
    UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun h0 => hx (UInt64.lt_iff_toNat_lt.mpr h0))
  unfold liqFeeBlock at h
  by_cases hp : liqFee > 0
  · simp only [hp, ↓reduceIte] at h
    change (do
      if ff > 0 then PortfolioHeader.set_capital p (freeCap - ff)
      if fl > 0 then
        Leg.set_lockedMm lp (legLock - fl)
        let _ ← PortfolioHeader.sub_totalLockedMm p fl
      next) s = .ok () sF at h
    obtain ⟨s1, c1, sp1, h⟩ :
        ∃ s1, Ctx s s1 d m p lp (Dex.read s d) (Market.read s m) { H with capital := freeCap - ff } L ∧
          s1.stackSp = s.stackSp ∧
          (do
            if fl > 0 then
              Leg.set_lockedMm lp (legLock - fl)
              let _ ← PortfolioHeader.sub_totalLockedMm p fl
            next) s1 = .ok () sF := by
      by_cases hf : ff > 0
      · simp only [hf, ↓reduceIte] at h
        obtain ⟨_, s1, hs, hn⟩ := (bind_ok_iff ..).mp h
        obtain ⟨hr, hw⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp hs
        exact ⟨s1, Ctx.init.wH f (by decide) (by decide) hr hw, storeU64_sp hs, hn⟩
      · simp only [hf, ↓reduceIte] at h
        have hh : { H with capital := freeCap - ff } = H := by rw [eq_zero hf, UInt64.sub_zero, ← hH]
        refine ⟨s, ?_, rfl, h⟩
        rw [hh]
        exact Ctx.init
    obtain ⟨s2, c2, sp2, hle, h⟩ :
        ∃ s2, Ctx s s2 d m p lp (Dex.read s d) (Market.read s m)
          { H with capital := freeCap - ff, totalLockedMm := H.totalLockedMm - fl }
          { L with lockedMm := legLock - fl } ∧
          s2.stackSp = s1.stackSp ∧ fl.toNat ≤ H.totalLockedMm.toNat ∧ next s2 = .ok () sF := by
      by_cases hl : fl > 0
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨_, sL, hsL, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨rL, wL⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl hsL
        rw [c1.rl] at rL
        have cL := c1.wL f (by decide) (by decide) rL wL
        obtain ⟨_, s2, hsH, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨rH, -, -, hle, wH⟩ := PortfolioHeader.read_after_sub_totalLockedMm _ _ _ _ _ _ f.vp hsH
        rw [cL.rh] at rH hle
        exact ⟨s2, cL.wH f (by decide) (by decide) rH wH, (subU64At_sp hsH).trans (storeU64_sp hsL), hle, h⟩
      · simp only [hl, ↓reduceIte] at h
        have hz := eq_zero hl
        have hh : { H with capital := freeCap - ff, totalLockedMm := H.totalLockedMm - fl } =
            { H with capital := freeCap - ff } := by simp [hz]
        have hl : { L with lockedMm := legLock - fl } = L := by rw [hz, UInt64.sub_zero, ← hL]
        exact ⟨s1, by rwa [hh, hl], rfl, by simp [hz], h⟩
    obtain ⟨sD, cD, hc, hv, spD, ht⟩ := dexSubs_spec f c2 liqFee T h
    exact Or.inr ⟨UInt64.lt_iff_toNat_lt.mp hp, sD, _, _, cD, rfl, rfl, rfl,
      sub_add (by omega), sub_add hle, sub_add (by omega), hc, hv, spD.trans (sp2.trans sp1), ht⟩
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨eq_zero hp, ((pure_ok_iff ..).mp h).2⟩

theorem liqFeeBlock_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ (sD : SvmState) (H' : PortfolioHeader) (L' : Leg),
      Ctx s sD d m p (legPtrAt p slotIdx) (feeDex (Dex.read s d) liqFee) (Market.read s m) H' L' ∧
      H'.capital.toNat + (feeFreeOf liqFee freeCap).toNat = freeCap.toNat ∧
      H'.totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      L'.lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat = legLock.toNat ∧
      liqFee.toNat ≤ (Dex.read s d).totalCapital.toNat ∧ liqFee.toNat ≤ (Dex.read s d).vaultBalance.toNat ∧
      sD.stackSp = s.stackSp ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  rcases liqFeeBlock_readback pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with
    hzero | ⟨hpos, sD, H', L', c, -, -, -, hcap, htl, hlk, hC, hV, hsp, hT⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨hpos, sD, H', L', c, hcap, htl, hlk, hC, hV, hsp, hT⟩

/-- **Phase 2 (`liq_fee_phase_preserves`), state level.**  Either the fee is `0` and nothing happens, or the
    debit half of the fee block moves the state to `sD` such that
    * `DexBucketsConserved` holds again (`C` and `V` both drop by exactly `liqFee`),
    * `PflMmExactRead` holds again (`totalLockedMm` and the victim leg's `lockedMm` both drop by `feeLock`),
    * `MktGlobalInv` and the market authority keys are untouched,
    * only the `Dex`/`Market`/portfolio footprint (plus stack) changed and the stack pointer is unchanged,
    and the remaining action is exactly the vault-PDA-signed `tokenTransferCheckedSigned` of `liqFee` from `sD`. -/
theorem liq_fee_phase_preserves {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (freeCap legLock liqFee : UInt64) (t1 t2 t3 t4 t5 : Ptr) {s sF : SvmState}
    (hInv : LiqInv d m p s)
    (hH : (PortfolioHeader.read s p).capital = freeCap) (hL : (Leg.read s (legPtrAt p slotIdx)).lockedMm = legLock)
    (hLe : liqFee.toNat ≤ freeCap.toNat + legLock.toNat)
    (h : liqFeeBlock d p (legPtrAt p slotIdx) freeCap legLock liqFee t1 t2 t3 t4 t5 s = .ok () sF) :
    (liqFee = 0 ∧ sF = s) ∨
    (0 < liqFee.toNat ∧ ∃ sD : SvmState,
      LiqInv d m p sD ∧ mktFrozenFields (Market.read sD m) = mktFrozenFields (Market.read s m) ∧
      MemStackOr s sD (PflFoot d m p) ∧ sD.stackSp = s.stackSp ∧
      (Dex.read sD d).totalCapital.toNat + liqFee.toNat = (Dex.read s d).totalCapital.toNat ∧
      (Dex.read sD d).vaultBalance.toNat + liqFee.toNat = (Dex.read s d).vaultBalance.toNat ∧
      (PortfolioHeader.read sD p).totalLockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        (PortfolioHeader.read s p).totalLockedMm.toNat ∧
      (Leg.read sD (legPtrAt p slotIdx)).lockedMm.toNat + (liqFee - feeFreeOf liqFee freeCap).toNat =
        legLock.toNat ∧
      LeanSVM.CPI.tokenTransferCheckedSigned t1 t2 t3 t4 t2 liqFee (Dex.read s d).decimals TAG_DEX_VAULT t5
        (Dex.read s d).vaultBump sD = .ok () sF) := by
  rcases liqFeeBlock_spec pf hi freeCap legLock liqFee t1 t2 t3 t4 t5 hH hL hLe h with
    h0 | ⟨hpos, sD, H', L', c, hcap, htl, hlk, hC, hV, hsp, hT⟩
  · exact Or.inl h0
  · right
    obtain ⟨hI, hD, hP⟩ := hInv
    have hs := legSum_upd Leg.lockedMm pf hi c
    rw [c.rl] at hs
    have hTC := toNat_sub_eq hC
    have hVB := toNat_sub_eq hV
    have hF : Dex.read sD d = { Dex.read s d with
      totalCapital := (Dex.read s d).totalCapital - liqFee, vaultBalance := (Dex.read s d).vaultBalance - liqFee } :=
      c.rd
    refine ⟨hpos, sD, ⟨c.rm ▸ hI, ?_, ?_⟩, by rw [c.rm], c.w.weaken (fun _ hx => wall_pflFoot pf hi hx), hsp, ?_, ?_,
      c.rh ▸ htl, c.rl ▸ hlk, hT⟩
    · unfold DexBucketsConserved at hD ⊢
      simp only [hF]
      omega
    · unfold PflMmExactRead legSumRead sumLockedMm at hP ⊢
      rw [c.rh]
      have hLn := congrArg UInt64.toNat hL
      omega
    all_goals
      simp only [hF]
      omega

/-! ### Phase 1: structural peel of `handleLiquidate` -/

section Peel

open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels
open Percolator.Verify.TypedLiqMeta (MPq mp_sEff mp_eqc mp_lcc mp_cmaf)

/-- Fee debit and signed transfer with the handler's mode dispatch as continuation. -/
def liqFeeThen (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) : SolanaM Unit :=
  feeBody (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
    tokProg vault mint liqTok (AccountView.keyPtr dex) tail

theorem liqFeeThen_eq (dex victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (freeCap legLock liqFee : UInt64) (tail : SolanaM Unit) :
    liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock liqFee tail =
      (liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) >>= fun _ => tail) := by
  unfold liqFeeThen liqFeeBlock
  by_cases hf : liqFee > 0
  · simp only [hf, ↓reduceIte]
    by_cases hA : (if liqFee < freeCap then liqFee else freeCap) > 0 <;>
    by_cases hB : (liqFee - if liqFee < freeCap then liqFee else freeCap) > 0 <;>
      simp only [hA, hB, ↓reduceIte, bind_assoc]
  · simp only [hf, ↓reduceIte, pure_bind]

theorem sideEffQty_stepOK (mData : Ptr) (side : UInt8) (rawB r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideEffQty mData side rawB s = .ok r s') : StepOK s s' 8 := by
  unfold sideEffQty at h
  svm_peel_ext_all h
  exact (effQtyCeil_spec hSp h).2

theorem sideCloseCap_stepOK (mData : Ptr) (side : UInt8) (rawB r : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 8) (h : sideCloseCap mData side rawB s = .ok r s') : StepOK s s' 8 := by
  unfold sideCloseCap at h
  svm_peel_ext_all h
  exact (legCloseCap_spec hSp h).2

/-- A metadata-preserving kernel run with a `StepOK` bound, as a `svm_symexec` rule conclusion. -/
private theorem rk {α : Type} {m : SolanaM α} {k : Nat} (hp : SvmMetaPres m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') (st : StepOK s s' k) : StackStep s s' k ∧ StepOK s s' k ∧ MPq s s' :=
  ⟨st.1, st, MPq.of_pres hp h⟩

private theorem sEff_r {mData : Ptr} {side : UInt8} {rawB r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : sideEffQty mData side rawB s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_sEff _ _ _) h (sideEffQty_stepOK _ _ _ _ hSp h)

private theorem mdc_r {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (SvmMetaPres.mdc _ _ _) h (mulDiv64Ceil_step hSp h).2.2

private theorem eqc_r {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_eqc _ _ _) h (effQtyCeil_spec hSp h).2

private theorem lcc_r {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StackStep s s' 8 ∧ StepOK s s' 8 ∧ MPq s s' :=
  rk (mp_lcc _ _ _) h (legCloseCap_spec hSp h).2

private theorem cmaf_r {eff oi raw mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    StackStep s s' 16 ∧ StepOK s s' 16 ∧ MPq s s' :=
  rk (mp_cmaf _ _ _ _ _ _) h (computeMarginWithAdlFloor_spec hSp h).2

/-- Everything after the freshness loop up to (and including) the mode dispatch `tail`. -/
def liqPostFresh (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) : SolanaM Unit := do
  let avail ← checkedAdd64 freeCap legLock
  let eq ← checkedAdd64 avail posPnl
  SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
  SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
  let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
  let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
  let notional ← mulDiv64Ceil closeEff mark POS_SCALE
  let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
  let fee := if maxFee < avail then maxFee else avail
  if remRaw > 0 then
    let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
    let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide mark mmBps minMm
    let postEq ← checkedAdd64 (avail - fee) posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
  liqFeeThen dex victim liqTok mint vault tokProg lp freeCap legLock fee tail

theorem liqPostFresh_split (dex mkt victim liqTok mint vault tokProg : AccountView) (lp : Ptr)
    (posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64) (mode side : UInt8)
    (tail : SolanaM Unit) {s0 sPost : SvmState} (hSp : StackRoom s0 64)
    (h : liqPostFresh dex mkt victim liqTok mint vault tokProg lp posPnl rawClose remRaw freeCap legLock legMm
      shortfall mode side tail s0 = .ok () sPost) :
    ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK s0 sFeeIn 56 ∧
      Percolator.Verify.TypedLiqMeta.MPq s0 sFeeIn ∧
      liqFee.toNat ≤ freeCap.toNat + legLock.toNat ∧ (mode = 1 ∨ 0 < shortfall.toNat) ∧
      liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim) lp freeCap legLock liqFee
        tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
      tail sFee = .ok () sPost := by
  unfold liqPostFresh at h
  svm_symexec +split h using [sEff_r, mdc_r, eqc_r, lcc_r, cmaf_r]
  all_goals
    rw [liqFeeThen_eq] at h
    obtain ⟨_, sFee, hblk, htail⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hmd := mulDiv64_step (StackStep.room_after (need := 8) (k := 16) (hSp.mono (by omega))
      (hsideEffQty_1.trans hmulDiv64Ceil_1).1) hmulDiv
    have st3 := (hsideEffQty_1.trans hmulDiv64Ceil_1).trans hmd.2.2
    have m3 := (hsideEffQty_2.trans hmulDiv64Ceil_2).trans (MPq.of_pres (SvmMetaPres.md _ _ _) hmulDiv)
    have e := LeanSVM.Verify.MathAuto.toNat_add_eq hadd
    refine ⟨_, _, sFee, ?_, ?_, ?_, hreq_1.imp_right UInt64.lt_iff_toNat_lt.mp, hblk, htail⟩
    · first
        | exact ((st3.trans heffQtyCeil_1).trans hlegCloseCap_1).trans hcomputeMarginWithAdlFloor_1
        | exact st3.mono (by omega)
    · first
        | exact ((m3.trans heffQtyCeil_2).trans hlegCloseCap_2).trans hcomputeMarginWithAdlFloor_2
        | exact m3
    · split
      · have := UInt64.lt_iff_toNat_lt.mp ‹_›
        omega
      · omega

local macro "peel " h:ident " with " v:ident st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "skipStep " h:ident : tactic =>
  `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)

local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)

local macro "readByte " h:ident : tactic =>
  `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)

private theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) :
    (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa [hp] using h⟩
  · exact Or.inr ⟨hp, by simpa [hp] using h⟩

/-- The victim-leg debit followed by the free-if-empty step (the join point of the mode dispatch). -/
def debitFreeK (mData fData : Ptr) (slotIdx rawClose curSlot : UInt64) : SolanaM Unit := do
  debitLegRaw mData fData slotIdx rawClose curSlot
  freeLegIfEmpty fData slotIdx

/-- The mode dispatch of `handleLiquidate` (mode 1 takeover inline; mode 0 = status dispatch / ADL), each arm
    followed by the debit/free join point (literal structure of the compiled handler). -/
def liqTail (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) : SolanaM Unit := do
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  let fData := AccountView.dataPtr pfl
  if mode == 1 then
    SolanaM.require (shortfall == 0) PErr.insufficientMargin
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    let liqPfl   ← AccountView.nextCursor tokProg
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
    debitFreeK mData fData slotIdx rawClose curSlot
  else
    if (← Market.get_status mData) == STATUS_WINDDOWN then
      if side == SIDE_LONG then
        closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawClose true
      else
        closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawClose true
      debitFreeK mData fData slotIdx rawClose curSlot
    else
      adlActiveK mData side rawClose (debitFreeK mData fData slotIdx rawClose curSlot)

/-- For `mode ≠ 1` the dispatch is exactly Phase 3's `mode0Phase`. -/
theorem liqTail_mode0 (dex mkt pfl tokProg : AccountView) (progId : Ptr) (n shortfall : UInt64) (mode side : UInt8)
    (rawClose curSlot mid freshCtx slotIdx : UInt64) (hm : ¬ mode = 1) :
    liqTail dex mkt pfl tokProg progId n shortfall mode side rawClose curSlot mid freshCtx slotIdx =
      mode0Phase (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx side rawClose curSlot := by
  unfold liqTail
  have hm' : ¬ (mode == 1) = true := by simpa using hm
  simp only [hm', Bool.false_eq_true, ↓reduceIte, adlActiveK_eq]
  unfold mode0Phase debitFreeK
  rfl

/-- `m` can succeed from some state with result `v`. -/
def Run {α : Type} (m : SolanaM α) (v : α) : Prop := ∃ s s' : SvmState, m s = .ok v s'

/-- The close quantity chosen by `handleLiquidate` (bankruptcy / zero / oversize request ⟹ full leg). -/
def liqRawClose (shortfall freeCap legLock reqQty rawB : UInt64) : UInt64 :=
  if (decide (shortfall > 0) || freeCap == 0 && legLock == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) = true
  then rawB else reqQty

/-- **Phase 1 (`liq_peel_phases`)**: structural peel of `handleLiquidate` into
    unpack → settle (`sIn ⟶ sSettle`) → freshness loop (`sFresh0 ⟶ sFresh`) → pre-fee reads (`sFresh ⟶ sFeeIn`)
    → fee block (`sFeeIn ⟶ sFee`) → mode dispatch `liqTail` (`sFee ⟶ sPost`).  The post-fresh half is stated
    under the premise `StackRoom sFresh 64` (nothing yet bounds the stack drop of settle / the freshness loop). -/
theorem liq_peel_phases {input : Ptr} {s sPost : SvmState}
    (h : handleLiquidate input s = .ok () sPost) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (parsed : SvmState) (mode side : UInt8)
      (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
      (sIn sSettle sFresh0 sFresh : SvmState),
      LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
      mode ≤ 1 ∧ Run (Input.numAccounts input) n ∧ Run (loadOptU8 slice.ptr slice.len 1) mode ∧
      Run (loadOptU64 slice.ptr slice.len 2) reqQty ∧ Run Percolator.Core.Kernels.getClockSlot curSlot ∧
      Run (Market.get_marketId (AccountView.dataPtr mkt)) mid ∧
      Run (findLegLoop (AccountView.dataPtr victim) mid 0) slotIdx ∧ slotIdx < MAX_LEGS ∧
      Run (Leg.get_side (legPtrAt (AccountView.dataPtr victim) slotIdx)) side ∧ side ≠ SIDE_FLAT ∧
      Run (Leg.get_rawBasis (legPtrAt (AccountView.dataPtr victim) slotIdx)) rawB ∧ 0 < rawB.toNat ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        slotIdx curSlot (mode == 0) sIn = .ok shortfall sSettle ∧
      Run (stackAlloc 40) freshCtx ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) freshCtx curSlot 0 false sFresh0 = .ok () sFresh ∧
      (StackRoom sFresh 64 →
        ∃ (liqFee : UInt64) (sFeeIn sFee : SvmState), StepOK sFresh sFeeIn 56 ∧
          liqFee.toNat ≤ (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital.toNat +
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm.toNat ∧
          (mode = 1 ∨ 0 < shortfall.toNat) ∧
          liqFeeBlock (AccountView.dataPtr dex) (AccountView.dataPtr victim)
            (legPtrAt (AccountView.dataPtr victim) slotIdx)
            (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
            (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm liqFee
            tokProg vault mint liqTok (AccountView.keyPtr dex) sFeeIn = .ok () sFee ∧
          liqTail dex mkt victim tokProg pid n shortfall mode side
            (liqRawClose shortfall (PortfolioHeader.read sSettle (AccountView.dataPtr victim)).capital
              (Leg.read sSettle (legPtrAt (AccountView.dataPtr victim) slotIdx)).lockedMm reqQty rawB)
            curSlot mid freshCtx slotIdx sFee = .ok () sPost) := by
  unfold handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  peel h with n sn hn
  peel h with mode sm hmode
  passCheck h with hMode
  peel h with reqQty sq hq
  -- account checks, market / portfolio DEX association, vault and mint, liquidator destination ≠ vault
  iterate 5 skipStep h
  readByte h
  passCheck h with hActive
  peel h with curSlot afterClock hClock
  skipStep h -- oracle freshness
  peel h with mid sMid hMid
  peel h with i located hLocate -- find victim's leg
  passCheck h with hIndex
  skipStep h -- leg market key
  peel h with side sSide hSide
  peel h with rawB sRaw hRaw
  passCheck h with hOpen
  peel h with shortfall settled hSettle -- settle victim
  unfold PortfolioHeader.get_capital Leg.get_lockedMm Leg.get_cachedMm Leg.get_posPnl at h
  svm_peel_ext_all h
  iterate 2 skipStep h -- market pointer array allocation and initialization
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | passCheck h with hCount
       skipStep h
       skipStep h
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try skipStep h)
  all_goals
    peel h with trail trailState hTrail
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context stContext hContext
    iterate 5 skipStep h
    peel h with fresh beforeFee hFresh
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hOpen
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, parsed, mode, side, n, reqQty, rawB, i,
      curSlot, mid, shortfall, context, _, settled, _, beforeFee, hParse, of_decide_eq_true hMode,
      ⟨_, _, hn⟩, ⟨_, _, hmode⟩, ⟨_, _, hq⟩, ⟨_, _, hClock⟩, ⟨_, _, hMid⟩, ⟨_, _, hLocate⟩,
      of_decide_eq_true hIndex, ⟨_, _, hSide⟩, hOpen.1, ⟨_, _, hRaw⟩,
      UInt64.lt_iff_toNat_lt.mp hOpen.2, hSettle, ⟨_, _, hContext⟩, hFresh, fun hRoom => ?_⟩
    obtain ⟨lf, sFeeIn, sFee, hst, -, hrest⟩ :=
      liqPostFresh_split dex mkt victim liqTok mint vault tokProg _ _ _ _ _ _ _ _ _ _
        (liqTail dex mkt victim tokProg pid n shortfall mode side _ curSlot mid context i) hRoom h
    exact ⟨lf, sFeeIn, sFee, hst, hrest⟩

end Peel

/-! ### Phase 2, chain level: the vault-PDA-signed SPL fee transfer -/

section SplHalf

open Percolator.Verify.TypedChainComposition (TypedWorld)
open Percolator.Verify.TypedCommitAndSplBridge

/-- **Phase 2 (`liq_fee_phase_spl`)**: composition of the state-level fee debit (`V' + liqFee = V`) with
    `VaultXfer.spl_signed_transfer_debit_or_credit`.  `X` is the bundled SPL transfer of the fee call
    (`sD ⟶ sF`); it is tied to the peeled call by `X.amount = liqFee` and `X.keySeedPtr = dex key pointer`
    (the call equation itself is the field `X.hOk`).  The result speaks about `commitTx … sF`, the state right
    after the fee block (lifting past the mode tail is the follow-up pass).
    * `txDexKey = w.dexKey`: the vault is debited by exactly `liqFee` (mint/owner/delegate preserved, initialised),
      `S' = S - liqFee`, `V' = V - liqFee`, hence `S + V' ≤ S' + V`;
    * `txDexKey ≠ w.dexKey`: `w.vaultKey` is never debited (credited or untouched), `w.dexKey` is untouched
      (`V' = V`), hence `S ≤ S'` and `S + V' ≤ S' + V`. -/
theorem liq_fee_phase_spl (w : TypedWorld) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sD sF : SvmState}
    (X : VaultXfer w c metas signers ix hCpi sD sF) (hInv : w.Inv c)
    (hMid : ∀ (k : Pubkey) (a : ChainAcct), (k = w.vaultKey ∨ k = w.dexKey) → c.accts k = some a →
      MidAgrees c metas signers ix w.progId sD k a)
    (liqFee : UInt64) (hAmt : X.amount = liqFee) (txDexKey : Pubkey)
    (hSeedKey : readPubkey sD X.keySeedPtr = txDexKey) (Vpre Vpost : Nat)
    (hV : Vpost + liqFee.toNat = Vpre)
    (hAuthA : txDexKey = w.dexKey → (metas[X.S.iAuth]'X.S.hiAuth).key = w.vaultKey) :
    (txDexKey = w.dexKey →
      ∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
        (commitTx c metas signers sF).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ liqFee.toNat ≤ vA.splAmount.toNat ∧
        vA'.splAmount.toNat + liqFee.toNat = vA.splAmount.toNat ∧
        w.splBal (commitTx c metas signers sF) + liqFee.toNat = w.splBal c ∧
        w.splBal c + Vpost ≤ w.splBal (commitTx c metas signers sF) + Vpre) ∧
    (txDexKey ≠ w.dexKey →
      (metas[X.S.iAuth]'X.S.hiAuth).key ≠ w.vaultKey ∧
      (∃ vA vA' : ChainAcct, c.accts w.vaultKey = some vA ∧
        (commitTx c metas signers sF).accts w.vaultKey = some vA' ∧
        vA'.isInitSplTokenV1 ∧ vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
        vA'.splDelegateOpt = 0 ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat) ∧
      w.splBal c ≤ w.splBal (commitTx c metas signers sF) ∧
      (commitTx c metas signers sF).accts w.dexKey = c.accts w.dexKey ∧
      w.vaultBal (commitTx c metas signers sF) = w.vaultBal c ∧
      w.splBal c + w.vaultBal (commitTx c metas signers sF) ≤
        w.splBal (commitTx c metas signers sF) + w.vaultBal c) := by
  obtain ⟨hDeb, hCred⟩ := X.spl_signed_transfer_debit_or_credit hInv hMid
  refine ⟨fun hEq => ?_, fun hNe => ?_⟩
  · obtain ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := hDeb (hAuthA hEq)
    rw [hAmt] at h7 h8 h9
    exact ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7, by omega, h9, by omega⟩
  · obtain ⟨hA, -, vA, vA', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hCred (fun hEq => hNe (hSeedKey ▸ hEq))
    have hVe : w.vaultBal (commitTx c metas signers sF) = w.vaultBal c := by
      unfold TypedWorld.vaultBal Chain.acctOrEmpty
      rw [h9]
    exact ⟨hA, ⟨vA, vA', h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, hVe, by omega⟩

end SplHalf

end Percolator.Verify.TypedLiqPhases
