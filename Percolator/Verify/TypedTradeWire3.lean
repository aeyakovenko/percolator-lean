/-
  Percolator.Verify.TypedTradeWire3
  Discharges the remaining 2 of 6 `TradeOpsPres` obligations of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.WireAuto
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedTradeAndLiqSpecs
namespace Percolator.Verify.TypedTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W
theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl
theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop}
    (hb : b1 ≤ b2) (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) :
    MemBelowBoundOr b2 s s' W2 :=
  fun x hx => h x fun h12 => hx (h12.imp (fun h1 => Nat.lt_of_lt_of_le h1 hb) (hw x))
theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)
theorem MemBelowSpOr.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (hSp : s2.stackSp.toNat ≤ s1.stackSp.toNat)
    (h23 : MemBelowSpOr s2 s3 W) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hSp (fun _ h => h))
theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := SymExec.MemBelowBoundOr.to_memStackOr h hHi
theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop}
    (_hv : SpanValid base sz) (hLo : STACK_MEM_HI.toNat ≤ base.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) :
    AccMemUnchanged s s' base sz := by
  exact HandlerAuto.MemBelowBoundOr.read_eq_of_disj h (Nat.le_trans hHi hLo) hDisj
private theorem MemBelowBoundOr.mono_bound {b1 b2 : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hb : b1 ≤ b2) (h : MemBelowBoundOr b1 s s' W) : MemBelowBoundOr b2 s s' W :=
  MemBelowBoundOr.weaken hb (fun _ hw => hw) h
private theorem storeU8_belowSp {base sz off : UInt64} {v : UInt8} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat)
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  LeanSVM.Verify.HandlerAuto.storeU8_belowSp
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
private theorem storeU64_belowSp {base sz off v : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  LeanSVM.Verify.HandlerAuto.storeU64_belowSp (hv.field_noWrap hFit).2.1
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
private theorem addU64AtErr_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : addU64AtErr base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  LeanSVM.Verify.HandlerAuto.addU64AtErr_belowSp (hv.field_noWrap hFit).2.1
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
private theorem subU64At_belowSp {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r s') :
    MemBelowSpOr s s' (inSpan base sz) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  LeanSVM.Verify.HandlerAuto.subU64AtErr_belowSp (hv.field_noWrap hFit).2.1
    (fun _ hx => Or.inr (hv.inSpan_sub hFit hx)) h
/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOKB.refl (s : SvmState) (k : Nat) : StepOKB s s k :=
  ⟨StackStep.refl s k, MemBelowBoundOr.refl _ s _, rfl⟩
theorem StepOKB.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StepOKB s1 s2 k1) (h2 : StepOKB s2 s3 k2) : StepOKB s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, MemBelowSpOr.trans h1.2.1 h1.1.2 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOKB.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOKB s s' k1) (hle : k1 ≤ k2) :
    StepOKB s s' k2 :=
  ⟨KernelSpecs.stackStep_mono h.1 hle, h.2⟩
theorem StepOKB.weaken {s s' : SvmState} {k : Nat} {W : Ptr → Prop} (h : StepOKB s s' k) :
    MemBelowSpOr s s' W := h.2.1.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)
/-! ### Record-level preservation predicates matching `TypedChainGlobalInvAt` & `AuthFrozen` -/
def DexPres (D D' : Dex) : Prop :=
  D'.magic = D.magic ∧
  D'.quoteMint = D.quoteMint ∧
  D'.vaultPda = D.vaultPda ∧
  D'.vaultBalance = D.vaultBalance ∧
  (DexBucketsConserved D → DexBucketsConserved D')
theorem DexPres.refl (D : Dex) : DexPres D D := ⟨rfl, rfl, rfl, rfl, id⟩
theorem DexPres.trans {D1 D2 D3 : Dex} (h12 : DexPres D1 D2) (h23 : DexPres D2 D3) : DexPres D1 D3 :=
  let ⟨a1, a2, a3, a4, a5⟩ := h12
  let ⟨b1, b2, b3, b4, b5⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5 ∘ a5⟩
def MktPres (M M' : Market) : Prop :=
  M'.magic = M.magic ∧
  M'.dex = M.dex ∧
  M'.status = M.status ∧
  M'.maxFrontBps = M.maxFrontBps ∧
  M'.resolvedNum = M.resolvedNum ∧
  M'.resolvedDen = M.resolvedDen ∧
  mktFrozenFields M' = mktFrozenFields M ∧
  (MktGlobalInv M → MktGlobalInv M')
theorem MktPres.refl (M : Market) : MktPres M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
private theorem MktPres.setTotalPosPnl (M : Market) (pnl : UInt64) :
    MktPres M { M with totalPosPnl := pnl } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem MktPres.trans {M1 M2 M3 : Market} (h12 : MktPres M1 M2) (h23 : MktPres M2 M3) : MktPres M1 M3 :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h12
  let ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8 ∘ a8⟩
/-- Sum of `lockedMm` over active leg slots (`active ≠ 0`), matching `TypedChainComposition.legSum`. -/
def activeLockedSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat).sum
def PflExact (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = activeLockedSum s p
def PflPres (s s' : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex ∧
  (PflExact s p → PflExact s' p)
theorem PflPres.refl (s : SvmState) (p : Ptr) : PflPres s s p := ⟨rfl, rfl, id⟩
theorem PflPres.trans {s1 s2 s3 : SvmState} {p : Ptr} (h12 : PflPres s1 s2 p) (h23 : PflPres s2 s3 p) :
    PflPres s1 s3 p :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun h => h23.2.2 (h12.2.2 h)⟩
/-- Intermediate per-portfolio initial margin & freshness check (H2b). -/
def PortImOk (s : SvmState) (p slot : Ptr) : Prop :=
  let H := PortfolioHeader.read s p
  H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (legPtrAt p j)
    L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm
theorem activeLockedSum_ge (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ activeLockedSum s p := by
  simpa only [activeLockedSum, UInt64.ofNat_toNat, hAct, ↓reduceIte] using le_sum (fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat) i.toNat hi
theorem activeLockedSum_upd {s s' : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p +
      (if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm.toNat) =
    activeLockedSum s p +
      (if (Leg.read s' (legPtrAt p i)).active = 0 then 0 else (Leg.read s' (legPtrAt p i)).lockedMm.toNat) := by
  have h := sum_update
    (fun j =>
      let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
      if L.active = 0 then 0 else L.lockedMm.toNat)
    (fun j =>
      let L := Leg.read s' (legPtrAt p (UInt64.ofNat j))
      if L.active = 0 then 0 else L.lockedMm.toNat)
    i.toNat 8 hi (fun j hj hne => by
      dsimp only
      rw [hOth (UInt64.ofNat j) (Verify.ofNat_lt8 hj) (ofNat_ne hj hne)])
  unfold activeLockedSum
  simpa only [UInt64.ofNat_toNat] using h
theorem activeLockedSum_eq_of_unchanged {s s' : SvmState} {p : Ptr}
    (hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p = activeLockedSum s p := by
  unfold activeLockedSum
  congr 1
  exact List.map_congr_left fun j hj => by
    rw [hAll (UInt64.ofNat j) (Verify.ofNat_lt8 (List.mem_range.mp hj))]
theorem legPtrAt_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {j x : UInt64} (hj : j.toNat < 8)
    (hx : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x := by
  have hPtr := legPtrAt_toNat pf hj
  unfold inSpan at hx ⊢
  consts
  omega
/-- Pairwise-disjoint `Dex`, `Market`, and two `Portfolio` accounts. -/
structure QuadFrame (d m pL pS : Ptr) : Prop where
  pfL : PFrame d m pL
  pfS : PFrame d m pS
  disjLS : spansDisjoint pL PflOff.size pS PflOff.size
theorem QuadFrame.swap {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
def DexMktWall (d m : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x
def MktPflWall (m p : Ptr) (x : Ptr) : Prop :=
  inSpan m Market.size x ∨ inSpan p PflOff.size x
def TriWall (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x
/-- Whole 4-account memory footprint for `tradeCore` / `tradeNettedCore`. -/
def QuadWall (d m pL pS : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x
private theorem QuadWall_symm {d m pL pS : Ptr} : ∀ {x}, QuadWall d m pL pS x → QuadWall d m pS pL x := by
  rintro x (h | h | h | h) <;> simp only [QuadWall, h, true_or, or_true]
private theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x}
    (h : TriWall d m pL x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h <;> simp only [QuadWall, h, true_or, or_true]
private theorem pfl_reads_of_unchanged {p : Ptr} {s s' : SvmState}
    (hv : SpanValid p PflOff.size) (h : AccMemUnchanged s s' p PflOff.size) :
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  consts
  have hp := hv.2
  have ha : ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS := by
    refine ⟨hv.1, ?_⟩
    simp only [c_max, c_hdr, c_leg]
    omega
  refine ⟨PortfolioHeader.read_eq_of_mem_agree (hv.mono (by decide)) ?_, fun j hj => ?_⟩
  · intro x hx
    refine h x ?_
    unfold inSpan at hx ⊢
    omega
  · rw [legPtrAt_eq]
    have hJ : j.toNat < MAX_LEGS.toNat := by omega
    have hPtr := ha.slotPtr_toNat hJ
    simp only [c_hdr, c_leg] at hPtr
    exact Leg.read_eq_of_mem_agree (ha.arraySlot_spanValid hJ)
      (fun x hx => h x (by
        unfold inSpan at hx ⊢
        rw [hPtr] at hx
        omega))
private theorem PflPres.of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩
theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (TriWall d m pL)) :
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pS ∧ (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size := by
    refine hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => ?_)
    rcases hW with h | h | h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.disjLS) h hx
  obtain ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged pf.vp hUnch
  refine ⟨hHdr, hLegs, PflPres.of_reads hHdr hLegs, ?_⟩
  · intro slot ⟨hIm, hAll⟩
    refine ⟨hHdr ▸ hIm, fun j hj hAct hSide => ?_⟩
    rw [hLegs j hj] at hAct hSide ⊢
    exact hAll j hj hAct hSide
private theorem PortImOk_of_stackOnly {d m p : Ptr} (pf : PFrame d m p)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (fun _ => False)) {slot : Ptr}
    (h : PortImOk s p slot) : PortImOk s' p slot := by
  have hUnch : AccMemUnchanged s s' p PflOff.size :=
    hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF)
  obtain ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged pf.vp hUnch
  refine ⟨hHdr ▸ h.1, fun j hj hAct hSide => ?_⟩
  rw [hLegs j hj] at hAct hSide ⊢
  exact h.2 j hj hAct hSide
/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/
local instance {a b err : Ptr} : SvmPeel.PureOp (requireKeyEq a b err) :=
  ⟨PureM.requireKeyEq a b err⟩
local macro "pbind'" h:ident v:rcasesPat s:rcasesPat h1:ident : tactic =>
  `(tactic| (
    have __tmp := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h
    clear $h
    rcases __tmp with ⟨$v, $s, $h1, $h⟩))
open Lean Elab Tactic Meta in
/-- The `_ok_iff` lemma of the leading pure action of `h : (m >>= f) s = .ok r s'`: generated
struct getters/guards (`T.get_f`, `T.require_f`), `SolanaM.require`, and `loadU8`/`loadU64`. -/
private def peelLemma? (h : Name) : TacticM (Option Name) := withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h).type
  let some (_, lhs, _) := ty.eq? | return none
  let a := lhs.appFn!.headBeta
  unless a.isAppOf ``Bind.bind && a.getAppNumArgs == 6 do return none
  let some c := a.getAppArgs[4]!.getAppFn.constName? | return none
  if c == ``SolanaM.require then return some ``require_ok_iff
  let .str p s := c | return none
  let env ← getEnv
  if env.contains (.str p (s ++ "_ok_iff")) then return some (.str p (s ++ "_ok_iff"))
  let svm := Name.str `LeanSVM.Verify (s ++ "_ok_iff")
  return if env.contains svm then some svm else none
open Lean Elab Tactic Meta in
/-- Peel every leading pure getter/guard/load step of `h`, substituting the read values into the
continuation and stopping at the first step it cannot peel; guard facts stay anonymous. -/
local elab "pgets " h:ident : tactic => do
  let mut n := 0
  while n < 64 do
    let some lem ← peelLemma? h.getId | break
    let saved ← saveState
    try
      evalTactic (← `(tactic| (
        have _t := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h
        clear $h
        obtain ⟨_v, _s, _h1, $h:ident⟩ := _t
        obtain ⟨_hv, _hs⟩ := ($(mkIdent lem) ..).mp _h1
        clear _h1
        subst _s
        try subst _v)))
    catch _ =>
      saved.restore
      break
    n := n + 1
  if n == 0 then throwError "pgets: no pure leading step to peel"
/-- Peel one `>>=` from `h`, binding value/state/step and keeping the continuation as `h`. -/
local macro "pb " h:ident v:rcasesPat s:rcasesPat hh:ident : tactic =>
  `(tactic| obtain ⟨$v, $s, $hh, $h⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $h)
/-- Peel one bind step and obtain `pat := a hh` from it. -/
local macro "os " h:ident s:rcasesPat hh:ident pat:rcasesPat a:term:max : tactic =>
  `(tactic| (
    pb $h _ $s $hh
    obtain $pat := ($a) $hh))
local macro "ov " h:ident v:rcasesPat s:rcasesPat hh:ident pat:rcasesPat a:term:max : tactic =>
  `(tactic| (
    pb $h $v $s $hh
    obtain $pat := ($a) $hh))
/-- A footprint-free `StepFrame` is a `StepOKB`. -/
private theorem StepOKB.of_frame {s s' : SvmState} {k : Nat}
    (f : AccountFrameAuto.StepFrame (fun _ => False) k s s') : StepOKB s s' k :=
  ⟨f.stack, f.mem, f.slotEq⟩
/-- The `svm_symexec` rule shape (`SymFrame` + `StackStep` conjuncts) of a `StepFrame`. -/
private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f
theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    r = s.slot ∧ StepOKB s s' 40 := by
  have hr : LeanSVM.getClockSlot s = .ok r s' := by
    unfold Percolator.Core.Kernels.getClockSlot at h
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64, u64_add_0] using h
  have hSp1 := hSp.1
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by u64_arith
  obtain ⟨hv, hSlot, hAfter, hMem⟩ := DoStep.do_getClockSlot_ok (by omega) (by u64_arith) hr
  have hAft : s'.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hAfter, hSub]
  refine ⟨hv, ⟨by omega, by omega⟩, fun x hx => hMem x fun hb => hx (Or.inl ?_), hSlot⟩
  have h40 : (40 : UInt64).toNat = 40 := rfl
  unfold inSpan at hb
  omega
@[local svm_symexec_rule]
private theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have hMeta : SvmMetaPres Percolator.Core.Kernels.getClockSlot :=
    SvmMetaPres.bind (SvmMetaPres.stackAlloc _) fun _ =>
      SvmMetaPres.bind (SvmMetaPres.sysGetClock _) fun _ =>
        SvmMetaPres.seqRight (SvmMetaPres.require _ _) (SvmMetaPres.loadU64 _ _)
  exact ⟨mid, hMeta.cpiHandler clock, hMeta.callerProgramId clock, ⟨mem, stack.2, slotEq⟩, stack, rest⟩
private theorem mulDiv64Sat_rule {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64Sat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64Sat]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem mulDiv64CeilSat_rule {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64CeilSat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64CeilSat]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem legCloseCap_stepB {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCap rawB oi raw s = .ok r s') :
    StepOKB s s' 8 := by
  svm_symexec +split h using [legCloseCap]
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
private theorem computeMarginReq_stepB {eff mark bps r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginReq eff mark bps s = .ok r s') :
    StepOKB s s' 16 := by
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
private theorem cmaf_rule {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') (hSp : StackRoom s 16) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  svm_symexec +split h using [computeMarginWithAdlFloor, computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem activeEffQty_rule {isAct : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (h : activeEffQty isAct rawB oi raw s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [activeEffQty, effQtyCeil]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem deriveAdlU64_stepB {oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : deriveAdlU64 oi raw s = .ok r s') :
    r ≤ ADL_ONE ∧ StepOKB s s' 8 := by
  have ⟨_, hrLe, _⟩ := deriveAdlU64_spec hSp h
  refine ⟨UInt64.le_iff_toNat_le.mpr (by rwa [c_adl_one]), ?_⟩
  svm_symexec +split h using [deriveAdlU64]
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
private theorem postAdlRawAddU64_stepB {qty oiSide rawSide r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    StepOKB s s' 8 := by
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
private theorem sideCapAndRedU64_stepB {oiSide rMktSide rLeg qty r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : sideCapAndRedU64 oiSide rMktSide rLeg qty s = .ok r s') :
    StepOKB s s' 16 := by
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
private theorem legCloseCapU64_stepB {mData pflData mid : Ptr} {targetSide : UInt8} {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : legCloseCapU64 mData pflData mid targetSide s = .ok r s') :
    StepOKB s s' 8 := by
  unfold legCloseCapU64 at h
  obtain ⟨_, _, hFind, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, -⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_symexec +split hRest
  all_goals first | exact .of_frame (.of_eq hpost _ _) | exact .of_frame (by svm_step_compose)
theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  unfold findMktInArrLoop
  split
  · exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.pubkeyEq _ _) fun _ =>
      PureM.ite _ (fun _ => PureM.pure _) fun _ => findMktInArrLoop_pure mktArr lpKey (i + 1) count
  · exact PureM.pure _
termination_by (count.toNat - i.toNat)
decreasing_by
  have := UInt64.lt_iff_toNat_lt.mp ‹i < count›
  have := count.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one]
  omega
private theorem findMktInArrLoop_rule {arr key i n r : UInt64} {s s' : SvmState}
    (h : findMktInArrLoop arr key i n s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 :=
  rule_of (.of_pureM (findMktInArrLoop_pure _ _ _ _) h _ _)
private theorem findMktInTrailLoop_rule {cur key rem r : UInt64} {s s' : SvmState}
    (h : findMktInTrailLoop cur key rem s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 :=
  rule_of (.of_eq (TypedTradeAndLiqSpecs.findMktInTrailLoop_readback h).1 _ _)
private theorem verifyLegFresh_rule {pflData lp mkt progId curSlot : UInt64} {rl : Bool} {s s' : SvmState}
    (h : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot rl s = .ok () s')
    (hSp : StackRoom s (if rl then 40 else 24)) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' (if rl then 40 else 24) := by
  unfold verifyLegFreshAgainstMkt at h
  cases rl
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true] at hSp h ⊢
    svm_symexec +split h using [effQtyCeil, cmaf_rule, mulDiv64CeilSat_rule]
    all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem verifyLegMktFresh_rule {pflData lp freshCtx curSlot : UInt64} {rl : Bool} {s s' : SvmState}
    (h : verifyLegMktFresh pflData lp freshCtx curSlot rl s = .ok () s')
    (hSp : StackRoom s (if rl then 40 else 24)) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' (if rl then 40 else 24) := by
  svm_symexec +split h using [verifyLegMktFresh, findMktInArrLoop_rule, findMktInTrailLoop_rule, verifyLegFresh_rule]
  all_goals exact ⟨hframe, hstack⟩
/-- Freshness of leg `j` of `p` at `s`, as enforced by one `checkAllLegsFreshLoop` iteration. -/
private def LegFreshAt (s : SvmState) (p cur j : UInt64) (rl : Bool) : Prop :=
  let L := Leg.read s (legPtrAt p j)
  L.active ≠ 0 → L.side ≠ SIDE_FLAT →
    L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm)
theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    StepOKB s s' ((8 - idx.toNat) * if rl then 40 else 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) := by
  induction idx using checkAllLegsFreshLoop.induct p generalizing s with
  | case1 idx hge =>
    rw [checkAllLegsFreshLoop, dite_eq_left hge] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StepOKB.refl _ _, fun j hj hj8 => absurd (ge8_of_ge hge) (by omega)⟩
  | case2 idx hlt ih =>
    have h8 := lt8_of_not_ge hlt
    have hs := succ_toNat h8
    have room : StackRoom s (if rl then 40 else 24) := hSp.mono (by split <;> omega)
    have hfin : ∀ sMid, StepOKB s sMid (if rl then 40 else 24) →
        checkAllLegsFreshLoop p fc cur (idx + 1) rl sMid = .ok () s' → LegFreshAt s p cur idx rl →
        StepOKB s s' ((8 - idx.toNat) * if rl then 40 else 24) ∧
        ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → LegFreshAt s' p cur j rl := by
      intro sMid hMid hNext hIdx
      obtain ⟨hRest, hAll⟩ := ih (hMid.1.room_after (hSp.mono (by split <;> omega))) hNext
      have hTot := (hMid.trans hRest).mono (k2 := (8 - idx.toNat) * if rl then 40 else 24) (by split <;> omega)
      refine ⟨hTot, fun j hj hj8 => ?_⟩
      by_cases hje : j.toNat = idx.toNat
      · obtain rfl : j = idx := UInt64.toNat_inj.mp hje
        have := legPtrAt_toNat pf hj8
        have := pf.vp.1
        unfold LegFreshAt
        rw [Leg.read_eq_of_mem_agree (pf.leg hj8).vl
          (hTot.2.1.read_eq_of_disj (pf.leg hj8).vl (by omega) hSp.2 (fun _ _ hF => hF))]
        exact hIdx
      · exact hAll j (by omega) hj8
    rw [checkAllLegsFreshLoop, dite_eq_right hlt] at h
    svm_symexec +split h using [verifyLegMktFresh_rule]
    all_goals
      refine hfin _ (.of_frame (by svm_step_compose)) h ?_
      first
        | exact fun hA => absurd hA ‹_›
        | exact fun _ hS => absurd hS ‹_›
        | exact fun _ _ => ⟨‹_›, fun _ => ‹_›⟩
        | exact fun _ _ => ⟨‹_›, fun hrl => absurd hrl ‹_›⟩
private theorem requirePortfolioIm_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur : UInt64) {s s' : SvmState} (hSp : StackRoom s 320)
    (h : requirePortfolioIm p fc cur s = .ok () s') :
    StepOKB s s' 320 ∧ PortImOk s' p cur := by
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨hStep, hAll⟩ := checkAllLegsFreshLoop_stepB pf fc cur 0 true (by simpa using hSp) hFresh
  exact ⟨hStep, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩
/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/
/-- A write step confined to `W` (or below the entry stack pointer) keeping `stackSp` and `slot`;
the `*_belowSp` store lemmas produce exactly this shape. -/
private abbrev FlatStep (W : Ptr → Prop) (s s' : SvmState) : Prop :=
  MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot
/-- A flat write step confined to `V ⊆ W` is a stack-free `StepFrame W`. -/
private theorem FlatStep.frame {V W : Ptr → Prop} {s s' : SvmState} (hw : ∀ x, V x → W x)
    (h : FlatStep V s s') : AccountFrameAuto.StepFrame W 0 s s' := by
  refine ⟨h.1.weaken (Nat.le_refl _) hw, ?_, h.2.2⟩
  unfold StackStep
  rw [h.2.1]
  omega
/-- A stack-free `StepFrame` is a flat write step. -/
private theorem FlatStep.of_frame {W : Ptr → Prop} {s s' : SvmState} (f : AccountFrameAuto.StepFrame W 0 s s') :
    FlatStep W s s' :=
  ⟨f.mem, UInt64.toNat_inj.mp (Nat.le_antisymm f.stack.2 (by simpa only [Nat.sub_zero] using f.stack.1)), f.slotEq⟩
/-- The portfolio header span lies inside the portfolio account span. -/
private theorem inSpan_hdr_pfl {p x : Ptr} (hx : inSpan p PortfolioHeader.size x) : inSpan p PflOff.size x := by
  unfold inSpan at hx ⊢
  consts
  omega
/-- A capital-only header update with all legs fixed preserves `PflPres`. -/
private theorem PflPres.of_capital {p : Ptr} {s s' : SvmState} {c : UInt64}
    (hH : PortfolioHeader.read s' p = { PortfolioHeader.read s p with capital := c })
    (hL : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨by rw [hH], by rw [hH], fun hex => by
    unfold PflExact at hex ⊢
    rw [hH, activeLockedSum_eq_of_unchanged hL]
    exact hex⟩
/-- Bundled single-portfolio kernel frame around leg slot `i`: record preservation, slot-`i` activity,
other legs fixed, and a `StepFrame` (writes confined to `W`, at most `k` stack bytes spent). -/
private structure LegStep (d m p : Ptr) (i : UInt64) (W : Ptr → Prop) (k : Nat) (s s' : SvmState) : Prop where
  dx : DexPres (Dex.read s d) (Dex.read s' d)
  mt : MktPres (Market.read s m) (Market.read s' m)
  pp : PflPres s s' p
  act : (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active
  oth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)
  fr : AccountFrameAuto.StepFrame W k s s'
section
variable {d m p : Ptr}
private theorem LegStep.refl (d m p : Ptr) (i : UInt64) (W : Ptr → Prop) (k : Nat) (s : SvmState) :
    LegStep d m p i W k s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, rfl, fun _ _ _ => rfl, .refl _ _ _⟩
private theorem LegStep.trans {i : UInt64} {W : Ptr → Prop} {k1 k2 : Nat} {s1 s2 s3 : SvmState}
    (h1 : LegStep d m p i W k1 s1 s2) (h2 : LegStep d m p i W k2 s2 s3) : LegStep d m p i W (k1 + k2) s1 s3 :=
  ⟨h1.dx.trans h2.dx, h1.mt.trans h2.mt, h1.pp.trans h2.pp, h2.act.trans h1.act,
    fun j hj hne => (h2.oth j hj hne).trans (h1.oth j hj hne), h1.fr.trans_same h2.fr⟩
private theorem LegStep.mono {i : UInt64} {W V : Ptr → Prop} {k1 k2 : Nat} {s s' : SvmState}
    (h : LegStep d m p i W k1 s s') (hk : k1 ≤ k2) (hw : ∀ x, W x → V x) : LegStep d m p i V k2 s s' :=
  { h with fr := h.fr.mono hw hk }
/-- A `Ctx` step on leg `i` keeping the header's `magic`/`dex`/`totalLockedMm` and the leg's
`active`/`lockedMm` is a `LegStep`. -/
private theorem LegStep.of_ctx (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {W : Ptr → Prop} {k : Nat} {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L)
    (hD : DexPres (Dex.read s d) D) (hM : MktPres (Market.read s m) M)
    (hH : H.magic = (PortfolioHeader.read s p).magic ∧ H.dex = (PortfolioHeader.read s p).dex ∧
      H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hA : L.active = (Leg.read s (legPtrAt p i)).active)
    (hL : L.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) (fr : AccountFrameAuto.StepFrame W k s s') :
    LegStep d m p i W k s s' := by
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hUpd := activeLockedSum_upd hi hOth
  rw [c.rl, hA, hL] at hUpd
  refine ⟨c.rd ▸ hD, c.rm ▸ hM, ⟨by rw [c.rh, hH.1], by rw [c.rh, hH.2.1], fun hex => ?_⟩, by rw [c.rl, hA],
    hOth, fr⟩
  unfold PflExact at hex ⊢
  rw [c.rh, hH.2.2]
  omega
/-- A stack-only step is a `LegStep` around any slot. -/
private theorem LegStep.of_stepB (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {W : Ptr → Prop} {k : Nat} {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' k) : LegStep d m p i W k s s' := by
  have hM : MemBelowSpOr s s' (fun _ => False) := h.1.mem
  have hP := pfl_reads_of_unchanged pf.vp (hM.read_eq_of_disj pf.vp pf.vp.1 hHi (fun _ _ hF => hF))
  have hD := Dex.read_eq_of_mem_agree pf.vd (hM.read_eq_of_disj pf.vd pf.vd.1 hHi (fun _ _ hF => hF))
  have hMk := Market.read_eq_of_mem_agree pf.vm (hM.read_eq_of_disj pf.vm pf.vm.1 hHi (fun _ _ hF => hF))
  exact ⟨hD ▸ DexPres.refl _, hMk ▸ MktPres.refl _, PflPres.of_reads hP.1 hP.2, by rw [hP.2 i hi],
    fun j hj _ => hP.2 j hj, (AccountFrameAuto.StepFrame.of_symexec h.1 h.2).weaken fun _ hF => hF.elim⟩
end
private theorem rwp_rule {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (vp : SpanValid p PflOff.size) {posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s s' ∧
      StackStep s s' 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem slm_rule {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} (h : syncLegMargins m p slotIdx curSlot s = .ok () s') (hSp : StackRoom s 40) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(p, PflOff.size), (legPtrAt p slotIdx, Leg.size)]) s s' ∧
      StackStep s s' 40 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  svm_symexec +split h using [syncLegMargins, activeEffQty_rule, cmaf_rule]
  all_goals exact rule_of (by svm_step_compose)
/-- `syncLegMargins` on an active leg is a `LegStep` confined to the portfolio. -/
private theorem syncLegMargins_legStep {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hSp : StackRoom s 40) (h : syncLegMargins m p i curSlot s = .ok () s') :
    LegStep d m p i (inSpan p PflOff.size) 40 s s' := by
  have ⟨fM, fS⟩ := slm_rule pf hi h hSp
  obtain ⟨_, _, _, _, c, hLF, _, _, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hUpd := activeLockedSum_upd hi hOth
  rw [c.rl] at hUpd
  dsimp only at hUpd
  simp only [hAct, ↓reduceIte] at hUpd
  refine ⟨c.rd ▸ DexPres.refl _, c.rm ▸ MktPres.refl _, ⟨by rw [c.rh], by rw [c.rh], fun hex => ?_⟩,
    by rw [c.rl], hOth, (AccountFrameAuto.StepFrame.of_symexec fM fS).weaken fun _ hx =>
      Or.elim hx id fun h => legPtrAt_inSpan_pfl pf hi (Or.elim h id False.elim)⟩
  unfold PflExact at hex ⊢
  rw [c.rh]
  dsimp only
  have := hLF.2
  omega
private theorem findLeg_active {p mid r : UInt64} {s : SvmState} (hRes : FirstRes (LegMatch s p mid) 0 r)
    (hLt : r < MAX_LEGS) : (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hRes with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
  · exact hM.1
  · exact absurd (hMax ▸ hLt) (by decide)
theorem findOrAllocLegSlot_pres {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) {slotIdx : UInt64} {s s' : SvmState}
    (h : findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ (Leg.read s' (legPtrAt p slotIdx)).active ≠ 0 ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  unfold findOrAllocLegSlot at h
  pbind' h existing s1 hFind
  obtain ⟨hs1, hResE⟩ := findLegLoop_spec p mid 0 existing s s1 hFind
  subst s1
  by_cases he : existing < MAX_LEGS
  · simp only [he, ↓reduceIte] at h
    pbind' h _ s2 hReq
    obtain ⟨_, hs2⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hReq
    subst s2
    obtain ⟨hRet, hs'⟩ := (pure_ok_iff _ _ _ _).mp h
    rw [hs', hRet]
    have hlt : existing.toNat < 8 := UInt64.lt_iff_toNat_lt.mp he
    exact ⟨hlt, findLeg_active hResE he, rfl, fun _ _ _ => rfl, PflPres.refl _ _,
      MemBelowBoundOr.refl _ _ _, rfl, rfl⟩
  · simp only [he, ↓reduceIte] at h
    pbind' h empty s2 hEmpty
    obtain ⟨hs2, hResEmp⟩ := findEmptySlotLoop_spec p 0 empty s s2 hEmpty
    subst s2
    pbind' h _ s3 hReq
    obtain ⟨hEmpLt, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hReq
    subst s3
    have hlt : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpLt)
    have hWasZero : (Leg.read s (legPtrAt p empty)).active = 0 := by
      rcases hResEmp with ⟨_, _, hZ, _⟩ | ⟨hMax, _⟩
      · exact hZ
      · rw [hMax] at hEmpLt
        exact absurd (of_decide_eq_true hEmpLt) (by decide)
    have fl := (pf.leg hlt).vl
    have noWrap : (legPtrAt p empty + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 :=
      (fl.field_noWrap (by decide)).2.1
    svm_symexec h
    subst slotIdx
    have m : memEqOutside s'.mem s.mem (inSpan (legPtrAt p empty) Leg.size) := by svm_frame_close
    have hWAll : StructMemWrites (legPtrAt p empty) [⟨0, Leg.size⟩] s s' :=
      StructMemWrites.of_memStackOr_subset (fun x hx => m x (fun hw => hx (Or.inr hw)))
        (fun x hx => ⟨⟨0, Leg.size⟩, List.mem_singleton.mpr rfl, by simpa [inFieldSpan, u64_add_0] using hx⟩)
    obtain ⟨hOth, hHdr, _, _⟩ := legSlotFrame pf hlt hWAll
    have ⟨hActEnd, hLkEnd⟩ : (Leg.read s' (legPtrAt p empty)).active = 1 ∧
        (Leg.read s' (legPtrAt p empty)).lockedMm = 0 := by svm_pres_close
    have vp := pf.vp
    have := legPtrAt_toNat pf hlt
    have hUpd := activeLockedSum_upd hlt hOth
    rw [hWasZero, hActEnd, hLkEnd] at hUpd
    simp only [↓reduceIte, Nat.add_zero, show (1 : UInt8) ≠ 0 by decide, UInt64.toNat_zero] at hUpd
    refine ⟨hlt, hActEnd ▸ (by decide : (1 : UInt8) ≠ 0), hHdr, hOth, ?_, FlatStep.of_frame (by svm_step_compose)⟩
    exact ⟨by rw [hHdr], by rw [hHdr], fun hex => by simpa only [PflExact, hHdr, hUpd] using hex⟩
theorem freeLegIfEmpty_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {s s' : SvmState}
    (h : freeLegIfEmpty p slotIdx s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have ⟨_, hZero, hNo, hOth, hHdr, hD, hM⟩ := freeLegIfEmpty_spec pf slotIdx hi s s' h
  have hSum : activeLockedSum s' p = activeLockedSum s p := by
    by_cases hc : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p slotIdx)).rawBasis = 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p slotIdx)).lockedMm = 0
    · have hz := hZero hc
      have hUpd := activeLockedSum_upd hi hOth
      rw [hz] at hUpd
      simp only [hc.1, ↓reduceIte, hc.2.2.2.2, zeroLeg, UInt64.toNat_zero] at hUpd
      omega
    · rw [hNo hc]
  have hFr : AccountFrameAuto.StepFrame (inSpan p PflOff.size) 0 s s' := by
    have vp := pf.vp
    have vl := (pf.leg hi).vl
    have := legPtrAt_toNat pf hi
    unfold freeLegIfEmpty at h
    simp only [zeroWordsLoop_eq _ _ _ _ rfl] at h
    svm_symexec +split h
    all_goals first | exact .of_eq hpost _ _ | svm_step_compose
  exact ⟨hD, hM, hHdr, hOth, ⟨by rw [hHdr], by rw [hHdr], fun hex => by simpa only [PflExact, hHdr, hSum] using hex⟩,
    FlatStep.of_frame hFr⟩
private theorem wos_rule {d m sf r : UInt64} {s s' : SvmState} (h : writeOffShortfall d m sf false s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 := by
  unfold writeOffShortfall at h
  split at h
  · exact rule_of (.of_eq ((pure_ok_iff ..).mp h).2 _ _)
  · exact nomatch h
private theorem burn_rule {m pb : Ptr} (vm : SpanValid m Market.size) {s s' : SvmState}
    (h : burnStep m pb s = .ok () s') : SymExec.SymFrame (inSpan m Market.size) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [burnStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem free_rule {p fc fd : Ptr} (vp : SpanValid p PflOff.size) {s s' : SvmState}
    (h : freeStep p fc fd s = .ok () s') : SymExec.SymFrame (inSpan p PflOff.size) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [freeStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem lock_rule {d m p : Ptr} (pf : PFrame d m p) {i ll ld : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (h : lockStep p (legPtrAt p i) ll ld s = .ok () s') :
    SymExec.SymFrame (inSpan p PflOff.size) s s' ∧ StackStep s s' 0 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  svm_symexec +split h using [lockStep]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem cap_rule {d m capDeb : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    {s s' : SvmState} (h : capStep d m capDeb s = .ok () s') :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [capStep, creditMarketFromLoser]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem settleFirewallLoss_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (posPnl loss : UInt64)
    {s s' : SvmState} {ret : UInt64 × UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0)
    (h : settleFirewallLoss d m p (legPtrAt p slotIdx) posPnl loss false s = .ok ret s') :
    ret.2 = 0 ∧
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    AccountFrameAuto.StepFrame (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x)
      0 s s' := by
  have f := pf.leg hi
  obtain ⟨-, -, hab, -, D', M', H', L', c, hH', hL', -, hVB, -, -, -, hCons, -, -⟩ :=
    settleFirewallLoss_spec f posPnl loss false s s' ret rfl rfl rfl rfl h
  have hRel := settleFirewallLoss_mktRel f posPnl loss false s s' ret rfl rfl rfl rfl h
  have hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
    fun j hj hne => Ctx.other_leg pf hi hj (Ne.symm hne) c
  have hPfl : PflPres s s' p := by
    refine ⟨by rw [c.rh, hH'], by rw [c.rh, hH'], fun hex => ?_⟩
    unfold PflExact at hex ⊢
    have hUpd := activeLockedSum_upd hi hOth
    rw [c.rl, hL'] at hUpd
    simp only [hAct, ↓reduceIte] at hUpd
    rw [c.rh, hH']
    dsimp only at hUpd ⊢
    have hLd := minU_toNat
      ((loss - minU loss posPnl) - minU (loss - minU loss posPnl) (PortfolioHeader.read s p).capital)
      (Leg.read s (legPtrAt p slotIdx)).lockedMm
    have := lockRel_loss _ _ _ (Nat.le_trans (Nat.le_of_eq hLd) (Nat.min_le_right _ _))
      (hex ▸ activeLockedSum_ge s p hi hAct)
    omega
  have vd := pf.vd
  have vm := pf.vm
  have vp := pf.vp
  rw [sfl_eq_model] at h
  svm_symexec h using [sflModel, burn_rule, free_rule, lock_rule, wos_rule, cap_rule]
  obtain ⟨M1, c1, hM1, _⟩ := burnStep_spec f _ Ctx.init hburnStep
  obtain ⟨_, c2, -⟩ := freeStep_spec f _ _ c1 (congrArg PortfolioHeader.capital c1.rh) hfreeStep
  obtain ⟨_, _, c3, -⟩ := lockStep_spec f _ _ c2 (congrArg Leg.lockedMm c2.rl) hlockStep
  obtain ⟨-, -, D2, M2, c4, hD2, hM2, -⟩ := writeOff_unified f _ _ false c3 hwriteOffShortfall
  obtain ⟨D3, M3, c5, -, hD3, hM3, -⟩ := capStep_spec f _ c4 hcapStep
  subst hD3 hM3 hD2 hM2 hM1
  refine ⟨Classical.byContradiction fun hne => Bool.false_ne_true (hab hne),
    ⟨by rw [c5.rd], hRel.2.2.1, hRel.2.2.2, c.rd ▸ hVB, fun h => c.rd ▸ hCons h⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, hRel.2.1, hRel.1⟩, hPfl, by rw [c.rl, hL'], hOth, by svm_step_compose⟩ <;>
    rw [c5.rm]
theorem settleAndRefreshLeg_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) {s s' : SvmState} {rr : UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 56 ∧ s'.slot = s.slot := by
  suffices H : LegStep d m p slotIdx (TriWall d m p) 56 s s' from
    ⟨H.dx, H.mt, H.pp, H.act, H.oth, H.fr.mem, H.fr.stack, H.fr.slotEq⟩
  have f := pf.leg hi
  have hWP : ∀ x, inSpan p PflOff.size x → TriWall d m p x := fun _ h => Or.inr (Or.inr h)
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → TriWall d m p x :=
    fun _ hx => Or.inr (Or.inr (legPtrAt_inSpan_pfl pf hi hx))
  have hTail : ∀ {s1 : SvmState} {pp : UInt64},
      (Leg.read s1 (legPtrAt p slotIdx)).active ≠ 0 → StackRoom s1 48 →
      (do
          let x ← realizeWinnerPnl d m p pp
          Leg.set_posPnl (legPtrAt p slotIdx) x
          syncLegMargins m p slotIdx curSlot
          pure (0 : UInt64)) s1 = .ok rr s' →
      LegStep d m p slotIdx (TriWall d m p) 48 s1 s' := by
    intro s1 pp hAct1 hSp1 ht
    ov ht x s2 hRW ⟨fM, fS⟩ (rwp_rule pf.vd pf.vm pf.vp · (hSp1.mono (by omega)))
    have fr : AccountFrameAuto.StepFrame (TriWall d m p) 8 s1 s2 := (AccountFrameAuto.StepFrame.of_symexec fM fS).weaken
      fun _ => Or.imp id (Or.imp id fun h => Or.elim h id False.elim)
    have h12 : LegStep d m p slotIdx (TriWall d m p) 8 s1 s2 := by
      have hwo := realizeWinnerPnl_spec f pp x s1 s2 rfl rfl rfl rfl (hSp1.mono (by omega)) hRW
      obtain ⟨_, _, _, c', -, -, -, -, hRel⟩ := winner_norm_rel hwo fun hr => realizeWinnerPnl_mf0 hRW hr
      rcases hwo with ⟨_, c⟩ | ⟨_, _, D2, M2, H2, c, _, hSum, hV, _, hBr⟩
      · exact LegStep.of_ctx pf hi c (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl fr
      · have hH : H2.magic = (PortfolioHeader.read s1 p).magic ∧ H2.dex = (PortfolioHeader.read s1 p).dex ∧
            H2.totalLockedMm = (PortfolioHeader.read s1 p).totalLockedMm := by
          rcases hBr with ⟨_, _, _, hHe⟩ | ⟨_, _, hHe⟩ <;> rw [hHe] <;> exact ⟨rfl, rfl, rfl⟩
        have hB : DexBucketsConserved (Dex.read s1 d) → DexBucketsConserved D2 := by
          intro hc
          unfold DexBucketsConserved at hc ⊢
          rw [hV]
          exact hSum.trans hc
        have hDP : DexPres (Dex.read s1 d) D2 := by
          refine ⟨?_, ?_, ?_, hV, hB⟩ <;>
            rcases hBr with ⟨_, hDe, _, _⟩ | ⟨hDe, _, _⟩ <;> rw [hDe]
        rw [c'.rm.symm.trans c.rm] at hRel
        have hMP : MktPres (Market.read s1 m) M2 := by
          rcases hBr with ⟨_, _, hMe, _⟩ | ⟨_, hMe, _⟩ <;> rw [hMe] at hRel ⊢ <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRel.1⟩
        exact LegStep.of_ctx pf hi c hDP hMP hH rfl rfl fr
    os ht s3 hSetP ⟨rPnl, wPnl⟩ (Leg.read_after_set_posPnl _ _ _ _ f.vl)
    have h13 := h12.trans (LegStep.of_ctx pf hi (Ctx.init.wL f (by decide) (by decide) rPnl wPnl)
      (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl
      (FlatStep.frame hWL (storeU64_belowSp f.vl (by decide) hSetP)))
    pbind' ht _ s4 hSync
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp ht
    have h34 := syncLegMargins_legStep pf hi curSlot (h13.act ▸ hAct1) (h13.fr.room_after (need := 40) hSp1) hSync
    exact h13.trans (h34.mono (Nat.le_refl _) hWP)
  unfold settleAndRefreshLeg at h
  pgets h
  by_cases hc : ((Leg.read s (legPtrAt p slotIdx)).side != SIDE_FLAT &&
      decide ((Leg.read s (legPtrAt p slotIdx)).rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    pbind' h kS s04 hkK
    obtain ⟨_, hs04⟩ := (loadU64_ok_iff _ _ _ _ _).mp hkK
    subst s04
    pbind' h _ s05 h4
    obtain ⟨_, hs05⟩ := (Leg.get_entryK_ok_iff _ _ _ _).mp h4
    subst s05
    have hFinE : ∀ {sa : SvmState} {pp' : UInt64}, LegStep d m p slotIdx (TriWall d m p) 8 s sa →
        (do
            Leg.set_entryK (legPtrAt p slotIdx) kS
            let x ← realizeWinnerPnl d m p pp'
            Leg.set_posPnl (legPtrAt p slotIdx) x
            syncLegMargins m p slotIdx curSlot
            pure (0 : UInt64)) sa = .ok rr s' →
        LegStep d m p slotIdx (TriWall d m p) 56 s s' := by
      intro sa pp' h0 hk
      os hk sb hSetK ⟨rK, wK⟩ (Leg.read_after_set_entryK _ _ _ _ f.vl)
      have h0b := h0.trans (LegStep.of_ctx pf hi (Ctx.init.wL f (by decide) (by decide) rK wK)
        (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl
        (FlatStep.frame hWL (storeU64_belowSp f.vl (by decide) hSetK)))
      exact h0b.trans (hTail (h0b.act ▸ hAct) (h0b.fr.room_after (need := 48) hSp) hk)
    split at h
    · pbind' h rg s1 hSat
      have h01 := LegStep.of_stepB (W := TriWall d m p) pf hi hSp.2 (mulDiv64Sat_rule hSat (hSp.mono (by omega)))
      pbind' h pn s2 hCred
      have hC_spec := creditSatGain_spec f (Leg.read s (legPtrAt p slotIdx)).posPnl rg pn s1 s2 rfl rfl rfl rfl hCred
      have hc0 := hCred
      unfold creditSatGain at hc0
      pgets hc0
      pbind' hc0 _ sc hSetTP
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hc0
      have h12 := LegStep.of_ctx (W := TriWall d m p) pf hi hC_spec.2.2.2 (DexPres.refl _)
        (MktPres.setTotalPosPnl _ _) ⟨rfl, rfl, rfl⟩ rfl rfl
        (FlatStep.frame (fun _ h => Or.inr (Or.inl h)) (storeU64_belowSp pf.vm (by decide) hSetTP))
      exact hFinE (h01.trans h12) h
    · split at h
      · pbind' h loss s1 hCeil
        have h01 := LegStep.of_stepB (W := TriWall d m p) pf hi hSp.2 (mulDiv64CeilSat_rule hCeil (hSp.mono (by omega)))
        pbind' h x s2 hSfl
        have ⟨hx2, hDP2, hMP2, hPP2, hA2, hO2, fr2⟩ := settleFirewallLoss_pres pf hi _ loss (h01.act ▸ hAct) hSfl
        have hNoSf : (x.2 > 0) = false := by simp [hx2]
        simp only [hNoSf, Bool.false_eq_true, ↓reduceIte] at h
        rw [hx2] at h
        exact hFinE (h01.trans ⟨hDP2, hMP2, hPP2, hA2, hO2, fr2⟩) h
      · exact hFinE (LegStep.refl _ _ _ _ _ _ _) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact (hTail hAct (hSp.mono (by omega)) h).mono (by omega) (fun _ h => h)
/-- Writes confined to the market and portfolio leave the `Dex` record unchanged. -/
private theorem dex_eq_of_mktPfl {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : MemBelowSpOr s s' (MktPflWall m p)) :
    Dex.read s' d = Dex.read s d :=
  Dex.read_eq_of_mem_agree pf.vd (h.read_eq_of_disj pf.vd pf.vd.1 hHi (fun _ hx hw =>
    hw.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dm) hx)
      (not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx)))
theorem creditLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (targetSide : UInt8) (rawAdd curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot := by
  have f := pf.leg hi
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → MktPflWall m p x :=
    fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx)
  unfold creditLegRaw at h
  pgets h
  have hPre : ∃ s2, LegStep d m p slotIdx (MktPflWall m p) 0 s s2 ∧
      (do
        let _ ← Leg.add_rawBasis (legPtrAt p slotIdx) rawAdd
        syncLegMargins m p slotIdx curSlot) s2 = .ok () s' := by
    split at h
    · ov h _ sA ha ⟨rA, wA⟩ (Leg.read_after_set_side _ _ _ _ f.vl)
      pgets h
      os h sB hb ⟨rB, wB⟩ (Leg.read_after_set_entryK _ _ _ _ f.vl)
      os h sC hc ⟨rC, _, _, _, wC⟩ (Market.read_after_add_activeLegs _ _ _ _ _ f.vm)
      have cA := (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f
        (by decide) (by decide) rA wA
      rw [cA.rl] at rB
      have cB := cA.wL f (by decide) (by decide) rB wB
      rw [cB.rm] at rC
      refine ⟨sC, LegStep.of_ctx pf hi (cB.wM f (by decide) (by decide) rC wC) (DexPres.refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ ⟨rfl, rfl, rfl⟩ rfl rfl ?_, h⟩
      exact (FlatStep.frame hWL (storeU8_belowSp f.vl (by decide) ha)).trans_same
        ((FlatStep.frame hWL (storeU64_belowSp f.vl (by decide) hb)).trans_same
          (FlatStep.frame (fun _ => Or.inl) (addU64AtErr_belowSp pf.vm (by decide) hc)))
    · exact ⟨s, LegStep.refl _ _ _ _ _ _ _, h⟩
  obtain ⟨s2, h02, h⟩ := hPre
  os h s3 hAdd ⟨rAdd, _, _, _, wAdd⟩ (Leg.read_after_add_rawBasis _ _ _ _ _ f.vl)
  have h03 := h02.trans (LegStep.of_ctx pf hi (Ctx.init.wL f (by decide) (by decide) rAdd wAdd)
    (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl
    (FlatStep.frame hWL (addU64AtErr_belowSp f.vl (by decide) hAdd)))
  have hSync := syncLegMargins_legStep pf hi curSlot (h03.act ▸ hAct)
    (h03.fr.room_after (need := 40) hSp) h
  have H := h03.trans (hSync.mono (Nat.le_refl _) (fun _ => Or.inr))
  exact ⟨dex_eq_of_mktPfl pf hSp.2 H.fr.mem, H.mt, H.pp, H.act, H.oth, H.fr.mem, H.fr.stack, H.fr.slotEq⟩
theorem debitLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (rawSub curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slotIdx rawSub curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot := by
  have f := pf.leg hi
  have hWL : ∀ x, inSpan (legPtrAt p slotIdx) Leg.size x → MktPflWall m p x :=
    fun _ hx => Or.inr (legPtrAt_inSpan_pfl pf hi hx)
  unfold debitLegRaw at h
  pgets h
  os h s1 hSet ⟨r1, w1⟩ (Leg.read_after_set_rawBasis _ _ _ _ f.vl)
  have h01 := LegStep.of_ctx pf hi (Ctx.init.wL f (by decide) (by decide) r1 w1) (DexPres.refl _)
    (MktPres.refl _) ⟨rfl, rfl, rfl⟩ rfl rfl (FlatStep.frame hWL (storeU64_belowSp f.vl (by decide) hSet))
  have hFlat : ∃ s2, LegStep d m p slotIdx (MktPflWall m p) 0 s1 s2 ∧
      syncLegMargins m p slotIdx curSlot s2 = .ok () s' := by
    split at h
    · ov h _ sA ha ⟨rA, wA⟩ (Leg.read_after_set_side _ _ _ _ f.vl)
      os h sB hb ⟨rB, _, _, _, wB⟩ (Market.read_after_sub_activeLegs _ _ _ _ _ _ f.vm)
      have cA := (Ctx.init (s := s1) (d := d) (m := m) (p := p) (lp := legPtrAt p slotIdx)).wL f
        (by decide) (by decide) rA wA
      rw [cA.rm] at rB
      refine ⟨sB, LegStep.of_ctx pf hi (cA.wM f (by decide) (by decide) rB wB) (DexPres.refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩ ⟨rfl, rfl, rfl⟩ rfl rfl ?_, h⟩
      exact (FlatStep.frame hWL (storeU8_belowSp f.vl (by decide) ha)).trans_same
        (FlatStep.frame (fun _ => Or.inl) (subU64At_belowSp pf.vm (by decide) hb))
    · exact ⟨s1, LegStep.refl _ _ _ _ _ _ _, h⟩
  obtain ⟨s2, h12, hSync⟩ := hFlat
  have h02 := h01.trans h12
  have h2' := syncLegMargins_legStep pf hi curSlot (h02.act ▸ hAct)
    (h02.fr.room_after (need := 40) hSp) hSync
  have H := h02.trans (h2'.mono (Nat.le_refl _) (fun _ => Or.inr))
  exact ⟨dex_eq_of_mktPfl pf hSp.2 H.fr.mem, H.mt, H.pp, H.act, H.oth, H.fr.mem, H.fr.stack, H.fr.slotEq⟩
/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/
private theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {bound : Nat} {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (h : MemBelowBoundOr bound s s' (fun _ => False)) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hm := MemBelowBoundOr.to_memStackOr hHi h
  have clean {base width : Ptr} (hv : SpanValid base width) : AccMemUnchanged s s' base width :=
    hm.accMemUnchanged hv (fun _ _ => id)
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (clean qf.pfL.vd)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (clean qf.pfL.vm)
  obtain ⟨hHL, hLL⟩ := pfl_reads_of_unchanged qf.pfL.vp (clean qf.pfL.vp)
  obtain ⟨hHS, hLS⟩ := pfl_reads_of_unchanged qf.pfS.vp (clean qf.pfS.vp)
  exact ⟨hD, hM, hHL, hHS, hLL, hLS, PflPres.of_reads hHL hLL, PflPres.of_reads hHS hLS⟩
/-! #### Quad-step frames for `tradeCore` / `tradeNettedCore` -/
private structure TQ (d m pL pS : Ptr) (b : Nat) (s s' : SvmState) (k : Nat) : Prop where
  dex : DexPres (Dex.read s d) (Dex.read s' d)
  mkt : MktPres (Market.read s m) (Market.read s' m)
  pl : PflPres s s' pL
  ps : PflPres s s' pS
  mem : MemBelowBoundOr b s s' (QuadWall d m pL pS)
  st : StackStep s s' k
  slot : s'.slot = s.slot
section TQLemmas
variable {d m pL pS : Ptr} {b : Nat} {s s' s1 s2 s3 : SvmState} {k k1 k2 : Nat}
private theorem TQ.trans (q1 : TQ d m pL pS b s1 s2 k1)
    (q2 : TQ d m pL pS b s2 s3 k2) : TQ d m pL pS b s1 s3 (k1 + k2) :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps,
    q1.mem.trans_same q2.mem, q1.st.trans q2.st, q2.slot.trans q1.slot⟩
private theorem TQ.mono {b' k' : Nat} (q : TQ d m pL pS b s s' k) (hb : b ≤ b')
    (hk : k ≤ k') : TQ d m pL pS b' s s' k' :=
  { q with mem := q.mem.mono_bound hb, st := KernelSpecs.stackStep_mono q.st hk }
private theorem TQ.swap (q : TQ d m pL pS b s s' k) : TQ d m pS pL b s s' k :=
  { q with pl := q.ps, ps := q.pl, mem := q.mem.weaken (Nat.le_refl _) fun _ => QuadWall_symm }
/-- Chain a run framed below its own entry stack pointer onto a run framed below `s1.stackSp`. -/
private theorem TQ.cat (q1 : TQ d m pL pS s1.stackSp.toNat s1 s2 k1)
    (q2 : TQ d m pL pS s2.stackSp.toNat s2 s3 k2) : TQ d m pL pS s1.stackSp.toNat s1 s3 (k1 + k2) :=
  q1.trans (q2.mono q1.st.2 (Nat.le_refl _))
private theorem TQ.room {n need : Nat} (q : TQ d m pL pS b s s' k) (hSp : StackRoom s n)
    (hn : need + k ≤ n) : StackRoom s' need :=
  q.st.room_after (hSp.mono hn)
/-- A stack-only sub-run (writes below `b ≤ STACK_MEM_HI`) leaves the whole quad unchanged. -/
private theorem TQ.ofStack (qf : QuadFrame d m pL pS) (hB : b ≤ STACK_MEM_HI.toNat)
    (hM : MemBelowBoundOr b s s' (fun _ => False)) (hSt : StackStep s s' k)
    (hSl : s'.slot = s.slot) : TQ d m pL pS b s s' k :=
  have ⟨hD, hMk, _, _, _, _, hPL, hPS⟩ := MemBelowBoundOr.quad_unchanged qf hB hM
  ⟨hD ▸ DexPres.refl _, hMk ▸ MktPres.refl _, hPL, hPS, hM.weaken (Nat.le_refl _) fun _ h => h.elim,
    hSt, hSl⟩
end TQLemmas
/-- Every active leg of `p` stays active from `s` to `s'`. -/
private def LegsActKeep (p : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s' (legPtrAt p j)).active ≠ 0
private theorem LegsActKeep.of_eq {p : Ptr} {s s' : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hA => by rwa [h j hj]
private theorem LegsActKeep.of_slot {p : Ptr} {s s' : SvmState} {i : UInt64}
    (hA : (Leg.read s' (legPtrAt p i)).active ≠ 0 ∨
      (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hO : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hAct => by
  by_cases hji : j = i
  · subst hji
    exact hA.elim id fun hEq => hEq ▸ hAct
  · rwa [hO j hj hji]
/-- The accounts of a trade core run; the portfolios are indexed by `Bool` so that step rules can
name the portfolio they leave untouched. -/
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
/-- The four accounts of `Q` are pairwise disjoint. -/
private abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
/-- The memory footprint of `Q`. -/
private abbrev Quad.W (Q : Quad) : Ptr → Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false)
/-- Account-level effect of a run on a `Quad`, with a descending stack pointer. -/
private structure QR (Q : Quad) (s s' : SvmState) : Prop where
  dex : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)
  mkt : MktPres (Market.read s Q.m) (Market.read s' Q.m)
  pl : PflPres s s' (Q.p true)
  ps : PflPres s s' (Q.p false)
  sp : s'.stackSp.toNat ≤ s.stackSp.toNat
/-- Every active leg of both portfolios stays active. -/
private def AK (Q : Quad) (s s' : SvmState) : Prop := ∀ b, LegsActKeep (Q.p b) s s'
section QuadRel
variable {Q : Quad} {s s' t : SvmState} {k : Nat} {b : Bool} {i cur : UInt64}
private theorem QuadFrame.pfb (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
private theorem QR.refl (Q : Quad) (s : SvmState) : QR Q s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _, Nat.le_refl _⟩
private theorem QR.trans (q1 : QR Q s t) (q2 : QR Q t s') : QR Q s s' :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps, Nat.le_trans q2.sp q1.sp⟩
private theorem AK.refl (Q : Quad) (s : SvmState) : AK Q s s := fun _ _ _ h => h
private theorem AK.trans (q1 : AK Q s t) (q2 : AK Q t s') : AK Q s s' :=
  fun b j hj h => q2 b j hj (q1 b j hj h)
/-- A stack-only step after a run from `s0` (itself reached from `e`) leaves the run's effect unchanged. -/
private theorem QR.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : QR Q s0 s' :=
  have ⟨hD, hM, _, _, _, _, hPL, hPS⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.sp (Nat.le_trans qe.sp hHi)) hF.mem
  q.trans ⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, hF.spLe⟩
private theorem AK.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (a : AK Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : AK Q s0 s' := by
  have ⟨_, _, _, _, hLL, hLS, _, _⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.sp (Nat.le_trans qe.sp hHi)) hF.mem
  refine a.trans fun b j hj h => ?_
  cases b
  · rwa [hLS j hj]
  · rwa [hLL j hj]
private theorem AK.act {b : Bool} {i : UInt64} (h : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hi : i.toNat < 8)
    (a : AK Q s s') : (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  a b i hi h
/-- Lift a step confined to `d`, `m` and portfolio `b` to the quad; the other portfolio is untouched. -/
private theorem QR.lift (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d))
    (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m)) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b))) (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot := by
  cases b
  · have ⟨_, hL, hPL, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ h => QuadWall_symm (QuadWall.inSpan_to_quadL h), hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hPL, hP, hSt.2⟩, fun hA c => c.casesOn hA (.of_eq hL), hIm⟩
  · have ⟨_, hS, hPS, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ => QuadWall.inSpan_to_quadL, hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hP, hPS, hSt.2⟩, fun hA c => c.casesOn (.of_eq hS) hA, hIm⟩
/-- Lift a step writing only portfolio `b`'s account. -/
private theorem QR.liftP (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) (hSp : s'.stackSp = s.stackSp)
    (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have pf := qf.pfb b
  have hD := Dex.read_eq_of_mem_agree pf.vd (hMem.read_eq_of_disj pf.vd pf.vd.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have hM := Market.read_eq_of_mem_agree pf.vm (hMem.read_eq_of_disj pf.vm pf.vm.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm)
  QR.lift qf b hHi (hD ▸ DexPres.refl _) (hM ▸ MktPres.refl _) hP
    (hMem.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)) (PeelFrameAuto.StackStep.of_sp_eq _ hSp) hSl
/-! #### `svm_symexec` rules for the kernels called by `tradeCore` -/
private theorem StepOKB.qsym {k : Nat}
    (h : StepOKB s s' k) : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' k :=
  ⟨⟨h.2.1, h.1.2, h.2.2⟩, h.1⟩
private theorem deriveAdl_qrule {oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : deriveAdlU64 oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 ∧ r ≤ ADL_ONE :=
  have ⟨hr, st⟩ := deriveAdlU64_stepB ⟨hlo, hHi⟩ h
  ⟨st.qsym.1, st.qsym.2, hr⟩
private theorem postAdl_qrule {q oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 :=
  (postAdlRawAddU64_stepB ⟨hlo, hHi⟩ h).qsym
private theorem legCloseCap_qrule {rawB oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 :=
  (legCloseCap_stepB ⟨hlo, hHi⟩ h).qsym
private theorem marginReq_qrule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 :=
  (computeMarginReq_stepB ⟨hlo, hHi⟩ h).qsym
private theorem sideCap_qrule {oi rM rL q r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 :=
  (sideCapAndRedU64_stepB ⟨hlo, hHi⟩ h).qsym
private theorem requireIm_qrule {fc : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 ∧ PortImOk s' (Q.p b) cur :=
  have ⟨st, hIm⟩ := requirePortfolioIm_stepB (qf.pfb b) fc cur ⟨hlo, hHi⟩ h
  ⟨st.qsym.1, st.qsym.2, hIm⟩
private theorem findLeg_qrule {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩
private theorem oracle_qrule {β : Type} {mk : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
/-- The optional oracle check before a join point is pure: skip it. -/
private theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  · exact oracle_qrule h
  · exact h
private theorem settle_qrule {rr : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 56 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := settleAndRefreshLeg_pres (qf.pfb b) hi cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi hD hM hP hMem hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem credit_qrule {side : UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := creditLegRaw_pres (qf.pfb b) hi side raw cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi (hD ▸ DexPres.refl _) hM hP
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem debit_qrule {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hlo : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s' :=
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := debitLegRaw_pres (qf.pfb b) hi raw cur hAct ⟨hlo, hHi⟩ h
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b hHi (hD ▸ DexPres.refl _) hM hP
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩
private theorem alloc_qrule {key : Ptr} {mid : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      AK Q s s' ∧ i.toNat < 8 ∧ (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  have ⟨hi, hA, _, hO, hP, hMem, hSp, hSl⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi hP hMem hSp hSl
  ⟨f, st, q, ak (.of_slot (.inl hA) hO), hi, hA⟩
private theorem free_qrule (qf : Q.QF) (hi : i.toNat < 8)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have ⟨_, _, _, _, hP, hMem, hSp, hSl⟩ := freeLegIfEmpty_pres (qf.pfb b) hi h
  have ⟨f, st, q, _, hIm⟩ := QR.liftP qf b hHi hP hMem hSp hSl
  ⟨f, st, q, hIm⟩
end QuadRel
open Lean Elab Tactic in
/-- Close `QR Q s t` / `AK Q s t` by chaining the step facts and stack-only frames back from `t` to `s`. -/
local elab "quad_chain" : tactic => do
  for _ in [0:512] do
    if (← getUnsolvedGoals).isEmpty then return
    evalTactic (← `(tactic| first
      | exact QR.refl _ _
      | exact AK.refl _ _
      | refine QR.trans ?_ (by with_reducible assumption)
      | refine AK.trans ?_ (by with_reducible assumption)
      | refine QR.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_
          (by with_reducible assumption)
      | refine AK.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ ?_
          (by with_reducible assumption)))
section QuadRules2
variable {Q : Quad} {s s' t x : SvmState} {b : Bool} {c : UInt64}
/-- Lift a step writing only `Dex` and `Market`. -/
private theorem QR.liftDM {k : Nat} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)) (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m))
    (hMem : MemBelowSpOr s s' (DexMktWall Q.d Q.m)) (hSt : StackStep s s' k)
    (hSl : s'.slot = s.slot) : SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  have tri (c : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p c)) :=
    hMem.weaken (Nat.le_refl _) fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)
  have ⟨_, hL, hP, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi (tri false)
  have ⟨f, st, q, ak, _⟩ := QR.lift qf true hHi hD hM hP (tri true) hSt hSl
  ⟨f, st, q, ak (.of_eq hL)⟩
private theorem QR.capital (qf : Q.QF)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : FlatStep (inSpan (Q.p b) PortfolioHeader.size) s s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' :=
  have pf := qf.pfb b
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt (Q.p b) j) = Leg.read s (legPtrAt (Q.p b) j) :=
    Leg.read_eq_of_structMemWrites (pf.leg hj).vl (pf.vp.mono (by decide))
      (by decide) (spansDisjoint_symm (pf.arr.arraySlot_disj_hdr (Nat.lt_of_lt_of_eq hj (by decide)))) writes
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi (PflPres.of_capital read legs)
    (frame.1.weaken (Nat.le_refl _) fun _ => inSpan_hdr_pfl) frame.2.1 frame.2.2
  ⟨f, st, q, ak (.of_eq legs)⟩
private theorem setCap_qrule (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' :=
  have hp := (qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)
  have ⟨read, writes⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ hp h
  QR.capital qf read writes (storeU64_belowSp hp (by decide) h) hHi
private theorem addCap_qrule {r : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' :=
  have hp := (qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)
  have ⟨read, _, _, _, writes⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ hp h
  QR.capital qf read writes (addU64AtErr_belowSp (off := PortfolioHeader.capitalOff) hp (by decide) h) hHi
private theorem fee_qrule (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  have vd := qf.pfL.vd
  have vm := qf.pfL.vm
  have dm := qf.pfL.dm
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have mem : MemBelowSpOr s s' (DexMktWall Q.d Q.m) := by
    change SymExec.MemBelowSpOr _ _ _
    unfold DexMktWall
    svm_frame_close
  have drewards : (Dex.read s₂ Q.d).totalRewards = (Dex.read s Q.d).totalRewards := by svm_pres_close
  have enough : c.toNat ≤ (Dex.read s Q.d).totalCapital.toNat := by assumption
  have noWrap : (Dex.read s₂ Q.d).totalRewards.toNat + c.toNat < 2 ^ 64 := by assumption
  rw [drewards] at noWrap
  have hd : DexPres (Dex.read s Q.d) (Dex.read s' Q.d) := by
    have read : Dex.read s' Q.d = { Dex.read s Q.d with
        totalCapital := (Dex.read s Q.d).totalCapital - c, totalRewards := (Dex.read s₂ Q.d).totalRewards + c } := by
      svm_struct_update
    rw [read, drewards]
    refine ⟨rfl, rfl, rfl, rfl, fun inv => ?_⟩
    unfold DexBucketsConserved at inv ⊢
    dsimp only
    rw [u64_sub_toNat enough, u64_add_toNat noWrap]
    omega
  have hm : MktPres (Market.read s Q.m) (Market.read s' Q.m) := by
    have read : Market.read s' Q.m = { Market.read s Q.m with
        rewardAccrued := (Market.read s₁ Q.m).rewardAccrued + c } := by svm_struct_update
    rw [read]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  exact QR.liftDM qf hHi hd hm mem hstack hframe.slotEq
private theorem mktWrite_qrule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧
      AK Q s t ∧ k t = .ok r s' := by
  have hv := qf.pfL.vm
  have hd := qf.pfL.dm
  have hvD := qf.pfL.vd
  svm_symexec h 6
  have hMem : MemBelowSpOr s s₆ (DexMktWall Q.d Q.m) := by
    change SymExec.MemBelowSpOr _ _ _
    unfold DexMktWall
    svm_frame_close
  have hDex : Dex.read s₆ Q.d = Dex.read s Q.d := by svm_struct_update
  have hRead : Market.read s₆ Q.m = { Market.read s Q.m with
      oiLong := oiL, oiShort := oiS, rawBasisLong := rL, rawBasisShort := rS, adlLong := adlL, adlShort := adlS } := by
    svm_struct_update
  have hMP : MktPres (Market.read s Q.m) (Market.read s₆ Q.m) := by
    rw [hRead]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨_, _, hmf, hd, hmf0, hr⟩ => ⟨hL, hS, hmf, hd, hmf0, hr⟩⟩
  have ⟨f, st, q, ak⟩ := QR.liftDM qf hHi (hDex ▸ DexPres.refl _) hMP hMem hstack hframe.slotEq
  exact ⟨s₆, f, st, q, ak, h⟩
open LeanSVM.Verify.AccountFrameAuto in
private theorem StepFrame.quad {W : Ptr → Prop} {k : Nat} (f : StepFrame W k s s') (q : QR Q s s')
    (a : AK Q s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  ⟨f.toSymFrame, f.stack, q, a⟩
private theorem spread_qrule {qty px : UInt64} {clamp : Bool} (qf : Q.QF) (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 16 ∧ QR Q s s' ∧ AK Q s s' := by
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_qrule, addCap_qrule]
  all_goals
    try subst hpost
    exact StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain)
/-- An `IM` check stays valid across a stack-only step that follows a framed run from `s`. -/
private theorem PortImOk.glue {p slot : Ptr} (pf : PFrame Q.d Q.m p) (h : PortImOk t p slot)
    (hF : SymExec.SymFrame (fun _ => False) t s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (q : QR Q s t) : PortImOk s' p slot :=
  PortImOk_of_stackOnly pf (Nat.le_trans q.sp hHi) hF.mem h
private theorem AK.found {b : Bool} {mid r : UInt64} (hRes : FirstRes (LegMatch s (Q.p b) mid) 0 r) (hLt : r < MAX_LEGS)
    (a : AK Q s x) : (Leg.read x (legPtrAt (Q.p b) r)).active ≠ 0 :=
  a b r (UInt64.lt_iff_toNat_lt.mp hLt) (findLeg_active hRes hLt)
private theorem PortImOk.free {t : SvmState} {slot : Ptr}
    (hfree : ∀ slot, PortImOk t (Q.p false) slot → PortImOk s' (Q.p false) slot)
    (h : PortImOk t (Q.p false) slot) : PortImOk s' (Q.p false) slot :=
  hfree slot h
/-- Package an accumulated quad-wall frame, the chained effect and a postcondition. -/
private theorem QR.out {W : Ptr → Prop} {k K : Nat} {X : Prop} (f : SymExec.SymFrame W s s') (st : StackStep s s' k)
    (hW : ∀ x, W x → Q.W x) (hk : k ≤ K) (q : QR Q s s')
    (hx : X) : SymExec.SymFrame Q.W s s' ∧ StackStep s s' K ∧ QR Q s s' ∧ X :=
  ⟨⟨MemBelowBoundOr.weaken (Nat.le_refl _) hW f.mem, f.spLe, f.slotEq⟩, KernelSpecs.stackStep_mono st hk, q, hx⟩
private theorem bilat_qrule {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} (qf : Q.QF) (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (hActL : (Leg.read s (legPtrAt (Q.p true) slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt (Q.p false) slotS)).active ≠ 0) (hlo : 112 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur reqPos s = .ok () s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 112 ∧ QR Q s s' ∧ AK Q s s' := by
  unfold bilateralReduceCore at h
  svm_symexec +split h using [deriveAdl_qrule, legCloseCap_qrule, mktWrite_qrule, debit_qrule]
  all_goals
    try subst hpost
    first
      | exact StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain)
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
end QuadRules2
/-- `tradeCore`'s quad frame and effect, with the IM postconditions of the opening modes. -/
private def TCSpec (Q : Quad) (args : Ptr) (s s' : SvmState) : Prop :=
  SymExec.SymFrame Q.W s s' ∧ StackStep s s' 1056 ∧ QR Q s s' ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' (Q.p true) s.slot ∧ PortImOk s' (Q.p false) s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' (Q.p false) s.slot)
section QuadCore
variable {Q : Quad} {s s' : SvmState} {args : Ptr}
private theorem mode_ne {a b : UInt8} {P : Prop} (h : s.readU8 (args + TradeArgs.modeOff) = a)
    (hab : a ≠ b) : s.readU8 (args + TradeArgs.modeOff) = b → P :=
  fun hb => absurd (h.symm.trans hb) hab
private theorem tradeCore_m0 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, oracle_qrule, alloc_qrule, settle_qrule, spread_qrule, postAdl_qrule,
    deriveAdl_qrule, legCloseCap_qrule, marginReq_qrule, setCap_qrule, fee_qrule, mktWrite_qrule, credit_qrule,
    requireIm_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        refine QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨fun _ => ⟨?_, by with_reducible assumption⟩, fun hm2 => hm2.elim (mode_ne hm (by decide))
            (mode_ne hm (by decide))⟩
        exact PortImOk.glue qf.pfL (by with_reducible assumption) (by with_reducible assumption) hHi
          (by quad_chain)
private theorem tradeCore_m1 (qf : Q.QF) (hSp : StackRoom s 1056) (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, findLeg_qrule, settle_qrule, sideCap_qrule, bilat_qrule, spread_qrule,
    requireIm_qrule, free_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.found (by with_reducible assumption) hreq_2.1 (by quad_chain)
      | exact AK.found (by with_reducible assumption) hreq_2.2 (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        exact QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨mode_ne hm (by decide), fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
private theorem tradeCore_m23 {c : UInt8} (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = c) (hc : c = 2 ∨ c = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  rcases hc with rfl | rfl
  all_goals
    svm_symexec h using [step_kernelClock]
    replace h := oracle_ite h
    svm_symexec +split h using [findLeg_qrule, alloc_qrule, settle_qrule, sideCap_qrule, legCloseCap_qrule, debit_qrule,
      spread_qrule, marginReq_qrule, setCap_qrule, fee_qrule, credit_qrule, requireIm_qrule, free_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | exact AK.found (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | have q : QR Q s s' := by quad_chain
        refine QR.out hframe hstack (fun _ h => by simpa only [or_self, or_false, false_or] using h) (by omega) q
          ⟨mode_ne hm (by decide), fun _ => ?_⟩
        first
          | exact PortImOk.free (by with_reducible assumption) (by with_reducible assumption)
          | exact PortImOk.free (by with_reducible assumption) (PortImOk.glue qf.pfS
              (by with_reducible assumption) (by with_reducible assumption) hHi (by quad_chain))
end QuadCore
private theorem tradeCore_spec {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 1056)
    (h : tradeCore d m pL pS args s = .ok () s') :
    TQ d m pL pS s.stackSp.toNat s s' 1056 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' pS s.slot) := by
  suffices hc : TCSpec ⟨d, m, fun b => cond b pL pS⟩ args s s' from
    have ⟨f, st, q, h0, h23⟩ := hc
    ⟨⟨q.dex, q.mkt, q.pl, q.ps, f.mem, st, f.slotEq⟩, h0, h23⟩
  by_cases h0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0 qf hSp h0 h
  by_cases h1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1 qf hSp h1 h
  by_cases h2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact tradeCore_m23 qf hSp h2 (.inl rfl) h
  by_cases h3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m23 qf hSp h3 (.inr rfl) h
  unfold tradeCore at h
  svm_symexec h using [step_kernelClock]
  cases h
/-- H2b intermediate IM enforcement for `tradeNettedCore` (`mode = 4`):
    every net opening (`rem2 > 0`) enforces `PortImOk` on BOTH `pBuyer` and `pSeller` at `post`,
    and every pure handoff (`mode = 2` or `mode = 3` when `rem2 = 0`) enforces `PortImOk` on the
    transferee at `post`; only a 100% pure bilateral close (`cBoth = qty`) performs no opening. -/
def NettedOpenImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty) ∨
    (cBoth < qty ∧ (PortImOk post pBuyer pre.slot ∨ PortImOk post pSeller pre.slot))
section StackStores
variable {bound : Nat} {base off : UInt64} {s s' : SvmState}

private theorem stackStoreU8_below {v : UInt8} (hi : bound ≤ STACK_MEM_HI.toNat) (fit : base.toNat + off.toNat < bound)
    (h : storeU8 base off v s = .ok () s') :
    MemBelowBoundOr bound s s' (fun _ => False) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have maxAddress : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have addr := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have one : (1 : UInt64).toNat = 1 := rfl
  exact HandlerAuto.storeU8_belowBound (fun _ ⟨_, _⟩ => Or.inl (by omega)) h

private theorem stackStoreU64_below {v : UInt64} (hi : bound ≤ STACK_MEM_HI.toNat)
    (fit : base.toNat + off.toNat + 8 ≤ bound)
    (h : storeU64 base off v s = .ok () s') :
    MemBelowBoundOr bound s s' (fun _ => False) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have maxAddress : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have addr := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have width : (8 : UInt64).toNat = 8 := rfl
  exact HandlerAuto.storeU64_belowBound (by omega) (fun _ ⟨_, _⟩ => Or.inl (by omega)) h

end StackStores

private theorem sub_pos_of_le_of_ne {a b : UInt64} (h : b ≤ a) (hne : b ≠ a) : b < a ∧ a - b > 0 := by
  constructor <;> u64_arith
/-- One `tradeNettedCore` sub-trade on the stack-resident args `sub` (just below `s0.stackSp`):
`set_mode md; set_qty q; tradeCore`, with `tradeCore`'s IM implications read back at mode `md`. -/
private theorem netted_sub {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s sA sB s' : SvmState} {K : Nat} (q0 : TQ d m pL pS s0.stackSp.toNat s0 s K)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hR : StackRoom s0 (1056 + K))
    (ha : TradeArgs.set_mode sub md s = .ok () sA) (hb : TradeArgs.set_qty sub q sA = .ok () sB)
    (hc : tradeCore d m pL pS sub sB = .ok () s') :
    TQ d m pL pS s0.stackSp.toNat s0 s' (K + 1056) ∧
      (md = 0 → PortImOk s' pL s0.slot ∧ PortImOk s' pS s0.slot) ∧
      (md = 2 ∨ md = 3 → PortImOk s' pS s0.slot) := by
  have hHi := hR.2
  have h8 : TradeArgs.modeOff.toNat + 1 ≤ 40 := by decide
  have h16 : TradeArgs.qtyOff.toNat + 8 ≤ 40 := by decide
  have ⟨ma, spa, sla⟩ := stackStoreU8_below hHi (by omega) ha
  have ⟨mb, spb, slb⟩ := stackStoreU64_below hHi (by omega) hb
  have hMd : sB.readU8 (sub + TradeArgs.modeOff) = md := by
    have e1 := (storeU8_ok_iff _ _ _ _ _ _).mp ha
    have e2 := (storeU64_ok_iff _ _ _ _ _ _).mp hb
    have hS : sub.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
    svm_frame_close
  have qB := q0.trans (.ofStack (k := 0) qf hHi (ma.trans_same mb)
    (PeelFrameAuto.StackStep.of_sp_eq _ (spb.trans spa)) (slb.trans sla))
  obtain ⟨qc, h0, h23⟩ := tradeCore_spec qf (qB.room hR (by omega)) hc
  have hSl : sB.slot = s0.slot := qB.slot
  exact ⟨(qB.cat qc).mono (Nat.le_refl _) (by omega), fun hm => hSl ▸ h0 (hMd.trans hm),
    fun hm => hSl ▸ h23 (hm.imp hMd.trans hMd.trans)⟩
private theorem legCloseCapU64_qrule {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (hlo : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 :=
  (legCloseCapU64_stepB ⟨hlo, hHi⟩ h).qsym
private theorem tradeNettedCore_spec {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    TQ d m pBuyer pSeller s.stackSp.toNat s s' 3368 ∧ NettedOpenImEnforced m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_qrule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have hM : MemBelowSpOr s s₆ (fun _ => False) := by
    change SymExec.MemBelowSpOr _ _ _
    svm_frame_close
  have q2 := TQ.ofStack qf hHi hM hstack hframe.slotEq
  -- Step 1 (`cBoth > 0`): optional `mode = 1` bilateral close
  obtain ⟨s3, q3, h⟩ : ∃ s3, TQ d m pBuyer pSeller s.stackSp.toNat s s3 1112 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have hM9 : MemBelowSpOr s s₉ (fun _ => False) := by
        change SymExec.MemBelowSpOr _ _ _
        svm_frame_close
      have q2f := TQ.ofStack qf hHi hM9 hstack hframe.slotEq
      pbind' h _ s3 hPos
      have q := (tradeCore_spec qf.swap (q2f.room hSp (by omega)) hPos).1
      exact ⟨s3, (q2f.cat q.swap).mono (Nat.le_refl _) (by omega), h⟩
    · exact ⟨s₆, q2.mono (Nat.le_refl _) (by omega), h⟩
  let qty := (TradeArgs.read s args).qty
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  -- Step 2 (`rem1 > 0`): optional `mode = 2` / `mode = 3` handoff
  obtain ⟨s4, rem2, q4, hTailRun, hCase4⟩ : ∃ s4 rem2,
      TQ d m pBuyer pSeller s.stackSp.toNat s s4 2184 ∧ tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → rem2 > 0 ∨ PortImOk s4 pBuyer s.slot ∨ PortImOk s4 pSeller s.slot) := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hr1, h⟩
    · pbind' h remS s3a hRS
      pbind' h remB s3b hRB
      have hR3 := q3.room (need := 16) hSp (by omega)
      have hSa := legCloseCapU64_stepB (hR3.mono (by omega)) hRS
      have hSb := hSa.trans (legCloseCapU64_stepB (hSa.1.room_after hR3) hRB)
      have q3b := q3.cat (TQ.ofStack qf hR3.2 hSb.2.1 hSb.1 hSb.2.2)
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s3c hc
        pbind' h _ s3d hd
        os h s4 hTc ⟨q4, -, hIm⟩ (netted_sub qf.swap q3b.swap hSub (hSp.mono (by omega)) hc hd)
        exact ⟨s4, _, q4.swap, h, fun _ => Or.inr (Or.inl (hIm (Or.inl rfl)))⟩
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · pbind' h _ s3c hc
        pbind' h _ s3d hd
        os h s4 hTc ⟨q4, -, hIm⟩ (netted_sub qf q3b hSub (hSp.mono (by omega)) hc hd)
        exact ⟨s4, _, q4, h, fun _ => Or.inr (Or.inr (hIm (Or.inr rfl)))⟩
      · exact ⟨s3b, _, q3b.mono (Nat.le_refl _) (by omega), h, Or.inl⟩
    · exact ⟨s3, _, q3.mono (Nat.le_refl _) (by omega), h, fun hpos => absurd hpos hr1⟩
  -- Step 3 (`rem2 > 0`): residual `mode = 0` opening
  obtain ⟨qT, hTailIm, hNoTail⟩ : TQ d m pBuyer pSeller s.stackSp.toNat s s' 3240 ∧
      (rem2 > 0 → PortImOk s' pBuyer s.slot ∧ PortImOk s' pSeller s.slot) ∧ (¬ rem2 > 0 → s' = s4) := by
    rcases TypedTradeAndLiqSpecs.ifRun hTailRun with ⟨hpos, hT⟩ | ⟨hZ, hT⟩
    · pbind' hT _ sA ha
      pbind' hT _ sB hb
      obtain ⟨q5, hIm, -⟩ := netted_sub qf q4 hSub (hSp.mono (by omega)) ha hb hT
      exact ⟨q5, fun _ => hIm rfl, absurd hpos⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hT
      exact ⟨q4.mono (Nat.le_refl _) (by omega), fun hpos => absurd hpos hZ, fun _ => rfl⟩
  refine ⟨qT.mono (Nat.le_refl _) (by omega), closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1, ?_⟩
  change cBoth = qty ∨ _
  by_cases hcEq : cBoth = qty
  · exact Or.inl hcEq
  have hcLe : cBoth ≤ qty := by
    show (if qty < minCS then qty else minCS) ≤ qty
    split
    · exact UInt64.le_refl _
    · exact UInt64.not_lt.mp ‹_›
  obtain ⟨hcLt, hr1Pos⟩ := sub_pos_of_le_of_ne hcLe hcEq
  refine Or.inr ⟨hcLt, ?_⟩
  by_cases hr2 : rem2 > 0
  · exact Or.inl (hTailIm hr2).1
  rw [hNoTail hr2]
  exact (hCase4 hr1Pos).resolve_left hr2
private inductive Side where
  | long | short

private def Side.portfolio (side : Side) (pL pS : Ptr) : Ptr :=
  match side with
  | .long => pL
  | .short => pS

private def Side.other (side : Side) (pL pS : Ptr) : Ptr := side.portfolio pS pL

private theorem Side.portfolio_ite {c : Prop} [Decidable c]
    (a b : Ptr) : (if c then Side.long else Side.short).portfolio a b = (if c then a else b) := by
  split <;> rfl

section TradeDispatch
variable {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8}

/-- Both handlers dispatch the same core. The frame is expressed in the caller's
portfolio order, while the IM evidence records the actual core order. -/
private theorem tradeDispatch_spec (side : Side) (qf : QuadFrame d m pL pS)
    (room : StackRoom s 3368)
    (run : (if mode == 4 then tradeNettedCore d m (side.portfolio pL pS) (side.other pL pS) args
      else tradeCore d m (side.portfolio pL pS) (side.other pL pS) args) s = .ok () s') :
    TQ d m pL pS s.stackSp.toNat s s' 3368 ∧
      let a := side.portfolio pL pS
      let b := side.other pL pS
      (mode = 4 ∧ tradeNettedCore d m a b args s = .ok () s' ∧ NettedOpenImEnforced m a b args s s') ∨
      (mode ≠ 4 ∧ tradeCore d m a b args s = .ok () s' ∧
        (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' a s.slot ∧ PortImOk s' b s.slot)) := by
  have frame : QuadFrame d m (side.portfolio pL pS) (side.other pL pS) := side.casesOn qf qf.swap
  have orient : TQ d m (side.portfolio pL pS) (side.other pL pS) s.stackSp.toNat s s' 3368 →
      TQ d m pL pS s.stackSp.toNat s s' 3368 := side.casesOn id TQ.swap
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨h, run⟩ | ⟨h, run⟩
  · obtain ⟨q, him⟩ := tradeNettedCore_spec frame room run
    exact ⟨orient q, Or.inl ⟨beq_iff_eq.mp h, run, him⟩⟩
  · obtain ⟨q, him, _⟩ := tradeCore_spec frame (room.mono (by decide)) run
    exact ⟨orient (q.mono (Nat.le_refl _) (by decide)), Or.inr ⟨fun e => h (beq_iff_eq.mpr e), run, him⟩⟩

end TradeDispatch
/-! ### 5. `PureMemOnly`, Master `commitTx` Invariant Lift, & Op 11 (`handleTrade_pres`) -/
private def PureMemOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s1 s2 a s', s2.mem = s1.mem → m s1 = .ok a s' → m s2 = .ok a s2 ∧ s' = s1
private theorem pmo_pure {α : Type} (v : α) : PureMemOnly (Pure.pure v) := fun _ _ _ _ _ hOk => by
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
  exact ⟨rfl, rfl⟩
private theorem pmo_require (c : Bool) (e : UInt64) : PureMemOnly (SolanaM.require c e) := fun _ _ _ _ _ hOk => by
  obtain ⟨hc, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hOk
  exact ⟨(require_ok_iff _ _ _ _ _).mpr ⟨hc, rfl⟩, rfl⟩
private theorem pmo_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : PureMemOnly m)
    (hf : ∀ a, PureMemOnly (f a)) : PureMemOnly (m >>= f) := by
  intro s1 s2 b s' hMem hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, sm, h1, h2⟩
  obtain ⟨h1', hSm⟩ := hm s1 s2 a sm hMem h1
  rw [hSm] at h2
  obtain ⟨h2', hs'⟩ := hf a s1 s2 b s' hMem h2
  exact ⟨(bind_ok_iff _ _ _ _ _).mpr ⟨a, s2, h1', h2'⟩, hs'⟩
private theorem pmo_rawLoadU8 (p : Ptr) : PureMemOnly (rawLoadU8 p) := fun _ _ _ _ hMem hOk => by
  obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff _ _ _ _).mp hOk
  exact ⟨(rawLoadU8_ok_iff _ _ _ _).mpr ⟨by simp [SvmState.readU8, hMem], rfl⟩, rfl⟩
private theorem pmo_rawLoadU32 (p : Ptr) : PureMemOnly (rawLoadU32 p) := fun _ _ _ _ hMem hOk => by
  obtain ⟨rfl, rfl⟩ := (rawLoadU32_ok_iff _ _ _ _).mp hOk
  exact ⟨(rawLoadU32_ok_iff _ _ _ _).mpr ⟨by simp only [SvmState.readU32, hMem], rfl⟩, rfl⟩
private theorem pmo_rawLoadU64 (p : Ptr) : PureMemOnly (rawLoadU64 p) := fun _ _ _ _ hMem hOk => by
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hOk
  exact ⟨(rawLoadU64_ok_iff _ _ _ _).mpr ⟨by simp only [SvmState.readU64, SvmState.readU32, hMem], rfl⟩, rfl⟩
open Lean in
/-- Close `PureMemOnly` goals of read-only `do` programs by structural decomposition into the
`pmo_*` leaf lemmas (`bind`, `if`/`match` splits, loads, guards, cursors, account parsing). -/
local macro "pmo_auto" : tactic => do
  let nc := mkIdent `pmo_nextCursor
  let sk := mkIdent `pmo_skipAccounts
  let p6 := mkIdent `pmo_parse6
  let rd := mkIdent `pmo_resolveDup
  let nd := mkIdent `pmo_requireNonDup
  `(tactic| repeat' first
    | with_reducible exact pmo_pure _
    | with_reducible exact pmo_require _ _
    | with_reducible exact pmo_rawLoadU8 _
    | with_reducible exact pmo_rawLoadU64 _
    | with_reducible exact $nc _
    | with_reducible exact $sk _ _
    | with_reducible exact $p6 _
    | with_reducible exact $rd _ _ _ _
    | with_reducible refine pmo_bind ?_ fun _ => ?_
    | split
    | exact $nd _ _)
private theorem pmo_nextCursor (acc : AccountView) : PureMemOnly (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  pmo_auto
private theorem pmo_skipAccounts (cur rem : UInt64) : PureMemOnly (Input.skipAccounts cur rem) := by
  rw [Input.skipAccounts]
  by_cases h : rem = 0
  · rw [dite_eq_left h]
    exact pmo_pure cur
  · rw [dite_eq_right h]
    exact pmo_bind (pmo_nextCursor cur) fun nxt => pmo_skipAccounts nxt (rem - 1)
termination_by rem.toNat
decreasing_by
  have : rem.toNat ≠ 0 := fun hz => h ((UInt64.toNat_inj (b := 0)).mp hz)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  change (rem - 1).toNat < rem.toNat
  rw [toNat_sub_eq (by omega), h1]
  omega
private theorem pmo_parse6 (input : Ptr) : PureMemOnly (Input.parse6 input) := by
  unfold Input.parse6 Input.numAccounts
  pmo_auto
private theorem pmo_requireNonDup (acc : AccountView)
    (err : UInt64) : PureMemOnly (AccountView.requireNonDup acc err) :=
  pmo_bind (pmo_rawLoadU8 acc) fun _ => pmo_require _ err
private theorem pmo_resolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64) : PureMemOnly (AccountView.resolveDup acc prevIdx prevAcc err) := by
  unfold AccountView.resolveDup
  pmo_auto
private theorem pmo_checkWritable (acc : AccountView)
    (err : UInt64) : PureMemOnly (LeanSVM.Verify.checkWritable acc err) := by
  unfold LeanSVM.Verify.checkWritable AccountView.requireWritable AccountView.isWritable
  pmo_auto
private theorem pmo_requireKeyEq (p1 p2 err : Ptr) : PureMemOnly (LeanSVM.requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq pubkeyEq
  pmo_auto
private theorem pmo_checkOwnedMagic (acc : AccountView) (progId exactLen : UInt64) (magic : UInt32)
    (err : UInt64) : PureMemOnly (LeanSVM.Verify.checkOwnedMagic acc progId exactLen magic err) :=
  pmo_bind
    (pmo_bind (pmo_requireKeyEq _ progId Err.illegalOwner) fun _ =>
      pmo_bind (pmo_rawLoadU64 _) fun dlen =>
      pmo_require (dlen == exactLen) Err.invalidAccountData)
    fun _ => pmo_bind (pmo_rawLoadU32 _) fun m => pmo_require (m == magic) err
local instance {a : AccountView} {pid sz : UInt64} {magic : UInt32} {err : UInt64} :
    SvmPeel.PureOp (checkOwnedMagic a pid sz magic err) :=
  ⟨fun s r t h => (pmo_checkOwnedMagic _ _ _ _ _ s s r t rfl h).2⟩
local instance {a b err : Ptr} : SvmPeel.PureOp (requireKeyNe a b err) :=
  ⟨fun _ _ _ h => ((requireKeyNe_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_dex base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_owner base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp h).2⟩
local instance {base pk err : Ptr} : SvmPeel.PureOp (PortfolioHeader.require_matcherCtx base pk err) :=
  ⟨fun _ _ _ h => ((PortfolioHeader.require_matcherCtx_ok_iff _ _ _ _ _).mp h).2⟩
local macro "peel_check " h:ident " with " hCheck:ident : tactic =>
  `(tactic| (have peeled := SvmPeel.bind_pureM_ok $h
             clear $h
             rcases peeled with ⟨⟨⟩, $hCheck, $h⟩))
private theorem pmo_tradePrefixUnpack
    (input : Ptr) : PureMemOnly (Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack input) := by
  unfold Percolator.Core.TradeAndLiqOps.TradePrefixAccs.unpack
  pmo_auto
private theorem activeLockedSum_eq_legSum (s : SvmState) (p : Ptr) (a : ChainAcct)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    activeLockedSum s p = _root_.Percolator.Verify.TypedChainComposition.legSum Leg.lockedMm a := by
  unfold activeLockedSum _root_.Percolator.Verify.TypedChainComposition.legSum
  rw [show MAX_LEGS.toNat = 8 from rfl]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm)
private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr, activeLockedSum_eq_legSum s p a hSlots]
private theorem slotAcct_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {k : Nat} {b : TxSlotBundle c metas signers ix progId k} {i : Fin k} {a : ChainAcct}
    (h : c.accts (b.key i) = some a) : b.acct i = a :=
  AgaveAuto.acctOrEmpty_eq_of_lookup h

private theorem readStruct_commitTx {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {α : Type} (codec : TypedStructCodec α) {sPost : SvmState} {i : Fin k}
    (hnd : b.nonDup i = true) {old : ChainAcct}
    (hOld : c.accts (b.key i) = some old) (hSz : codec.size.toNat ≤ old.data.size)
    (hw : metaIsWritable metas (b.key i) = true)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      a.owner = old.owner ∧ a.data.size = old.data.size ∧ a.executable = old.executable ∧
      codec.readBytes a.data = codec.read sPost (b.dataPtr i.val) := by
  have hr := (TxCommitFrame.readback_of_header ⟨hnd, hw⟩ hHdr).1
  have he : b.acct i = old := slotAcct_eq hOld
  exact ⟨_, hr.lookup, hr.owner_eq.trans (congrArg ChainAcct.owner he),
    hr.data_size_eq.trans (congrArg (fun a => a.data.size) he),
    hr.executable_eq.trans (congrArg ChainAcct.executable he),
    hr.readStruct codec (by rwa [he])⟩
private theorem portfolio_commitTx_pres {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {sPost : SvmState} {i : Fin k}
    (hw : TxCommitFrame.WritableSlot b i) {old : ChainAcct}
    (hOld : c.accts (b.key i) = some old) (hIs : IsPflAcct progId old)
    (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧
      IsPflAcct progId a ∧ (pflOf a).dex = (pflOf old).dex ∧
      (PflMmExact old → PflMmExact a) := by
  have he : b.acct i = old := slotAcct_eq hOld
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size :=
    Nat.le_of_eq (by rw [he, hIs.2.1, portfolioLayout_totalSize])
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b hw.1 hFit
  rw [he] at hPre hLegs
  have hr := (TxCommitFrame.readback_of_header hw hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  refine ⟨_, hr.lookup, ⟨hr.owner_eq.trans (he ▸ hIs.1),
    hr.data_size_eq.trans (he ▸ hIs.2.1), ?_⟩, ?_, fun h => ?_⟩
  · exact (congrArg PortfolioHeader.magic hPost).trans (hPres.1.trans ((congrArg _ hPre).symm.trans hIs.2.2))
  · exact (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  · exact (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr h))
/-- Lift an account predicate by checking only the canonical dirty slots.
    The predicate must hold on newly materialized empty accounts and be independent of lamports. -/
theorem commitTx_preserves_pred_of_dirtySlots {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (P : Pubkey → ChainAcct → Prop) (hLam : ∀ key a lam, P key a → P key { a with lamports := lam })
    (hEmpty : ∀ key lam, P key (emptyChainAcct key lam))
    (hOld : ∀ key a, c.accts key = some a → P key a)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirty : ∀ i : Fin k, i.val ∈ dirty → b.nonDup i = true →
      ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → P (b.key i) a) :
    ∀ key a, (commitTx c metas signers sPost).accts key = some a → P key a := by
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId
    defaultCpiHandler sPost (b.inDirtySlots dirty) b.hB hOld ?_ ?_
  · intro x hx hClean
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact hMem x (fun h => h.elim (fun hs => by omega) hClean)
  · rintro _ j hj rfl nd hw ⟨x, hx, i, hi, hnd, hix⟩
    have hx' := inSlotHeaderOrData_sub_inSlotFull
      (serializeTx_slot_info c metas signers ix progId b.hB hj nd).2.1 hx
    have he : j = i.val := Classical.byContradiction fun hne =>
      inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (Ne.symm hne) (b.hNonDup i hnd) nd hx' hix
    subst j
    exact hDirty i hi hnd _ (commitTx_writable_at_slot c metas signers sPost hw hj rfl nd)
/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`). -/
private theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState}
    {iDex iPfl1 iPfl2 : Fin k}
    (hNdD : b.nonDup iDex = true) (hNdP1 : b.nonDup iPfl1 = true) (hNdP2 : b.nonDup iPfl2 = true)
    (hWD : metaIsWritable metas (b.key iDex) = true)
    (hWP1 : metaIsWritable metas (b.key iPfl1) = true)
    (hWP2 : metaIsWritable metas (b.key iPfl2) = true)
    {dAcct p1Acct p2Acct : ChainAcct}
    (hOldD : c.accts (b.key iDex) = some dAcct) (hIsD : IsDexAcct w.progId dAcct)
    (hOldP1 : c.accts (b.key iPfl1) = some p1Acct) (hIsP1 : IsPflAcct w.progId p1Acct)
    (hOldP2 : c.accts (b.key iPfl2) = some p2Acct) (hIsP2 : IsPflAcct w.progId p2Acct)
    (hHdrD : AccMemUnchanged b.sPre sPost (b.slotPtr iDex.val) 88)
    (hHdrP1 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl1.val) 88)
    (hHdrP2 : AccMemUnchanged b.sPre sPost (b.slotPtr iPfl2.val) 88)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    {mktSlots : List (Fin k)}
    (hMktSpec : ∀ im ∈ mktSlots,
      b.nonDup im = true ∧ metaIsWritable metas (b.key im) = true ∧
      (∃ mAcct : ChainAcct, c.accts (b.key im) = some mAcct ∧ IsMktAcct w.progId mAcct ∧
        (mktOf mAcct).dex = b.key iDex) ∧
      AccMemUnchanged b.sPre sPost (b.slotPtr im.val) 88 ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirtyCases : ∀ i : Fin k, b.nonDup i = true → i.val ∈ dirty →
      i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots ∨
      (b.key i ≠ w.vaultKey ∧
       (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
       ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
         a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET))
    (hInv : w.Inv c) :
    StepFacts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old)
      (hKey : ¬ Dirty key) : (commitTx c metas signers sPost).accts key = some old := by
    rw [← hOld]
    exact b.commitTx_untouched_of_memStackOr rfl hMem
      (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩) (by simp [hOld])
  have ⟨d', hd', hDOwn, hDSz, _, hDRead⟩ :=
    readStruct_commitTx b (svm_codec Dex) hNdD hOldD (Nat.le_of_eq hIsD.2.1.symm) hWD hHdrD
  have hDPre : dexOf dAcct = Dex.read b.sPre (b.dataPtr iDex.val) := slotAcct_eq hOldD ▸
    Dex.readBytes_eq_read_pre b hNdD ((slotAcct_eq hOldD).symm ▸ Nat.le_of_eq hIsD.2.1.symm)
  have hDex : DexPres (dexOf dAcct) (dexOf d') := hDPre ▸ (show dexOf d' = _ from hDRead) ▸ hDPres
  have hIsDex' : IsDexAcct w.progId d' :=
    ⟨hDOwn.trans hIsD.1, hDSz.trans hIsD.2.1, hDex.1.trans hIsD.2.2⟩
  have hClash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct} {x y : α}
      (ha : db.accts key = some a') (hb : db.accts key = some a) (h1 : f a' = x) (h2 : f a = y)
      (hxy : x ≠ y) : False := hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))
  have hPortfolio {i : Fin k} {a : ChainAcct}
      (hw : TxCommitFrame.WritableSlot b i) (hOld : c.accts (b.key i) = some a)
      (hIs : IsPflAcct w.progId a)
      (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
      (hPres : PflPres b.sPre sPost (b.dataPtr i.val)) :
      DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
    obtain ⟨post, hPost, hIs', hLink, hMm⟩ := portfolio_commitTx_pres b hw hOld hIs hHdr hPres
    refine ⟨fun _ ha hm _ => (hClash (·.data.size) ha hPost hm.2.1 hIs'.2.1 (by decide)).elim,
      fun a' ha _ hd => ?_, fun _ ha hm _ => (hClash (·.data.size) ha hOld hm.2.1 hIs.2.1 (by decide)).elim,
      fun _ ha hr => (hClash (byteArrayReadU32 ·.data 0) ha hOld hr.2.2 hIs.2.2 (by decide)).elim⟩
    cases Option.some.inj (ha.symm.trans hPost)
    exact hMm (hPf _ _ hOld hIs (hLink.symm.trans hd))
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ h he => absurd (h.symm.trans he) (Option.some_ne_none _)) hMem
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨old, hOld, hNe⟩, hRet⟩
    · exact DirtyOK.sized hOldD hd' (hIsD.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans hIsD.2.2) (by decide))
    · exact hPortfolio ⟨hNdP1, hWP1⟩ hOldP1 hIsP1 hHdrP1 hP1Pres
    · exact hPortfolio ⟨hNdP2, hWP2⟩ hOldP2 hIsP2 hHdrP2 hP2Pres
    · obtain ⟨nd, hw, ⟨old, hOld, hIs, _⟩, hHdr, hPres⟩ := hMktSpec i hm
      have hFit : Market.size.toNat ≤ old.data.size := Nat.le_of_eq hIs.2.1.symm
      obtain ⟨post, hPost, hOwner, hSize, _, hRead⟩ :=
        readStruct_commitTx b (svm_codec Market) nd hOld hFit hw hHdr
      have hPre : mktOf old = Market.read b.sPre (b.dataPtr i.val) :=
        slotAcct_eq hOld ▸ Market.readBytes_eq_read_pre b nd ((slotAcct_eq hOld).symm ▸ hFit)
      have hPres' : MktPres (mktOf old) (mktOf post) := hPre ▸ (show mktOf post = _ from hRead) ▸ hPres
      have hIs' : IsMktAcct w.progId post :=
        ⟨hOwner.trans hIs.1, hSize.trans hIs.2.1, hPres'.1.trans hIs.2.2⟩
      refine ⟨fun a ha _ hd => ?_,
        fun _ ha hp _ => (hClash (·.data.size) ha hPost hp.2.1 hIs'.2.1 (by decide)).elim, fun a ha _ hd => ?_,
        fun _ ha hr => (hClash (byteArrayReadU32 ·.data 0) ha hOld hr.2.2 hIs.2.2 (by decide)).elim⟩
      · cases Option.some.inj (ha.symm.trans hPost)
        exact hPres'.2.2.2.2.2.2.2 (hMk _ _ hOld hIs (hPres'.2.1.symm.trans hd))
      · cases Option.some.inj (ha.symm.trans hOld)
        exact ⟨post, hPost, Or.inl ⟨hIs', hPres'.2.1.trans hd, hPres'.2.2.2.2.2.2.1⟩⟩
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => hClash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => hClash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, nd, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨hNeV, _, _⟩
      · exact hClash (·.data.size) hOldD hv' hIsD.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP1 hv' hIsP1.2.1 hIsV.2.1 (by decide)
      · exact hClash (·.data.size) hOldP2 hv' hIsP2.2.1 hIsV.2.1 (by decide)
      · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
        exact hClash (·.data.size) ha hv' hIs.2.1 hIsV.2.1 (by decide)
      · exact hNeV hk
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · have he := Option.some.inj (hOldD.symm.trans (hk.symm ▸ hd))
      subst d
      refine ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk,
        hDex.2.1, hv', hIsV, hMint.trans hDex.2.1.symm, hOwn, hDel, ?_, ?_, fun _ => Nat.le_refl _⟩
      · rwa [hDex.2.2.2.1]
      · rw [hDex.2.2.2.1]
        exact Nat.le_refl _
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, nd, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases hDirtyCases i nd hi with rfl | rfl | rfl | hm | ⟨_, ⟨a, ha, hNe⟩, _⟩
        · exact hk he
        · exact hClash (·.data.size) hOldP1 hd'' hIsP1.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.data.size) hOldP2 hd'' hIsP2.2.1 hIsD0.2.1 (by decide)
        · obtain ⟨_, _, ⟨a, ha, hIs, _⟩, _, _⟩ := hMktSpec i hm
          exact hClash (·.data.size) ha hd'' hIs.2.1 hIsD0.2.1 (by decide)
        · exact hClash (·.owner) ha hd'' rfl hIsD0.1 hNe
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
private theorem quadWall_inDirtyDataSlots {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {iD iM iPL iPS : Fin k}
    (hNdD : b.nonDup iD = true) (hNdM : b.nonDup iM = true)
    (hNdPL : b.nonDup iPL = true) (hNdPS : b.nonDup iPS = true)
    (hSzD : Dex.size.toNat ≤ (b.acct iD).data.size)
    (hSzM : Market.size.toNat ≤ (b.acct iM).data.size)
    (hSzPL : PflOff.size.toNat ≤ (b.acct iPL).data.size)
    (hSzPS : PflOff.size.toNat ≤ (b.acct iPS).data.size)
    {dirty : List Nat} (hiD : iD.val ∈ dirty) (hiM : iM.val ∈ dirty)
    (hiPL : iPL.val ∈ dirty) (hiPS : iPS.val ∈ dirty) :
    ∀ x, QuadWall (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iPL.val) (b.dataPtr iPS.val) x →
      b.inDirtyDataSlots dirty x := by
  intro x hx
  have hIn {idx : Fin k} {sz : UInt64} (hnd : b.nonDup idx = true) (hmem : idx.val ∈ dirty)
      (hle : sz.toNat ≤ (b.acct idx).data.size) (hsp : inSpan (b.dataPtr idx.val) sz x) :
      b.inDirtyDataSlots dirty x :=
    ⟨idx, hmem, hnd, hsp.1, Nat.lt_of_lt_of_le hsp.2 (by omega)⟩
  exact hx.elim (hIn hNdD hiD hSzD) fun h => h.elim (hIn hNdM hiM hSzM) fun h =>
    h.elim (hIn hNdPL hiPL hSzPL) (hIn hNdPS hiPS hSzPS)
private theorem mkt_dex_of_req {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    {iM iD : Fin k} (hndM : b.nonDup iM = true) (hndD : b.nonDup iD = true)
    {mA : ChainAcct} (hmSome : c.accts (b.key iM) = some mA) (hmSz : Market.size.toNat ≤ mA.data.size)
    (hReq : readPubkey b.sPre (b.dataPtr iM.val + Market.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr iD.val))) :
    (mktOf mA).dex = b.key iD := by
  have hPre := Market.readBytes_eq_read_pre b hndM (slotAcct_eq hmSome ▸ hmSz)
  rw [slotAcct_eq hmSome] at hPre
  exact (congrArg Market.dex hPre).trans (hReq.trans (b.lift_read_keyPtr hndD))
private theorem PflPres.of_sPreCpi {d m p : Ptr} (pf : PFrame d m p) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (hCpi : VerifyCpiHandler) {s' : SvmState} (h : PflPres (b.sPreCpi hCpi) s' p) : PflPres b.sPre s' p :=
  have ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged (s' := b.sPreCpi hCpi) pf.vp
    fun x _ => congrFun (b.sPreCpi_mem hCpi).symm x
  (PflPres.of_reads hHdr hLegs).trans h
private theorem handleTrade_body_out {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hCpi : VerifyCpiHandler)
    (b : Percolator.Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix progId)
    {s1 sPost : SvmState} {k : Nat}
    (hSz0 : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size)
    (hSz1 : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size)
    (hSz2 : PflOff.size.toNat ≤ (b.tx.acct ⟨2, by decide⟩).data.size)
    (hSz4 : PflOff.size.toNat ≤ (b.tx.acct ⟨4, by decide⟩).data.size)
    (qf : QuadFrame (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4))
    (hPre : StepOKB (b.tx.sPreCpi hCpi) s1 k)
    (q : TQ (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4) s1.stackSp.toNat s1 sPost 3368) :
    DexPres (Dex.read b.tx.sPre (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) ∧
    MktPres (Market.read b.tx.sPre (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 2) ∧
    PflPres b.tx.sPre sPost (b.tx.dataPtr 4) ∧
    MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) := by
  have hUnPre := MemBelowBoundOr.quad_unchanged qf (Nat.le_refl _) hPre.2.1
  have hMemCpi : MemBelowSpOr (b.tx.sPreCpi hCpi) sPost
      (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) :=
    MemBelowSpOr.trans hPre.weaken hPre.1.2 q.mem
  have hMemPre : MemBelowBoundOr b.tx.sPre.stackSp.toNat b.tx.sPre sPost
      (QuadWall (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4)) :=
    fun x hx => (hMemCpi x hx).trans (congrFun (b.tx.sPreCpi_mem hCpi) x)
  have hm := b.tx.sPreCpi_mem hCpi
  have hDR : Dex.read s1 (b.tx.dataPtr 0) = Dex.read b.tx.sPre (b.tx.dataPtr 0) :=
    hUnPre.1.trans (Dex.read_eq_of_mem_agree qf.pfL.vd (fun x _ => congrFun hm x))
  have hMR : Market.read s1 (b.tx.dataPtr 1) = Market.read b.tx.sPre (b.tx.dataPtr 1) :=
    hUnPre.2.1.trans (Market.read_eq_of_mem_agree qf.pfL.vm (fun x _ => congrFun hm x))
  refine ⟨(congrArg (DexPres · _) hDR).mp q.dex, (congrArg (MktPres · _) hMR).mp q.mkt,
    PflPres.of_sPreCpi qf.pfL b.tx hCpi (hUnPre.2.2.2.2.2.2.1.trans q.pl),
    PflPres.of_sPreCpi qf.pfS b.tx hCpi (hUnPre.2.2.2.2.2.2.2.trans q.ps), ?_⟩
  exact MemBelowBoundOr.to_memStackOr (Nat.le_refl _) (hMemPre.weaken (Nat.le_refl _)
    (quadWall_inDirtyDataSlots b.tx b.dex_nonDup b.mkt_nonDup b.pflL_nonDup b.pflS_nonDup
      hSz0 hSz1 hSz2 hSz4 (by simp) (by simp) (by simp) (by simp)))
/-- A pure two-way choice feeding a continuation: keep only the continuation. -/
private theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals
    obtain ⟨v, _, h⟩ := SvmPeel.bind_pureM_ok h
    exact ⟨v, h⟩
private theorem tradeCore_trule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m pL pS args s = .ok () s') : TQ d m pL pS s.stackSp.toNat s s' 3368 :=
  (tradeCore_spec qf ⟨by omega, hHi⟩ h).1.mono (Nat.le_refl _) (by decide)
private theorem tradeNetted_trule {d m pL pS args : Ptr} {s s' : SvmState} (qf : QuadFrame d m pL pS)
    (hlo : 3368 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore d m pL pS args s = .ok () s') : TQ d m pL pS s.stackSp.toNat s s' 3368 :=
  (tradeNettedCore_spec qf ⟨hlo, hHi⟩ h).1
/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`.** -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ hRun _
  change handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  pbind' hRun accs sUnp hUnp
  obtain ⟨hUnpTx, rfl⟩ :=
    pmo_tradePrefixUnpack ACC_MEM_LO _ (serializeTx c metas signers ix w.progId) _ _ (by rfl) hUnp
  rcases accs with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, ixS, pid⟩
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound (progId := w.progId) hB hUnpTx
  dsimp only at hRun
  peel_check hRun with _h
  peel_check hRun with _h
  peel_check hRun with _h
  peel_check hRun with hWD
  peel_check hRun with hWM
  peel_check hRun with hWPL
  peel_check hRun with hWPS
  peel_check hRun with _h
  peel_check hRun with hOMD
  peel_check hRun with hOMM
  peel_check hRun with hOMPL
  peel_check hRun with hOMPS
  ov hRun _ _ hReqDM ⟨hMktDexRaw, rfl⟩ ((Market.require_dex_ok_iff _ _ _ _ _).mp)
  pgets hRun
  -- Extract writable & owned+magic invariants from runtime checks
  have hW {i : Fin 6} (hnd : b.tx.nonDup i = true) {e : UInt64} {s' : SvmState}
      (h : checkWritable (b.tx.slotPtr i.val) e (b.tx.sPreCpi hCpi) = .ok () s') :=
    (b.tx.lift_checkWritable hnd (pmo_checkWritable _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl h).1).1
  have hOM {i : Fin 6} (hnd : b.tx.nonDup i = true) {n e : UInt64} {mg : UInt32} {s' : SvmState}
      (h4 : 4 ≤ n.toNat)
      (h : checkOwnedMagic (b.tx.slotPtr i.val) b.tx.progIdPtr n mg e (b.tx.sPreCpi hCpi) = .ok () s') :=
    (b.tx.lift_checkOwnedMagic hnd h4 (pmo_checkOwnedMagic _ _ _ _ _ (b.tx.sPreCpi hCpi) b.tx.sPre () _ rfl h).1).2
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ := hOM b.dex_nonDup (by decide) hOMD
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := hOM b.mkt_nonDup (by decide) hOMM
  obtain ⟨pLAcct, hpLSome, hpLOwn, hpLSz, hpLMag, hpLSv⟩ := hOM b.pflL_nonDup (by decide) hOMPL
  obtain ⟨pSAcct, hpSSome, hpSOwn, hpSSz, hpSMag, hpSSv⟩ := hOM b.pflS_nonDup (by decide) hOMPS
  have hSz0 := (slotAcct_eq hdSome).symm ▸ Nat.le_of_eq hdSz.symm
  have hSz1 := (slotAcct_eq hmSome).symm ▸ Nat.le_of_eq hmSz.symm
  have hSz2 := (slotAcct_eq hpLSome).symm ▸ Nat.le_of_eq hpLSz.symm
  have hSz4 := (slotAcct_eq hpSSome).symm ▸ Nat.le_of_eq hpSSz.symm
  have hDM := b.tx.lift_disj_data (by decide) b.dex_nonDup b.mkt_nonDup hSz0 hSz1
  have qf : QuadFrame (b.tx.dataPtr 0) (b.tx.dataPtr 1) (b.tx.dataPtr 2) (b.tx.dataPtr 4) :=
    ⟨⟨hdSv, hmSv, hpLSv, hDM, b.tx.lift_disj_data (by decide) b.dex_nonDup b.pflL_nonDup hSz0 hSz2,
      b.tx.lift_disj_data (by decide) b.mkt_nonDup b.pflL_nonDup hSz1 hSz2⟩,
     ⟨hdSv, hmSv, hpSSv, hDM, b.tx.lift_disj_data (by decide) b.dex_nonDup b.pflS_nonDup hSz0 hSz4,
      b.tx.lift_disj_data (by decide) b.mkt_nonDup b.pflS_nonDup hSz1 hSz4⟩,
     b.tx.lift_disj_data (by decide) b.pflL_nonDup b.pflS_nonDup hSz2 hSz4⟩
  obtain ⟨hD_out, hM_out, hPL_out, hPS_out, hDirtyMem⟩ :
      DexPres (Dex.read b.tx.sPre (b.tx.dataPtr 0)) (Dex.read sPost (b.tx.dataPtr 0)) ∧
      MktPres (Market.read b.tx.sPre (b.tx.dataPtr 1)) (Market.read sPost (b.tx.dataPtr 1)) ∧
      PflPres b.tx.sPre sPost (b.tx.dataPtr 2) ∧ PflPres b.tx.sPre sPost (b.tx.dataPtr 4) ∧
      MemStackOr b.tx.sPre sPost (b.tx.inDirtyDataSlots [0, 1, 2, 4]) := by
    have hLo : 3456 ≤ (serializeTxWithCpi c metas signers ix w.progId hCpi).stackSp.toNat :=
      (by decide : 3456 ≤ STACK_MEM_HI.toNat)
    have hHi : (serializeTxWithCpi c metas signers ix w.progId hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_refl _
    obtain ⟨_, hRun⟩ := pure_ite_bind hRun
    svm_symexec +split hRun using [tradeCore_trule, tradeNetted_trule]
    all_goals
      have hM : MemBelowSpOr (serializeTxWithCpi c metas signers ix w.progId hCpi) s₁₅ (fun _ => False) := by
        change SymExec.MemBelowSpOr _ _ _
        svm_frame_close
      first
        | exact handleTrade_body_out hCpi b hSz0 hSz1 hSz2 hSz4 qf ⟨hstack, hM, hframe.slotEq⟩ htradeCore_1
        | exact handleTrade_body_out hCpi b hSz0 hSz1 hSz2 hSz4 qf ⟨hstack, hM, hframe.slotEq⟩ htradeNettedCore_1
  have hHdrU {idx : Fin 6} (hnd : b.tx.nonDup idx = true) :=
    b.tx.hdr_unchanged_of_inDirtyDataSlots hDirtyMem hnd
  have hPk {p q} (h : readPubkey (b.tx.sPreCpi hCpi) p = readPubkey (b.tx.sPreCpi hCpi) q) :
      readPubkey b.tx.sPre p = readPubkey b.tx.sPre q := h
  have hMktDex := mkt_dex_of_req b.tx b.mkt_nonDup b.dex_nonDup hmSome (Nat.le_of_eq hmSz.symm) (hPk hMktDexRaw)
  exact commitTx_tradeOps_stepFacts b.tx
    (iDex := ⟨0, by decide⟩) (iPfl1 := ⟨2, by decide⟩) (iPfl2 := ⟨4, by decide⟩)
    b.dex_nonDup b.pflL_nonDup b.pflS_nonDup (hW b.dex_nonDup hWD) (hW b.pflL_nonDup hWPL)
    (hW b.pflS_nonDup hWPS)
    hdSome ⟨hdOwn, hdSz, hdMag⟩
    hpLSome ⟨hpLOwn, hpLSz, hpLMag⟩
    hpSSome ⟨hpSOwn, hpSSz, hpSMag⟩
    (hHdrU b.dex_nonDup) (hHdrU b.pflL_nonDup) (hHdrU b.pflS_nonDup)
    hD_out hPL_out hPS_out
    (mktSlots := [⟨1, by decide⟩])
    (fun _ hm => by exact List.mem_singleton.mp hm ▸ ⟨b.mkt_nonDup, hW b.mkt_nonDup hWM,
      ⟨mAcct, hmSome, ⟨hmOwn, hmSz, hmMag⟩, hMktDex⟩, hHdrU b.mkt_nonDup, hM_out⟩)
    (dirty := [0, 1, 2, 4])
    (hDirtyMem.weaken (fun _ hx => b.tx.inDirtyDataSlots_sub_inDirtySlots hx))
    (fun i _ hi => by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> (try simp at hi ⊢) <;> omega)
    hInv
/-! ### 6. Op 23 (`handleTradeWithMatcher_pres` & `handleTradeWithMatcher_h2b_im_enforced`) -/
section Op23Matcher
private abbrev fullBundle {c metas signers ix}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :=
  CommitCoverage.fullBundle (progId := progId) hB
private theorem ptr_add {b : UInt64} (o : UInt64) (n : Nat) (ho : o.toNat = n)
    (h : b.toNat + n < 2 ^ 64) : (b + o).toNat = b.toNat + n := by
  rw [toNat_add_eq (by omega), ho]
private theorem fullBundle_slotPtr_ge_accLo {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j ≤ metas.length) :
    ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr j).toNat := by
  have hP := (fullBundle hB progId).validInput.accPtr_toNat
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj)
  unfold TxSlotBundle.slotPtr
  rw [hP]
  omega
private theorem nonDup_of_marker_above {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    {s : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hMark : s.mem ((fullBundle hB progId).slotPtr j) = ABI.nonDupMarker) :
    (fullBundle hB progId).nonDup ⟨j, hj⟩ = true :=
  (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput (fullBundle hB progId).validInput
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj)
    ((hAbv _ (fullBundle_slotPtr_ge_accLo hB progId (Nat.le_of_lt hj))).symm.trans hMark))
private theorem readPubkey_above {s t : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = t.mem x)
    {a : Ptr} (h1 : ACC_MEM_LO.toNat ≤ a.toNat) (h2 : a.toNat + 32 ≤ 2 ^ 64) : readPubkey s a = readPubkey t a :=
  readPubkey_eq_of_memEqRange h2 (fun x ⟨hx, _⟩ => hAbv x (by omega))
theorem checkOwnedMagic_fields {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  svm_symexec h using [@checkOwnedMagic, @checkMagic]
  exact ⟨howned, howned_1, howned_2, hpost⟩
private theorem prep_arith {mktArr reqBuf i : UInt64} (hi : i.toNat < 8) (hRM : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hM : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) :
    (i + 1).toNat = i.toNat + 1 ∧ (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 ∧
      (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 ∧ UInt64.ofNat (i.toNat * 8) = i * 8 ∧
      ∀ p < 8, (mktArr + UInt64.ofNat (p * 8)).toNat = mktArr.toNat + p * 8 := by
  have : STACK_MEM_HI.toNat = 12884901888 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun p hp => ?_⟩ <;> u64_arith
/-- Writability and market-account facts of a canonical slot whose guards ran at a state that
    agrees with `b.sPre` on account memory. -/
private theorem mkt_slot_facts {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n) {j d : Fin n}
    (hNd : b.nonDup j = true) (hNdD : b.nonDup d = true) {s : SvmState}
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hW : s.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (hOwn : accOwner s (b.slotPtr j.val) = readPubkey s b.progIdPtr)
    (hLen : s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = MktOff.size)
    (hMag : s.readU32 (b.slotPtr j.val + ABI.accDataOffset) = MAGIC_MARKET)
    (hDex : readPubkey s (b.dataPtr j.val + Market.dexOff) = readPubkey s (AccountView.keyPtr (b.slotPtr d.val))) :
    metaIsWritable metas (b.key j) = true ∧ ∃ mAcct : ChainAcct, c.accts (b.key j) = some mAcct ∧
      IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = b.key d ∧ SpanValid (b.dataPtr j.val) Market.size := by
  have hInfo := b.slot_info hNd
  have hInfoD := b.slot_info hNdD
  have hPid := b.disj_progId hNd
  have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have e2 := ptr_add (b := b.slotPtr j.val) ABI.accIsWritableOffset 2 rfl (by omega)
  have hD88 : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have e16 := ptr_add (b := b.dataPtr j.val) Market.dexOff 16 rfl (by omega)
  have hK0 := keyPtr_toNat_of_lt (a := b.slotPtr d.val) (by omega)
  obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, hmSv⟩ := b.unpack_owned_magic_slot_of_agree hNd (by decide)
    (fun x hx => hAbv x (Nat.le_trans hInfo.1 hx.1))
    (hOwn.trans ((readPubkey_above hAbv (by omega) (by omega)).trans b.lift_progId)) hLen hMag
  refine ⟨hInfo.2.2.2.2.2.2.2.2.1.mp fun h0 => hW ((hAbv _ (by omega)).trans h0), mAcct, hmSome,
    ⟨hmOwn, hmSz, hmMag⟩, mkt_dex_of_req b hNd hNdD hmSome (Nat.le_of_eq hmSz.symm) ?_, hmSv⟩
  rw [← readPubkey_above hAbv (by omega) (by omega), ← readPubkey_above hAbv (by omega) (by omega)]
  exact hDex
section
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
private theorem checkDistinct_pure {mktArr mid j n : UInt64} {s t : SvmState}
    (h : checkDistinctMarketIdLoop mktArr mid j n s = .ok () t) : t = s := by
  induction j using checkDistinctMarketIdLoop.induct n with
  | case1 j hlt ih =>
    rw [checkDistinctMarketIdLoop, dite_eq_left hlt] at h
    svm_symexec h
    exact ih h
  | case2 j hge =>
    rw [checkDistinctMarketIdLoop, dite_eq_right hge] at h
    exact ((pure_ok_iff _ _ _ _).mp h).2
private theorem step_checkDistinct {β : Type} {r : β} {s t : SvmState} {mktArr mid j n : UInt64}
    {f : Unit → SolanaM β} (run : (checkDistinctMarketIdLoop mktArr mid j n >>= f) s = .ok r t) :
    f () s = .ok r t := by
  obtain ⟨⟨⟩, u, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp run
  rwa [← checkDistinct_pure h1]
private theorem prepMatcherOffersLoop_spec
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx0 : s.readU64 (ctxBuf + 0) = AccountView.keyPtr ((fullBundle hB progId).slotPtr 0))
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    sEnd.stackSp = s.stackSp ∧ sEnd.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, x.toNat < reqBuf.toNat + 32 ∨ mktArr.toNat + 64 ≤ x.toNat → sEnd.mem x = s.mem x) ∧
    afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat) ∧
    (∀ p : Nat, p < i.toNat →
      sEnd.readU64 (mktArr + UInt64.ofNat (p * 8)) = s.readU64 (mktArr + UInt64.ofNat (p * 8))) ∧
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      ∃ hj : 6 + j < metas.length,
        sEnd.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧
        (fullBundle hB progId).nonDup ⟨6 + j, hj⟩ = true ∧
        metaIsWritable metas ((fullBundle hB progId).key ⟨6 + j, hj⟩) = true ∧
        ∃ mAcct : ChainAcct, c.accts ((fullBundle hB progId).key ⟨6 + j, hj⟩) = some mAcct ∧
          IsMktAcct progId mAcct ∧ (mktOf mAcct).dex = (fullBundle hB progId).key ⟨0, by omega⟩ ∧
          SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size) := by
  obtain ⟨n, hn⟩ : ∃ n, 8 - i.toNat = n := ⟨_, rfl⟩
  induction n generalizing i s
  all_goals by_cases hgo : i < MAX_LEGS ∧ i < k
  · have := UInt64.lt_iff_toNat_lt.mp hgo.1
    change i.toNat < 8 at this
    omega
  rotate_left
  · rename_i n ih
    obtain ⟨hi8, hik⟩ := hgo
    have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
    have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
    have hjLt : 6 + i.toNat < metas.length := by omega
    obtain ⟨hI1, hMkt, hR, hOf, hP⟩ := prep_arith hiNat hReqMkt hMktHi
    rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_symexec +split hOk using [@isNonDupAcc, @checkOwnedMagic, @checkMagic, step_checkDistinct]
    simp only [hCtx0, hCtx1, hCtx3, hCtx4] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hkey howned
    have hW : memEqOutside s₉.mem s.mem
        (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32 + i * 48) 48 x) := by
      svm_frame_close
    have hC (off : UInt64) (h : off.toNat + 8 ≤ 56) : s₉.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
      have : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      svm_frame_close
    have hS : s₉.readU64 (mktArr + i * 8) = (fullBundle hB progId).slotPtr (6 + i.toNat) := by svm_frame_close
    have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
      (hW x fun h => by
        simp only [inSpan, UInt64.reduceToNat] at h
        omega).trans (hAbv x hx)
    have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
    obtain ⟨hGe6, hNW6, -⟩ := (fullBundle hB progId).slot_info hNd
    dsimp only at hGe6 hNW6
    obtain ⟨hWrt, mAcct, hmSome, hmIs, hDex, hmSv⟩ := mkt_slot_facts (fullBundle hB progId)
      (j := ⟨6 + i.toNat, hjLt⟩) (d := ⟨0, by omega⟩) hNd hNd0 hAbv hrequireWritable howned howned_1 howned_2 hkey
    have hNxt : nxt = (fullBundle hB progId).slotPtr (6 + (i + 1).toNat) := by
      have e80 := ptr_add (b := (fullBundle hB progId).slotPtr (6 + i.toNat)) ABI.accDataLenOffset 80 rfl (by omega)
      have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
      have h2 := ((nextCursor_ok_iff _ _ _ _).mp ((fullBundle hB progId).nextCursor_at hjLt)).2
      rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1]
      rw [show s₉.readU8 _ = _ from hAbv9 _ (by omega),
        readU64_eq_of_memEqRange (s2 := (fullBundle hB progId).sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
      rfl
    subst hNxt
    obtain ⟨hEndSp, hEndHdl, hEndOut, hAfterMkts, hEndPrevM, hEndMkts⟩ :=
      ih (i := i + 1) (by omega) hAbv9 ((hC 0 (by decide)).trans hCtx0) ((hC 8 (by decide)).trans hCtx1)
        ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
        hNd0 hOk (by omega)
    subst hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨hEndSp, hEndHdl, fun x hx => (hEndOut x hx).trans (hW x fun h => by
        simp only [inSpan, UInt64.reduceToNat] at h
        omega), hAfterMkts, fun p hp => ?_, fun j hj1 hj2 => ?_⟩
    · have := hP p (by omega)
      exact (hEndPrevM p (by omega)).trans (by svm_frame_close)
    · by_cases hji : j = i.toNat
      · subst hji
        exact ⟨hjLt, (hEndPrevM i.toNat (by omega)).trans (by rw [hOf, hS]), hNd, hWrt,
          mAcct, hmSome, hmIs, hDex, hmSv⟩
      · exact hEndMkts j (by omega) hj2
  all_goals
    rw [prepMatcherOffersLoop] at hOk
    have hEnd : afterMkts = (fullBundle hB progId).slotPtr (6 + i.toNat) ∧ sEnd = s := by
      by_cases hi8 : i < MAX_LEGS
      · rw [dite_eq_left hi8] at hOk
        have hik : ¬ i < k := fun h => hgo ⟨hi8, h⟩
        svm_symexec hOk
        exact ⟨hret, hpost⟩
      · rw [dite_eq_right hi8] at hOk
        exact (pure_ok_iff _ _ _ _).mp hOk
    obtain ⟨rfl, rfl⟩ := hEnd
    have h8 : MAX_LEGS.toNat = 8 := rfl
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, h8] at hgo
    have hik : i.toNat = k.toNat := by omega
    exact ⟨rfl, rfl, fun _ _ => rfl, by rw [hik], fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
end
private theorem packedLen_shr8 (len tag : UInt64) (hL : len.toNat < 2 ^ 56) (hT : tag.toNat < 2 ^ 8) :
    (((len <<< 8) ||| tag) >>> 8) = len := by
  have h0 : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by
    simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow]
    omega)
  have h1 : (len <<< 8) >>> 8 = len := UInt64.toNat_inj.mp (by
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.reduceToNat, Nat.reduceMod,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega)
  rw [UInt64.shiftRight_or, h0, h1, UInt64.or_zero]
/-- The runtime write windows of one CPI info avoid the stack byte `x`. -/
private def InfoAvoids (x : Ptr) (info : CpiAccountInfo) : Prop :=
  ¬ (x - info.lamportsPtr < 8) ∧ (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
    ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧ ¬ (x - (info.lamportsPtr + 8) < 8) ∧
    ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE))
/-- An account above the stack with room for its data and the realloc margin. -/
private def AccFits (s : SvmState) (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (Harness.readAccDataLen s a).toNat + 10240 < 2 ^ 64
private theorem infoAvoids_of_write {ip a x : Ptr} {s0 st st' sN : SvmState}
    (hI : CPI.writeAccountInfo ip a st = .ok () st')
    (hEq : ∀ y, inSpanNat ip 56 y → sN.mem y = st'.mem y)
    (hBound : ip.toNat + 56 ≤ STACK_MEM_HI.toNat) (hx : x.toNat < ACC_MEM_LO.toNat) (hip : ip.toNat + 24 ≤ x.toNat)
    (ha : AccFits s0 a) (hLen : st.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset)) :
    ∀ info ∈ decodeCpiInfos sN.mem ip 1, InfoAvoids x info := by
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [decodeCpiInfos_congr ip 1 (by omega) hEq, (CpiFrame.writeAccountInfo hBound hI).1]
  simp only [List.mem_singleton, forall_eq, InfoAvoids, AccountView.ownerPtr, AccountView.dataPtr,
    Harness.readAccDataLen, hLen, show ABI.accLamportsOffset = 72 from rfl]
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  unfold AccFits Harness.readAccDataLen at ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> u64_arith
/-- A successful CPI whose instruction data starts with byte `2` cannot target SPL Token. -/
private theorem spl_free_of_cpi {sP s' : SvmState} {buf ip n pk mp req len : UInt64}
    {hCpi : VerifyCpiHandler} {progId : Pubkey} (hPol : CpiPolicyAgave progId hCpi) (hHdl : s'.cpiHandler = hCpi)
    (hcpi : sysInvokeSignedC buf ip n 0 0 sP = .ok 0 s')
    (hdr : DispatchAuto.CpiInstructionHeader sP buf pk mp n req len)
    (hReq : sP.mem req = 2) (hLen : 1 ≤ len.toNat) :
    readPubkey sP pk ≠ splTokenProgId := by
  intro hSpl
  let inv := decodeCpiInvocation sP.mem buf ip n 0 0 sP.callerProgramId sP.txDataAllocated
  have hInv : isSplTokenV1Inv sP.mem inv := (isSplTokenV1Inv_iff_readPubkey sP inv).mpr
    ((congrArg (readPubkey sP) ((memReadU64_eq_readU64 _ _).trans hdr.program)).trans hSpl)
  obtain ⟨_, _, _, proposed, hCall, -, hH, -⟩ := sysInvokeSignedC_ok0_elim buf ip n 0 0 sP s' hcpi
  have hDef := hPol.1 sP.mem inv (Or.inl hInv)
  rw [← hHdl, hH, hCall] at hDef
  obtain ⟨hw0, hw1, hw2, hw3⟩ := hInv
  have hDataPtr : inv.dataPtr = req := (memReadU64_eq_readU64 _ _).trans hdr.data
  have hLenGe1 : ¬ (inv.dataLen < 1) := by
    rw [show inv.dataLen = len from (memReadU64_eq_readU64 _ _).trans hdr.length, UInt64.lt_iff_toNat_lt]
    simp only [UInt64.reduceToNat]
    omega
  unfold defaultCpiHandler at hDef
  simp (config := { decide := true }) only [hw0, hw1, hw2, hw3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
    CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, hLenGe1, hDataPtr, hReq, Prod.mk.injEq, false_and, ↓reduceIte] at hDef
private theorem mem_decodeCpiInfos_succ {m : UInt64 → UInt8} {p : Ptr} {k : Nat} {info : CpiAccountInfo}
    (h : info ∈ decodeCpiInfos m p (k + 1)) :
    info ∈ decodeCpiInfos m p 1 ∨ info ∈ decodeCpiInfos m (p + 56) k := by
  simpa only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] using h
/-- Stack preservation `[s.stackSp .. ACC_MEM_LO)` and SPL-freedom of the matcher callee for
    `callExternalSigned` with one writable account or three accounts. -/
private theorem callExt_stack_spl {req len n : UInt64} {prog a0 a1 a2 : AccountView}
    {hCpi : VerifyCpiHandler} {progId : Pubkey} {s s' : SvmState}
    (hn : n = 1 ∨ n = 3 ∧ AccFits s a1 ∧ AccFits s a2) (h0 : AccFits s a0)
    (hProg : ACC_MEM_LO.toNat ≤ prog.toNat ∧ prog.toNat + 88 < 2 ^ 64)
    (hPol : CpiPolicyAgave progId hCpi) (hHdl : s'.cpiHandler = hCpi)
    (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqLo : s.stackSp.toNat ≤ req.toNat) (hReqHi : req.toNat < ACC_MEM_LO.toNat)
    (hReq : s.mem req = 2) (hLen : 1 ≤ len.toNat)
    (h : callExternalSigned prog ⟨req, len⟩ n a0 1 a1 0 a2 0 s = .ok () s') :
    (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) ∧
      readPubkey s prog.keyPtr ≠ splTokenProgId := by
  have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
  have ⟨ha0, _⟩ := h0
  unfold callExternalSigned at h
  rcases hn with rfl | ⟨rfl, h1, h2⟩
  · svm_symexec h
    subst hreq_1
    have e88 : (buf + 88).toNat = buf.toNat + 88 := ptr_add 88 88 rfl (by omega)
    refine ⟨fun x hxLo hxHi => ?_, ?_⟩
    · rw [sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ _ _ _ hcpi x fun info hIn _ =>
        (fun hA => ⟨hA.1, Or.inr hA.2⟩) (infoAvoids_of_write hwriteAccountInfo (fun y hy => by svm_frame_close)
          (by omega) hxHi (by omega) h0 (by svm_frame_close) info hIn)]
      svm_frame_close
    · have hK : readPubkey s₄ prog.keyPtr = readPubkey s prog.keyPtr := by svm_frame_close
      rw [← hK]
      have hR : s₄.readU8 req = s.readU8 req := by svm_frame_close
      exact spl_free_of_cpi hPol hHdl hcpi hwriteInstruction_1 (hR.trans hReq) hLen
  · have ⟨_, _⟩ := h1
    have ⟨_, _⟩ := h2
    svm_symexec h
    subst hreq_1
    have e88 : (buf + 88).toNat = buf.toNat + 88 := ptr_add 88 88 rfl (by omega)
    have e144 : (buf + 88 + 56).toNat = buf.toNat + 144 := by rw [ptr_add 56 56 rfl (by omega), e88]
    have e200 : (buf + 88 + 112).toNat = buf.toNat + 200 := by rw [ptr_add 112 112 rfl (by omega), e88]
    refine ⟨fun x hxLo hxHi => ?_, ?_⟩
    · have hA (info : CpiAccountInfo) (hIn : info ∈ decodeCpiInfos s₈.mem (buf + 88) 3) : InfoAvoids x info := by
        rcases mem_decodeCpiInfos_succ hIn with hI | hI
        · exact infoAvoids_of_write hwriteAccountInfo (fun y hy => by svm_frame_close) (by omega) hxHi (by omega)
            h0 (by svm_frame_close) info hI
        rcases mem_decodeCpiInfos_succ hI with hI | hI
        · exact infoAvoids_of_write hwriteAccountInfo_1 (fun y hy => by svm_frame_close) (by omega) hxHi (by omega)
            h1 (by svm_frame_close) info hI
        rw [UInt64.add_assoc (buf + 88) 56 56] at hI
        exact infoAvoids_of_write hwriteAccountInfo_2 (fun y hy => by svm_frame_close) (by omega) hxHi (by omega)
          h2 (by svm_frame_close) info hI
      rw [sysInvokeSignedC_preserves_foreign_account_data _ _ _ _ _ _ _ _ hcpi x fun info hIn _ =>
        (fun hA => ⟨hA.1, Or.inr hA.2⟩) (hA info hIn)]
      svm_frame_close
    · have hK : readPubkey s₈ prog.keyPtr = readPubkey s prog.keyPtr := by svm_frame_close
      rw [← hK]
      have hR : s₈.readU8 req = s.readU8 req := by svm_frame_close
      exact spl_free_of_cpi hPol hHdl hcpi hwriteInstruction_1 (hR.trans hReq) hLen
/-- CPI frame + stack preservation `[sBefore.stackSp .. ACC_MEM_LO)` + vault isolation
    for Op 23 (`cpiCallMatcher`), covering both `n ≥ 7 + k` (`nInfos = 3`) and `< 7 + k` (`nInfos = 1`). -/
private theorem cpiCallMatcher_frame {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {α : Type} {jp : Unit → SolanaM α} {r : α}
    {k reqBuf : UInt64} {hCpi : VerifyCpiHandler} {sBefore sEnd : SvmState}
    (hk1 : 1 ≤ k.toNat) (hk8 : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hPol : CpiPolicyAgave progId hCpi) (hCpiHdl : sBefore.cpiHandler = hCpi)
    (hSpLo : 257 ≤ sBefore.stackSp.toNat) (hSpHi : sBefore.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqGe : sBefore.stackSp.toNat ≤ reqBuf.toNat) (hReqLt : reqBuf.toNat < ACC_MEM_LO.toNat)
    (hReqOp : sBefore.mem reqBuf = 2)
    (hPre : MemStackOr (fullBundle hB progId).sPre sBefore ((fullBundle hB progId).inDirtySlots []))
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hNd4 : (fullBundle hB progId).nonDup ⟨4, by omega⟩ = true)
    (hNd5 : (fullBundle hB progId).nonDup ⟨5, by omega⟩ = true)
    (hBr : (if UInt64.ofNat metas.length ≥ 7 + k then
        isNonDupAcc ((fullBundle hB progId).slotPtr (6 + k.toNat)) >>= fun l =>
          SolanaM.require l PErr.aliasedAccounts >>= fun _ =>
          cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
            ((fullBundle hB progId).slotPtr (6 + k.toNat)) ((fullBundle hB progId).slotPtr 3) reqBuf
            (((32 + k * 48) <<< 8) ||| 3) >>= jp
      else
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 reqBuf (((32 + k * 48) <<< 8) ||| 1) >>= jp) sBefore = .ok r sEnd) :
    ∃ sAfter, jp () sAfter = .ok r sEnd ∧
    ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
        extra ((fullBundle hB progId).slotPtr 3) reqBuf (((32 + k * 48) <<< 8) ||| 3) sBefore = .ok () sAfter) ∨
      cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
        0 0 reqBuf (((32 + k * 48) <<< 8) ||| 1) sBefore = .ok () sAfter) ∧
    sAfter.stackSp = sBefore.stackSp - 256 ∧
    MemStackOr (fullBundle hB progId).sPre sAfter ((fullBundle hB progId).inDirtySlots [5]) ∧
    (∀ x : UInt64, sBefore.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat →
      sAfter.mem x = sBefore.mem x) ∧
    (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId := by
  let bFull := fullBundle hB progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = bFull.sPre.mem x :=
    fun x hx => hPre x (by rintro (hStk | ⟨j, hjM, _, _⟩) <;> first | omega | cases hjM)
  have hPre0 : MemStackOr bFull.sPre sBefore (fun _ => False) := hPre.weaken fun _ ⟨_, hj, _⟩ => by cases hj
  have hHdr {j : Fin metas.length} (hnd : bFull.nonDup j = true) :=
    bFull.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (hPre0.weaken fun _ => False.elim) hnd
  have hFits (j : Fin metas.length) (hnd : bFull.nonDup j = true) : AccFits sBefore (bFull.slotPtr j.val) := by
    have := bFull.slot_info hnd
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    refine ⟨this.1, ?_⟩
    rw [readAccDataLen_of_dataFrame (dirty := []) (hPre0.weaken fun _ => False.elim) hnd]
    omega
  have h4 := bFull.slot_info hNd4
  have hKey4 := (bFull.slot_hdr_info_of_unchanged hNd4 (hHdr hNd4)).1
  have hLen {tag : UInt64} (hT : tag.toNat < 2 ^ 8) : 1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
    have h32k : (32 + k * 48).toNat = 32 + k.toNat * 48 := by u64_arith
    rw [packedLen_shr8 _ _ (by omega) hT]
    omega
  by_cases hHasExtra : UInt64.ofNat metas.length ≥ 7 + k
  · simp only [hHasExtra, ↓reduceIte, ← bind_assoc] at hBr
    obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBr
    svm_symexec hBr using [@isNonDupAcc]
    have h6k : 6 + k.toNat < metas.length := by
      have := hB.1
      u64_arith
    have hNdExtraT := nonDup_of_marker_above hB progId h6k hAbv hreq
    refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
    have hFrame := bFull.callExternalSigned3_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      (i1 := ⟨6 + k.toNat, h6k⟩) (w1 := 0) (i2 := ⟨3, by omega⟩) (w2 := 0)
      hNd5 hNdExtraT hNd3 hPre (hHdr hNd5) (hHdr hNdExtraT) (hHdr hNd3) hSpLo hSpHi hBr
    have ⟨hStackPres, hNotSpl⟩ := callExt_stack_spl (Or.inr ⟨rfl, hFits _ hNdExtraT, hFits _ hNd3⟩)
      (hFits _ hNd5) ⟨h4.1, by omega⟩ hPol (hFrame.2.2.1.trans hCpiHdl) hSpLo hSpHi hReqGe hReqLt hReqOp
      (hLen (by decide)) hBr
    simp only [show ((1 : UInt8) != 0) = true by decide,
      show ((0 : UInt8) != 0) = false by decide, ↓reduceIte, Bool.false_eq_true,
      List.append_nil] at hFrame
    exact ⟨hFrame.1, hFrame.2.2.2.2.2.1, hStackPres, fun h => hNotSpl (hKey4.trans h)⟩
  · simp only [hHasExtra, ↓reduceIte] at hBr
    obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBr
    refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
    rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
    have hFrame := bFull.callExternalSigned1_bundle_preserves_other_slots (i0 := ⟨5, by omega⟩) (w0 := 1)
      hNd5 hPre (hHdr hNd5) hSpLo hSpHi hBr
    have ⟨hStackPres, hNotSpl⟩ := callExt_stack_spl (a1 := 0) (a2 := 0) (Or.inl rfl) (hFits _ hNd5)
      ⟨h4.1, by omega⟩ hPol (hFrame.2.2.1.trans hCpiHdl) hSpLo hSpHi hReqGe hReqLt hReqOp (hLen (by decide)) hBr
    simp only [show ((1 : UInt8) != 0) = true by decide, ↓reduceIte] at hFrame
    exact ⟨hFrame.1, hFrame.2.2.2.2.2.1, hStackPres, fun h => hNotSpl (hKey4.trans h)⟩
/-- H2b per-opening-leg IM enforcement trace across `settleMatcherOffersLoop`:
    extends `TypedTradeAndLiqSpecs.MatcherSettlement` with BOTH mode 4 (`NettedOpenImEnforced`)
    and mode 0 (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    checked at intermediate exit `corePost` BEFORE entering the next leg `(i + 1)`. -/
inductive MatcherSettlementIm (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlementIm dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedOpenImEnforced market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) →
      MatcherSettlementIm dex taker lp ctx (i + 1) corePost post →
      MatcherSettlementIm dex taker lp ctx i s post
theorem MatcherSettlementIm.toMatcherSettlement {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : MatcherSettlementIm dex taker lp ctx i s post) :
    Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement dex taker lp ctx i s post := by
  induction h with
  | done hDone => exact .done hDone
  | leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ ih =>
    exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (hCore.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) ih
/-- Dirty account data lies above the stack. -/
private theorem inDirtyData_ge {c metas signers ix progId n} {b : TxSlotBundle c metas signers ix progId n}
    {dirty : List Nat} {x : UInt64} (h : b.inDirtyDataSlots dirty x) : ACC_MEM_LO.toNat ≤ x.toNat := by
  obtain ⟨i, -, hnd, hx⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
  have := (b.slot_info hnd).1
  unfold inSlotFull inSpanNat at hx
  omega
private theorem readU8_writeU64_low (s : SvmState) (a : UInt64) (v : UInt8) :
    (s.writeU64 a v.toUInt64).readU8 a = v := by
  simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU8,
    UInt64.add_assoc]
/-- A clean non-dup slot's data bytes survive a frame confined below `bound` or to dirty data. -/
private theorem mem_eq_of_clean_data {c metas signers ix progId n}
    (b : TxSlotBundle c metas signers ix progId n) {bound : Nat} {s s' : SvmState} {dirty : List Nat}
    (hBound : bound ≤ ACC_MEM_LO.toNat) (hMem : MemBelowBoundOr bound s s' (b.inDirtyDataSlots dirty))
    {i : Fin n} (hi : b.nonDup i = true) (hClean : i.val ∉ dirty) {sz : Nat}
    (hsz : sz ≤ (b.acct i).data.size) {x : UInt64} (hx : inSpanNat (b.dataPtr i.val) sz x) :
    s'.mem x = s.mem x := by
  have hI := (b.slot_info hi).1
  have hDi : (b.dataPtr i.val).toNat = _ := dataPtr_noWrap (header_end_lt hi)
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  unfold inSpanNat at hx
  refine hMem x fun h => h.elim (fun hLo => by omega) fun ⟨j, hjM, hj, hxj⟩ => ?_
  have hDisj := TxCommitFrame.slotDisjoint (fun (h : i = j) => hClean (h ▸ hjM)) hi hj
  have hDj : (b.dataPtr j.val).toNat = _ := dataPtr_noWrap (header_end_lt hj)
  unfold TxCommitFrame.SlotDisjoint at hDisj
  unfold inSpanNat at hxj
  omega
section MatcherSettlement
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

private theorem settleMatcherOffersLoop_spec_full
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hNd0 : (fullBundle hB progId).nonDup ⟨0, by omega⟩ = true)
    (hNd1 : (fullBundle hB progId).nonDup ⟨1, by omega⟩ = true)
    (hNd3 : (fullBundle hB progId).nonDup ⟨3, by omega⟩ = true)
    (hSz0 : Dex.size.toNat ≤ ((fullBundle hB progId).acct ⟨0, by omega⟩).data.size)
    (hSz1 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨1, by omega⟩).data.size)
    (hSz3 : PflOff.size.toNat ≤ ((fullBundle hB progId).acct ⟨3, by omega⟩).data.size)
    (hSv0 : SpanValid ((fullBundle hB progId).dataPtr 0) Dex.size)
    (hSv1 : SpanValid ((fullBundle hB progId).dataPtr 1) PflOff.size)
    (hSv3 : SpanValid ((fullBundle hB progId).dataPtr 3) PflOff.size)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → (fullBundle hB progId).nonDup ⟨6 + j, by omega⟩ = true ∧
        Market.size.toNat ≤ ((fullBundle hB progId).acct ⟨6 + j, by omega⟩).data.size ∧
        SpanValid ((fullBundle hB progId).dataPtr (6 + j)) Market.size)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) ctxBuf i s = .ok () sEnd) :
    DexPres (Dex.read s ((fullBundle hB progId).dataPtr 0)) (Dex.read sEnd ((fullBundle hB progId).dataPtr 0)) ∧
    PflPres s sEnd ((fullBundle hB progId).dataPtr 1) ∧
    PflPres s sEnd ((fullBundle hB progId).dataPtr 3) ∧
    (∀ j : Nat, j < k.toNat →
      MktPres (Market.read s ((fullBundle hB progId).dataPtr (6 + j)))
        (Market.read sEnd ((fullBundle hB progId).dataPtr (6 + j)))) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd
      ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
    MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) ctxBuf i s sEnd := by
  let b := fullBundle hB progId
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    pgets hOk
    rw [hCtx3] at hOk
    by_cases hik : i < k
    · rw [ite_eq_left hik] at hOk
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      obtain ⟨hNdM, hSzM, hSvM⟩ := hMkt i.toNat hikNat
      have hMktSlotI := hRd i.toNat (Nat.le_refl _) hikNat
      have hiMul8 : i * 8 = UInt64.ofNat (i.toNat * 8) := UInt64.toNat_inj.mp (by
        simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow])
      pgets hOk
      rw [hCtx1, hCtx4, hiMul8, hMktSlotI] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      pbind' hOk quote s11 hVal
      obtain ⟨price, qty⟩ := quote
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      dsimp only at hOk
      have fit : argsBuf.toNat + 32 < 2 ^ 64 := by omega
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 : s₅.stackSp.toNat = s.stackSp.toNat := by
        exact Nat.le_antisymm hstack.2 (by simpa only [Nat.sub_zero] using hstack.1)
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        have low : s₂.readU8 (argsBuf + 8) = mode := by rw [hs₂, readU8_writeU64_low]
        rw [show TradeArgs.modeOff = 8 from rfl, ← low]
        svm_frame_close
      have dj {i j : Fin metas.length} (h : i.val ≠ j.val) := b.lift_disj_data (Fin.ne_of_val_ne h)
      have qfBase : QuadFrame (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) (b.dataPtr 1) (b.dataPtr 3) :=
        ⟨⟨hSv0, hSvM, hSv1, dj (by simp +arith) hNd0 hNdM hSz0 hSzM, dj (by simp) hNd0 hNd1 hSz0 hSz1,
          dj (by simp +arith) hNdM hNd1 hSzM hSz1⟩, ⟨hSv0, hSvM, hSv3, dj (by simp +arith) hNd0 hNdM hSz0 hSzM,
          dj (by simp) hNd0 hNd3 hSz0 hSz3, dj (by simp +arith) hNdM hNd3 hSzM hSz3⟩, dj (by simp) hNd1 hNd3 hSz1 hSz3⟩
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      have hRoom16 : StackRoom s₅ 3368 := ⟨by omega, by omega⟩
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hInDirty := quadWall_inDirtyDataSlots b (dirty := [0, 6 + i.toNat, 1, 3])
        hNd0 hNdM hNd1 hNd3 hSz0 hSzM hSz1 hSz3 (by simp) (by simp) (by simp) (by simp)
      let side : Side := if s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0 then .long else .short
      let fL := side.portfolio (b.dataPtr 1) (b.dataPtr 3)
      let fS := side.other (b.dataPtr 1) (b.dataPtr 3)
      let core := if mode == 4 then tradeNettedCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf
        else tradeCore (b.dataPtr 0) (b.dataPtr (6 + i.toNat)) fL fS argsBuf
      have joined : (core >>= fun _ =>
          settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf (i + 1)) s₅ =
          .ok () sEnd := by
        by_cases netted : (mode == 4) = true <;>
          simpa only [core, fL, fS, side, netted, Bool.false_eq_true, ↓reduceIte,
            Side.other, Side.portfolio_ite] using! hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp joined
      obtain ⟨q, coreCase⟩ := tradeDispatch_spec side qfBase hRoom16 run
      have hDP := hQuad16.1 ▸ q.dex
      have hMP := hQuad16.2.1 ▸ q.mkt
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          ((q.mem.mono_bound (by omega)).weaken (Nat.le_refl _) hInDirty)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hOff : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hpo := u64_add_toNat_noWrap (a := p) (b := UInt64.ofNat off) (by omega)
        refine readU64_eq_of_mem_agree (by omega) fun x hx => hTotMem x fun h => ?_
        unfold inSpanNat at hx
        exact h.elim (fun _ => by omega) fun hD => absurd (inDirtyData_ge hD) (by omega)
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hImRec⟩ :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.st.1) (Nat.le_trans q.st.2 (by omega))
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) hNd0 hNd1 hNd3 hSz0 hSz1 hSz3
          hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
          hOk
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·) := by
        simp [hikNat]
      refine ⟨hDP.trans hDRec, (hQuad16.2.2.2.2.2.2.1.trans q.pl).trans hP1Rec,
        (hQuad16.2.2.2.2.2.2.2.trans q.ps).trans hP3Rec, fun j hj1 => ?_,
        (hTotMem.weaken (Nat.le_refl _) fun _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hStepSub hm, hn, hin⟩).trans_same hMemRec,
        .leg (corePre := s₅) (market := b.dataPtr (6 + i.toNat)) (args := argsBuf)
          (mode := mode) (long := fL) (short := fS)
          hiNat (hCtx3 ▸ hik) hVal hP1 hP2 hQ1 hQ2 hL1 hL2 ?_ hImRec⟩
      · by_cases hji : j = i.toNat
        · subst hji
          exact hMP.trans (hMRec _ hj1)
        · obtain ⟨hNdJ, hSzJ, hSvJ⟩ := hMkt j hj1
          rw [← Market.read_eq_of_mem_agree hSvJ fun x hx =>
            (mem_eq_of_clean_data b (by omega) hTotMem hNdJ (by simp +arith [hji]) hSzJ hx).symm]
          exact hMRec j hj1
      · exact coreCase.imp id fun ⟨hm, hr, hi⟩ => ⟨hm, hr, fun e => hi (hMode16.trans e)⟩
    · rw [ite_eq_right hik] at hOk
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => MktPres.refl _,
        MemBelowBoundOr.refl _ _ _, .done (Or.inr (hCtx3 ▸
          UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun hn => hik (UInt64.lt_iff_toNat_lt.mpr hn))))⟩
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    refine ⟨DexPres.refl _, PflPres.refl _ _, PflPres.refl _ _, fun _ _ => MktPres.refl _,
      MemBelowBoundOr.refl _ _ _, .done (Or.inl (Nat.le_of_not_gt fun hn =>
        hi8 (UInt64.lt_iff_toNat_lt.mpr hn)))⟩
end MatcherSettlement

/-- A non-dup header outside the fully dirty `cpi` slots survives a frame on those slots plus dirty data. -/
private theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c metas signers ix progId k} (b : TxSlotBundle c metas signers ix progId k) {s1 s2 : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr s1 s2 (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    {i : Fin k} (hi : b.nonDup i = true) (hCpi : i.val ∉ cpi) : AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (FrameAuto.slot_spanValid (slot_base_span (by
    simp [slotSize]
    omega)) hi)
  rintro x hx hW
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hWidth : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rcases hW with ⟨j, hjm, hj, hFull⟩ | ⟨j, _, hj, hData⟩
  · have hSlots := TxCommitFrame.slotDisjoint (fun (h : i = j) => hCpi (h ▸ hjm)) hi hj
    unfold TxCommitFrame.SlotDisjoint at hSlots
    unfold inSlotFull inSpanNat at hFull
    omega
  · have hDataPtr := dataPtr_noWrap (header_end_lt hj)
    change (b.dataPtr j.val).toNat = _ at hDataPtr
    unfold inSpanNat at hData
    by_cases hEq : i = j
    · subst j
      omega
    · have hSlots := TxCommitFrame.slotDisjoint hEq hi hj
      unfold TxCommitFrame.SlotDisjoint at hSlots
      omega
/-- Op 23 request/context buffer setup: geometry, stack-only frame and readbacks before the prep loop. -/
private theorem op23_setup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 0) = a0 ∧ u.readU64 (ctxBuf + 8) = a1 ∧
      u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    rw [hSp] at h1
    omega
/-- Op 23 post-CPI header check and fresh context/args setup before `settleMatcherOffersLoop`. -/
private theorem op23_tail {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  have m : MemBelowBoundOr (ctxBuf.toNat + 40) s s₁₃ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, m, ?_, ?_, ?_⟩
  all_goals svm_frame_close
/-- Shared decomposition of compiled `handleTradeWithMatcher` under `AgaveTxBounds` + `CpiPolicyAgave`:
    drives both `handleTradeWithMatcher_pres` (`StepFacts`) and `handleTradeWithMatcher_h2b_im_enforced`! -/
private theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState)
      (_hM7 : 7 ≤ metas.length),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      (∀ w : TypedWorld, w.progId = progId → w.Inv c → StepFacts w (.live .trade) c (commitTx c metas signers sPost)) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      (fullBundle hB progId).specs (UInt64.ofNat ix.size) := (fullBundle hB progId).validInputWithCpi hCpi
  have hSpLen : (fullBundle hB progId).specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  rw [valid.parseIxOnly_valid] at hparse
  cases hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  rw [valid.nextCursor_at (by omega)] at hcursor
  cases hcursor
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by
    have hB1 := hB.1
    have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
    simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
    omega
  let dexSlot : Fin metas.length := ⟨0, by omega⟩
  let takerSlot : Fin metas.length := ⟨1, by omega⟩
  let lpSlot : Fin metas.length := ⟨3, by omega⟩
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  have hNd0 : (fullBundle hB progId).nonDup dexSlot = true := nonDup_of_marker_above hB progId _ (fun _ _ => rfl) h_nd_0
  have hNd1 : (fullBundle hB progId).nonDup takerSlot = true :=
    nonDup_of_marker_above hB progId _ (fun _ _ => rfl) h_nd_1
  have hNd3 : (fullBundle hB progId).nonDup lpSlot = true := nonDup_of_marker_above hB progId _ (fun _ _ => rfl) h_nd_3
  have hNd4 : (fullBundle hB progId).nonDup programSlot = true :=
    nonDup_of_marker_above hB progId _ (fun _ _ => rfl) h_nd_4
  have hNd5 : (fullBundle hB progId).nonDup contextSlot = true :=
    nonDup_of_marker_above hB progId _ (fun _ _ => rfl) h_nd_5
  have hWD_w := ((fullBundle hB progId).slot_info hNd0).2.2.2.2.2.2.2.2.1.mp hrequireWritable
  have hW1_w := ((fullBundle hB progId).slot_info hNd1).2.2.2.2.2.2.2.2.1.mp hrequireWritable_1
  have hW3_w := ((fullBundle hB progId).slot_info hNd3).2.2.2.2.2.2.2.2.1.mp hrequireWritable_2
  have hW5_w := ((fullBundle hB progId).slot_info hNd5).2.2.2.2.2.2.2.2.1.mp hrequireWritable_3
  have hPid := (fullBundle hB progId).lift_progId
  obtain ⟨dAcct, hdSome, hdOwn, hdSz, hdMag, hdSv⟩ :=
    (fullBundle hB progId).unpack_owned_magic_slot hNd0 (by decide) (howned.trans hPid) howned_1 howned_2
  obtain ⟨p1Acct, hp1Some, hp1Own, hp1Sz, hp1Mag, hp1Sv⟩ :=
    (fullBundle hB progId).unpack_owned_magic_slot hNd1 (by decide) (howned_3.trans hPid) howned_1_1 howned_2_1
  obtain ⟨p2Acct, hp2Some, hp2Own, hp2Sz, hp2Mag, hp2Sv⟩ :=
    (fullBundle hB progId).unpack_owned_magic_slot hNd3 (by decide) (howned_4.trans hPid) howned_1_2 howned_2_2
  have hSzOf {i : Fin metas.length} {a : ChainAcct} {n : Nat} (hS : c.accts ((fullBundle hB progId).key i) = some a)
      (hn : a.data.size = n) : n ≤ ((fullBundle hB progId).acct i).data.size := by
    simp [TxSlotBundle.acct, Chain.acctOrEmpty, hS, hn]
  have hSz0 := hSzOf hdSome hdSz
  have hSz1 := hSzOf hp1Some hp1Sz
  have hSz3 := hSzOf hp2Some hp2Sz
  have hProg4Ne : (fullBundle hB progId).key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 (((fullBundle hB progId).lift_read_keyPtr hNd4).trans (hEq.trans hPid.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := (fullBundle hB progId).slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ ((fullBundle hB progId).acct contextSlot).data.size := by
    have hLe : 16 + k8.toUInt64 * 16 ≤
        (fullBundle hB progId).sPre.readU64 ((fullBundle hB progId).slotPtr 5 + ABI.accDataLenOffset) := hreq_6
    rw [hI5.2.2.2.2.1, UInt64.le_iff_toNat_le] at hLe
    simp only [UInt64.toNat_ofNat', UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow] at hLe
    omega
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts ((fullBundle hB progId).key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = (fullBundle hB progId).key programSlot := by
    have h : (fullBundle hB progId).acct contextSlot = mcAcct := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hMcSome]
    rw [← h, ← hI5.2.2.1, ← (fullBundle hB progId).lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  -- Middle: clock, request/context buffers, `prepMatcherOffersLoop_spec`, `cpiCallMatcher_frame`.
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC0, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup (h := hRun) rfl
  have hBefAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sBefore.mem x = (fullBundle hB progId).sPre.mem x := fun x hx =>
    hBefMem x (not_or_intro (by omega) id)
  pbind' hBody afterMkts sPrepCpi hPrep
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, _, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi hBefAbv hBefC0 hBefC1 hBefC3 hBefC4 hBefC5 hNd0 hPrep
  have hPSp : sPrepCpi.stackSp.toNat = (ctxBuf).toNat := by rw [hPrepSp, hBefSp]
  have hPrepMem : MemStackOr (fullBundle hB progId).sPre sPrepCpi ((fullBundle hB progId).inDirtySlots []) :=
    fun x hx => (hPrepOut x (Or.inr (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ :=
    cpiCallMatcher_frame hB hk1Nat hk8Nat hMLen hPol (hPrepHdl.trans hBefHdl)
      (by omega) (by omega) (by omega) (by omega) hPrepReq hPrepMem hNd3 hNd4 hNd5 hBody
  have hAfterSp : afterCpi.stackSp = ctxBuf - 256 := by rw [hCpiSp', hPrepSp, hBefSp]
  -- Tail: header validation, fresh context/args setup, settlement loop, frame lifting to `sPre`.
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hAfterSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hCtx40Hi : ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  have hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5]) :=
    (hAfterMem.trans (MemBelowBoundOr.to_memStackOr (Nat.le_refl _)
      ((hSettleStack.mono_bound hCtx40Hi).weaken (Nat.le_refl _) (fun _ hF => False.elim hF)))).weaken
      (fun _ hx => hx.elim id False.elim)
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) := fun j hj => by
    have hjU : (UInt64.ofNat (j * 8)).toNat = j * 8 := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hmb := u64_add_toNat_noWrap (a := mktArr) (b := UInt64.ofNat (j * 8)) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans (hAfterStack x (by omega) (by omega))
  have hSettleAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → settlePre.mem x = afterCpi.mem x := fun x hx =>
    hSettleStack x (not_or_intro (by omega) id)
  have hZeroToNat : (0 : UInt64).toNat = 0 := rfl
  have h5DP : ((fullBundle hB progId).dataPtr 5).toNat = ((fullBundle hB progId).slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hImTrace⟩ :=
    settleMatcherOffersLoop_spec_full hB progId (i := 0) (k := k8.toUInt64) (s := settlePre)
      (by omega) hk8Nat hMLen
      (by omega) (by omega) hMktHi
      (hZeroToNat ▸ by omega) (by omega)
      hSettleC1 hSettleC3 hSettleC4
      hNd0 hNd1 hNd3 hSz0 hSz1 hSz3 hdSv hp1Sv hp2Sv
      (fun j hj => by
        obtain ⟨_, _, hNdJ, _, _, hmS, hmIs, _, hmSv⟩ := hPrepMkts j (Nat.zero_le _) hj
        exact ⟨hNdJ, hSzOf hmS hmIs.2.1, hmSv⟩) (fun j _ => hSettleMktArr j)
      hTail
  have hMcEnd (x : Ptr) (hx : inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + k8.toUInt64.toNat * 16) x) :
      sPost.mem x = afterCpi.mem x :=
    (mem_eq_of_clean_data (fullBundle hB progId) (by omega : argsBuf.toNat + 32 ≤
      ACC_MEM_LO.toNat) hLoopMem hNd5
      (by simp +arith [contextSlot]) hMcSz hx).trans (hSettleAbv x (by
          unfold inSpanNat at hx
          omega))
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  have hNon5Hdr : ∀ (j : Fin metas.length), (fullBundle hB progId).nonDup j = true → j.val ≠ 5 →
      AccMemUnchanged (fullBundle hB progId).sPre sPost ((fullBundle hB progId).slotPtr j.val) 88 :=
    fun j hndJ hne5 => hdr_unchanged_of_memStackOr_dirtyDataSlots (fullBundle hB progId)
      (hSettleMemPre.trans_union hLoopStack) hndJ fun h => hne5 (List.mem_singleton.mp h)
  have hNon5DataAgree (j : Fin metas.length) (sz : UInt64)
      (nd : (fullBundle hB progId).nonDup j = true) (hne : j.val ≠ 5)
      (fit : sz.toNat ≤ ((fullBundle hB progId).acct j).data.size) :
      AccMemUnchanged (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr j.val) sz := by
    have hInfo := (fullBundle hB progId).slot_info nd
    have hLen : (UInt64.ofNat ((fullBundle hB progId).acct j).data.size).toNat =
        ((fullBundle hB progId).acct j).data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    intro x hx
    unfold inSpan at hx
    exact ((fullBundle hB progId).slot_unchanged_of_memStackOr hSettleMemPre nd
      fun h => hne (List.mem_singleton.mp h)).2 x ⟨hx.1, by omega⟩
  have hDPreEq : Dex.read settlePre ((fullBundle hB progId).dataPtr 0) =
      Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0) :=
    Dex.read_eq_of_mem_agree hdSv
      (fun x hx => hNon5DataAgree dexSlot Dex.size hNd0 (show 0 ≠ 5 by omega) hSz0 x hx)
  have hPflPre (j : Fin metas.length) (nd : (fullBundle hB progId).nonDup j = true)
      (hne : j.val ≠ 5) (hSize : PflOff.size.toNat ≤ ((fullBundle hB progId).acct j).data.size)
      (hv : SpanValid ((fullBundle hB progId).dataPtr j.val) PflOff.size) :
      PflPres (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).dataPtr j.val) :=
    let ⟨hHdr, hLegs⟩ := pfl_reads_of_unchanged hv (hNon5DataAgree j _ nd hne hSize)
    PflPres.of_reads hHdr hLegs
  have hP1PreEq := hPflPre takerSlot hNd1 (show 1 ≠ 5 by omega) hSz1 hp1Sv
  have hP3PreEq := hPflPre lpSlot hNd3 (show 3 ≠ 5 by omega) hSz3 hp2Sv
  have hTotDirtyMem : MemStackOr (fullBundle hB progId).sPre sPost
      ((fullBundle hB progId).inDirtySlots (5 :: 0 :: 1 :: 3 :: (List.range k8.toUInt64.toNat).map (6 + ·))) :=
    (hSettleMemPre.trans_union hLoopStack).weaken fun _ hx => by
      rcases hx with ⟨i, hi, nd, hp⟩ | hData
      · exact ⟨i, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hi)), nd, hp⟩
      · obtain ⟨i, hi, nd, hp⟩ := (fullBundle hB progId).inDirtyDataSlots_sub_inDirtySlots hData
        exact ⟨i, List.mem_cons.mpr (Or.inr hi), nd, hp⟩
  have hSlot5Magic : ∀ a', (commitTx c metas signers sPost).accts ((fullBundle hB progId).key contextSlot) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET := by
    intro a' hCommit5
    refine (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_
    have hB5 : ∀ off : Nat, off < 4 →
        byteArrayRead a'.data off = afterCpi.mem ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) := by
      intro off hoff
      rw [commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
        ((fullBundle hB progId).hNonDup contextSlot hNd5) hW5_w hCommit5 off (by omega)]
      exact hMcEnd ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) (by
        have hoffU : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := (fullBundle hB progId).dataPtr 5) (b := UInt64.ofNat off) (by omega)
        unfold inSpanNat
        omega)
    have hMagCpi : afterCpi.readU32 ((fullBundle hB progId).dataPtr 5) = MAGIC_MRET := by
      simp only [MatcherRetHeader.read, MatcherRetHeader.magicOff, u64_add_0] at hMag
      exact hMag
    rw [← hMagCpi]
    unfold byteArrayReadU32 SvmState.readU32
    rw [hB5 0 (by decide), hB5 1 (by decide), hB5 2 (by decide), hB5 3 (by decide)]
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0,
      show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl]
  refine ⟨k8.toUInt64, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre, by omega,
    hreq_1.1, hreq_1.2, ?_, hCpiWit, hMag, hStat, hSeq, hImTrace⟩
  · intro w hProg hInv
    subst hProg
    obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
    let b := fullBundle hB w.progId
    have hNeV5 : b.key contextSlot ≠ w.vaultKey := by
      intro hEq
      rw [← hEq, hMcSome] at hv
      cases hv
      exact hNotSpl (hMcOwnEq.symm.trans hvSpec.1)
    let mktSlots : List (Fin metas.length) :=
      (List.finRange k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩
    refine commitTx_tradeOps_stepFacts b
      (iDex := dexSlot) (iPfl1 := takerSlot) (iPfl2 := lpSlot)
      hNd0 hNd1 hNd3 hWD_w hW1_w hW3_w
      hdSome ⟨hdOwn, hdSz, hdMag⟩ hp1Some ⟨hp1Own, hp1Sz, hp1Mag⟩ hp2Some ⟨hp2Own, hp2Sz, hp2Mag⟩
      (hNon5Hdr dexSlot hNd0 (show 0 ≠ 5 by decide))
      (hNon5Hdr takerSlot hNd1 (show 1 ≠ 5 by decide))
      (hNon5Hdr lpSlot hNd3 (show 3 ≠ 5 by decide))
      (by rwa [← hDPreEq]) (hP1PreEq.trans hP1Out) (hP3PreEq.trans hP3Out)
      (mktSlots := mktSlots) ?_ hTotDirtyMem ?_ hInv
    · intro im him
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
      obtain ⟨hj, _, nd, wr, a, lookup, typed, dex, valid⟩ := hPrepMkts j.val (Nat.zero_le _) j.isLt
      have distinct : 6 + j.val ≠ 5 := by omega
      refine ⟨nd, wr, ⟨a, lookup, typed, dex⟩, hNon5Hdr ⟨6 + j.val, hj⟩ nd distinct, ?_⟩
      rw [← Market.read_eq_of_mem_agree valid (hNon5DataAgree ⟨6 + j.val, hj⟩ Market.size nd distinct
        (hSzOf lookup typed.2.1))]
      exact hMktsOut j.val j.isLt
    · intro i _ hi
      simp only [List.mem_cons] at hi
      rcases hi with h5 | h0 | h1 | h3 | hm
      · have eq : i = contextSlot := Fin.ext h5
        rw [eq]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hNeV5, ⟨mcAcct, hMcSome, hMcOwnEq ▸ hProg4Ne⟩, hSlot5Magic⟩)))
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp hm
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (List.mem_map.mpr ⟨⟨j, List.mem_range.mp hj⟩, List.mem_finRange _, Fin.ext eq⟩))))

/-- Op 23 chain-step preservation. -/
theorem handleTradeWithMatcher_pres (w : TypedWorld) : HandlerPres w .tradeWithMatcher := by
  intro c metas signers ix hCpi sPost hB hInv hPol _hSig hRun _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts, _⟩ := handleTradeWithMatcher_core_spec hB hPol hRun
  obtain ⟨hd, hm, hp, auth⟩ := facts w rfl hInv
  exact ⟨hd, hm, hp, fun _ => auth rfl⟩

/-- **H2b Per-Opening-Leg Intermediate Margin Theorem** on compiled `handleTradeWithMatcher`:
    proves BOTH `mode = 0` (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    AND `mode = 4` (`NettedOpenImEnforced market long short args corePre corePost`)
    are enforced after each opening leg BEFORE entering the next leg `(i + 1)`. -/
theorem handleTradeWithMatcher_h2b_im_enforced
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
      (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher prog ctx 0 0 request
          (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
      Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost ∧
      MatcherSettlementIm (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost := by
  obtain ⟨k, seq, request, args, beforeCpi, afterCpi, settlePre, _hM7, hk1, hk8, _,
    hCpiWit, hMag, hSt, hSeq, hIm⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  exact ⟨(fullBundle hB progId).slotPtr 0, (fullBundle hB progId).slotPtr 1,
    (fullBundle hB progId).slotPtr 3, (fullBundle hB progId).slotPtr 4,
    (fullBundle hB progId).slotPtr 5, k, seq, request, args, beforeCpi, afterCpi, settlePre,
    hk1, hk8, hCpiWit, hMag, hSt, hSeq, hIm.toMatcherSettlement, hIm⟩
#print axioms handleTrade_pres
#print axioms handleTradeWithMatcher_pres
#print axioms handleTradeWithMatcher_h2b_im_enforced
end Op23Matcher
end Percolator.Verify.TypedTradeWire3
