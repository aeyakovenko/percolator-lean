/-
  Percolator.Verify.TypedKernelSpecs
  Pure-record specifications of `Percolator.Core.Kernels` over `svm_struct` records (`Dex`,
  `Market`, `PortfolioHeader`, `Leg`), `TypedStructArray` leg slots, and `MemStackOr` frames.
-/
import LeanSVM
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedChainComposition

namespace Percolator.Core.Kernels.Specs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)

local instance (p : Ptr) : PureOp (Percolator.Core.Kernels.pubkeyIsZero p) :=
  ⟨fun s b s' h => PeelFrameAuto.pureM_pubkeyIsZero p s b s' h⟩

/-! ### 1. Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`) -/

structure Frame (d m p lp : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PortfolioHeader.size
  vl : SpanValid lp Leg.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PortfolioHeader.size
  dl : spansDisjoint d Dex.size lp Leg.size
  mp : spansDisjoint m Market.size p PortfolioHeader.size
  ml : spansDisjoint m Market.size lp Leg.size
  pl : spansDisjoint p PortfolioHeader.size lp Leg.size

def Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨
  inFieldSpans p PortfolioHeader.fieldSpans x ∨ inFieldSpans lp Leg.fieldSpans x

structure Ctx (s0 s : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  rh : PortfolioHeader.read s p = H
  rl : Leg.read s lp = L
  w : MemStackOr s0 s (Wall d m p lp)

theorem Ctx.init {s : SvmState} {d m p lp : Ptr} :
    Ctx s s d m p lp (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s lp) :=
  ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
theorem Ctx.trans {s0 s s' : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader}
    {L L' : Leg} (c : Ctx s0 s d m p lp D M H L) (c' : Ctx s s' d m p lp D' M' H' L') :
    Ctx s0 s' d m p lp D' M' H' L' := ⟨c'.rd, c'.rm, c'.rh, c'.rl, MemStackOr.trans_same c.w c'.w⟩
theorem fit1 {sp : FieldSpan} {n : Nat} (h : sp.off.toNat + sp.size.toNat ≤ n) :
    ∀ g ∈ [sp], g.off.toNat + g.size.toNat ≤ n := fun _ hg => List.mem_singleton.mp hg ▸ h
private theorem wall_upd {s0 s s' : SvmState} {d m p lp base : Ptr} {sp : FieldSpan} {fs : List FieldSpan}
    (hmem : sp ∈ fs) (inj : ∀ {x}, inFieldSpans base fs x → Wall d m p lp x)
    (hw0 : MemStackOr s0 s (Wall d m p lp)) (hw : StructMemWrites base [sp] s s') :
    MemStackOr s0 s' (Wall d m p lp) :=
  hw0.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => inj ⟨_, List.mem_singleton.mp hg ▸ hmem, hx⟩) hw)
theorem Ctx.wD {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {D' : Dex} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Dex.size.toNat) (hmem : sp ∈ Dex.fieldSpans)
    (hr : Dex.read s' d = D') (hw : StructMemWrites d [sp] s s') : Ctx s0 s' d m p lp D' M H L :=
  ⟨hr, (Market.read_eq_of_structMemWrites f.vm f.vd (fit1 hfit) (spansDisjoint_symm f.dm) hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vd (fit1 hfit) (spansDisjoint_symm f.dp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vd (fit1 hfit) (spansDisjoint_symm f.dl) hw).trans c.rl,
   wall_upd hmem Or.inl c.w hw⟩
theorem Ctx.wM {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {M' : Market} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat) (hmem : sp ∈ Market.fieldSpans)
    (hr : Market.read s' m = M') (hw : StructMemWrites m [sp] s s') : Ctx s0 s' d m p lp D M' H L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vm (fit1 hfit) f.dm hw).trans c.rd, hr,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vm (fit1 hfit) (spansDisjoint_symm f.mp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vm (fit1 hfit) (spansDisjoint_symm f.ml) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wH {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {H' : PortfolioHeader} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ PortfolioHeader.size.toNat) (hmem : sp ∈ PortfolioHeader.fieldSpans)
    (hr : PortfolioHeader.read s' p = H') (hw : StructMemWrites p [sp] s s') : Ctx s0 s' d m p lp D M H' L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vp (fit1 hfit) f.dp hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vp (fit1 hfit) f.mp hw).trans c.rm, hr,
   (Leg.read_eq_of_structMemWrites f.vl f.vp (fit1 hfit) (spansDisjoint_symm f.pl) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wL {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {L' : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat) (hmem : sp ∈ Leg.fieldSpans)
    (hr : Leg.read s' lp = L') (hw : StructMemWrites lp [sp] s s') : Ctx s0 s' d m p lp D M H L' :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vl (fit1 hfit) f.dl hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vl (fit1 hfit) f.ml hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vl (fit1 hfit) f.pl hw).trans c.rh, hr,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inr) c.w hw⟩

/-! ### 2. Step macros & O(1) peel tactics -/
set_option hygiene false
macro "bdn " x:rcasesPat s:rcasesPat k:rcasesPat : tactic => `(tactic| (
  obtain ⟨$x, $s, $k, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try clear h
  have h := hb
  clear hb))
macro "bd" : tactic => `(tactic| bdn v _ hk)
macro "fin" : tactic => `(tactic| obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h)
macro "getX " L:ident r:ident : tactic => `(tactic| (
  bdn v st_ hk
  obtain ⟨hv, hst⟩ := ($L _ _ _ _).mp hk
  clear hk
  subst st_
  rw [c.$r] at hv
  subst hv))
macro "setX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, w⟩ := $L _ _ _ _ f.$v hk
  rw [c.$r] at r
  have c := c.$w f (by decide) (by decide) r w))
macro "adX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "sbX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "getD " L:ident : tactic => `(tactic| getX $L rd)
macro "adD " L:ident : tactic => `(tactic| adX $L vd wD rd)
macro "sbD " L:ident : tactic => `(tactic| sbX $L vd wD rd)
macro "getM " L:ident : tactic => `(tactic| getX $L rm)
macro "setM " L:ident : tactic => `(tactic| setX $L vm wM rm)
macro "adM " L:ident : tactic => `(tactic| adX $L vm wM rm)
macro "sbM " L:ident : tactic => `(tactic| sbX $L vm wM rm)
macro "setH " L:ident : tactic => `(tactic| setX $L vp wH rh)
macro "adH " L:ident : tactic => `(tactic| adX $L vp wH rh)
macro "sbH " L:ident : tactic => `(tactic| sbX $L vp wH rh)
macro "getL " L:ident : tactic => `(tactic| getX $L rl)
macro "setL " L:ident : tactic => `(tactic| setX $L vl wL rl)
macro "adL " L:ident : tactic => `(tactic| adX $L vl wL rl)
macro "gtL " L:ident : tactic => `(tactic| getL $L)
macro "gtM " L:ident : tactic => `(tactic| getM $L)

theorem kAddU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl
theorem kSubU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((subU64At_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl

private def peelBindStep (mode : Nat) (h hsp : Lean.Ident) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let evs (ts : Array (Lean.TSyntax `tactic)) := ts.forM Lean.Elab.Tactic.evalTactic
    let id := Lean.mkIdentFrom h.raw
    let ty0 ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs0, _) := ty0.eq? | throwError "peel: not eq"
    let hd0 := lhs0.appFn!.getAppFn
    if !(hd0.isConstOf ``Bind.bind || hd0.isConstOf ``SolanaM.bind) then
      evs #[← `(tactic| try dsimp only at $h:ident)]
    Lean.Elab.Tactic.withMainContext do
    let ty ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs, _) := ty.eq? | throwError "peel: not eq"
    let (hd, args) := (lhs.appFn!.getAppFn, lhs.appFn!.getAppArgs)
    let act? := if hd.isConstOf ``Bind.bind && args.size ≥ 5 then some args[4]!
      else if hd.isConstOf ``SolanaM.bind && args.size ≥ 3 then some args[2]! else none
    let some nm := (act?.bind (·.getAppFn.constName?)) | throwError "peel: not bind"
    let .str pre s := nm | throwError "peel: non-str"
    let (hg, hn, cId) := (id `hg, id `hn, id `c)
    let step (tail : Lean.Elab.Tactic.TacticM Unit) : Lean.Elab.Tactic.TacticM Unit := do
      evs #[← `(tactic| obtain ⟨v_, st_, hk_, hb_⟩ := (bind_ok_iff _ _ _ _ _).mp $h:ident),
            ← `(tactic| try clear $h:ident), ← `(tactic| have $h:ident := hb_), ← `(tactic| clear hb_)]
      tail
    let ob (pat : Lean.TSyntax `rcasesPat) (lem : Lean.TSyntax `term)
        (after : Array (Lean.TSyntax `tactic) := #[]) := step do
      evs (#[← `(tactic| obtain ⟨$pat, hst_⟩ := $lem), ← `(tactic| clear hk_), ← `(tactic| subst st_)] ++ after)
    let rwSp (lem : Lean.TSyntax `term) := step do
      evs #[← `(tactic| have hsp_ := $lem), ← `(tactic| rw [hsp_] at $h:ident), ← `(tactic| clear hsp_ hk_)]
    let st? := if pre == ``Dex then some (`vd, `wD, `rd) else if pre == ``Market then some (`vm, `wM, `rm)
      else if pre == ``PortfolioHeader then some (`vp, `wH, `rh) else if pre == ``Leg then some (`vl, `wL, `rl)
      else none
    if let some (v, w, r) := st? then
      if s.startsWith "get_" then
        let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
        if mode == 2 then rwSp (← `(term| (($lem _ _ _ _).mp hk_).2))
        else
          let ctxProj := id (Lean.Name.str ``Ctx r.toString)
          let aft ← if mode == 1 then
            pure #[← `(tactic| rw [$ctxProj:ident $cId] at hv_), ← `(tactic| subst hv_)]
            else pure #[← `(tactic| subst hv_)]
          ob (← `(rcasesPat| hv_)) (← `(term| ($lem _ _ _ _).mp hk_)) aft
      else if mode == 2 then
        if s.startsWith "set_" then
          let lem := id (Lean.Name.str pre (s ++ "_stackSp"))
          step (evs #[← `(tactic| have $hsp:ident := ($lem _ _ _ _ hk_).trans $hsp:ident),
            ← `(tactic| clear hk_)])
        else if s.startsWith "add_" || s.startsWith "sub_" then
          let (fnNm, lem) := (id nm, id (if s.startsWith "add_" then ``kAddU64AtErr_sp else ``kSubU64At_sp))
          step (evs #[← `(tactic| rw [$fnNm:ident] at hk_),
            ← `(tactic| have $hsp:ident := ($lem hk_).trans $hsp:ident), ← `(tactic| clear hk_)])
        else throwError "peel: sp {nm}"
      else if mode == 1 then
        let (vId, wId, rId) := (id v, id w, id r)
        let lem := id (Lean.Name.str pre ("read_after_" ++ s))
        if s.startsWith "set_" then evs #[← `(tactic| setX $lem $vId $wId $rId)]
        else if s.startsWith "add_" then evs #[← `(tactic| adX $lem $vId $wId $rId)]
        else if s.startsWith "sub_" then evs #[← `(tactic| sbX $lem $vId $wId $rId)]
        else if s.startsWith "require_" then
          let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
          ob (← `(rcasesPat| $hg)) (← `(term| ($lem ..).mp hk_))
        else throwError "peel: op {nm}"
      else throwError "peel: pure op {nm}"
    else if nm == ``LeanSVM.checkedAdd64 || nm == ``LeanSVM.checkedSub64 then
      let lem := id (if nm == ``LeanSVM.checkedAdd64 then ``checkedAdd64_ok_iff else ``checkedSub64_ok_iff)
      if mode == 2 then rwSp (← `(term| (($lem _ _ _ _ _).mp hk_).2.2.2))
      else step (evs #[← `(tactic| obtain ⟨$hn, hv_, _, hst_⟩ := ($lem _ _ _ _ _).mp hk_),
        ← `(tactic| clear hk_), ← `(tactic| subst st_), ← `(tactic| subst hv_)])
    else if nm == ``Percolator.Core.Kernels.pubkeyIsZero then
      if mode == 2 then rwSp (← `(term| PeelFrameAuto.pureM_pubkeyIsZero _ _ _ _ hk_))
      else step (evs #[← `(tactic| have h_pz := PeelFrameAuto.pureM_pubkeyIsZero _ _ _ _ hk_),
        ← `(tactic| clear hk_), ← `(tactic| subst st_)])
    else if nm == ``LeanSVM.AccountView.dataLen then
      step (evs #[← `(tactic| rw [AccountView.dataLen] at hk_),
        ← `(tactic| obtain ⟨hv_, hst_⟩ := (rawLoadU64_ok_iff _ _ _ _).mp hk_),
        ← `(tactic| clear hk_), ← `(tactic| subst st_)])
    else if nm == ``LeanSVM.loadU64 || nm == ``LeanSVM.loadU8 || nm == ``LeanSVM.rawLoadU64 then
      let lem := id (Lean.Name.mkStr3 "LeanSVM" "Verify" (s ++ "_ok_iff"))
      if mode == 2 then rwSp (← `(term| (($lem ..).mp hk_).2))
      else ob (← `(rcasesPat| hv_)) (← `(term| ($lem ..).mp hk_)) #[← `(tactic| try subst hv_)]
    else if nm == ``LeanSVM.SolanaM.require || nm == ``LeanSVM.requireKeyEq then
      let lem := id (if nm == ``LeanSVM.SolanaM.require then ``require_ok_iff else ``requireKeyEq_ok_iff)
      if mode == 2 then rwSp (← `(term| (($lem ..).mp hk_).2))
      else ob (← `(rcasesPat| $hg)) (← `(term| ($lem ..).mp hk_))
    else throwError "peel: unsupported op {nm}"

elab "ctx_peel_step " h:ident : tactic => peelBindStep 1 h h
elab "pure_peel_step " h:ident : tactic => peelBindStep 0 h h
elab "sp_peel_step " h:ident hsp:ident : tactic => peelBindStep 2 h hsp
macro "ctx_peel " h:ident : tactic => `(tactic| repeat ctx_peel_step $h)
macro "pure_peel " h:ident : tactic => `(tactic| repeat pure_peel_step $h)
macro "sp_peel " h:ident hsp:ident : tactic => `(tactic| repeat sp_peel_step $h $hsp)
set_option hygiene true

/-! ### 3. `UInt64` bridges & portfolio-level framing -/
theorem u64_add_toNat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := toNat_add_eq h
theorem u64_sub_toNat {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := toNat_sub_eq h
theorem u64_pos_iff {x : UInt64} : x > 0 ↔ 0 < x.toNat := gt_iff_lt.trans UInt64.lt_iff_toNat_lt
theorem u64_eq_zero_of_not_pos {x : UInt64} (h : ¬ x > 0) : x = 0 := by u64_arith
def minU (a b : UInt64) : UInt64 := if a < b then a else b
theorem minU_toNat (a b : UInt64) : (minU a b).toNat = min a.toNat b.toNat := by
  unfold minU
  split <;> u64_arith
private theorem ite_lt_max {a b : UInt64} : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  split <;> u64_arith
private theorem ite_lt_min {a b : UInt64} : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> u64_arith
def bucketSum (D : Dex) : Nat :=
  D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat + D.totalBuffer.toNat
def Cons5 (D : Dex) : Prop := bucketSum D = D.vaultBalance.toNat
theorem memStackOr_false_of_stack {s s' : SvmState}
    (h : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : MemStackOr s s' (fun _ => False) :=
  MemStackOr.of_stack_writes _ h
theorem Ctx.stackOnly {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) (hs : MemStackOr s s' (fun _ => False)) :
    Ctx s0 s' d m p lp D M H L :=
  ⟨(Dex.read_eq_of_memStackOr f.vd hs (fun _ _ h => h)).trans c.rd,
   (Market.read_eq_of_memStackOr f.vm hs (fun _ _ h => h)).trans c.rm,
   (PortfolioHeader.read_eq_of_memStackOr f.vp hs (fun _ _ h => h)).trans c.rh,
   (Leg.read_eq_of_memStackOr f.vl hs (fun _ _ h => h)).trans c.rl,
   MemStackOr.trans_same c.w (MemStackOr.weaken (fun _ => False.elim) hs)⟩
theorem inFieldSpans_inSpan {base sz : UInt64} {fs : List FieldSpan} (hv : SpanValid base sz)
    (hfit : ∀ g ∈ fs, g.off.toNat + g.size.toNat ≤ sz.toNat) {x : UInt64} (h : inFieldSpans base fs x) :
    inSpan base sz x :=
  let ⟨g, hg, hx⟩ := h
  hv.inSpan_sub (hfit g hg) hx
theorem c_max : MAX_LEGS.toNat = 8 := rfl
theorem c_leg : Leg.size.toNat = 104 := rfl
theorem c_hdr : PortfolioHeader.size.toNat = 144 := rfl
theorem c_dex : Dex.size.toNat = 136 := rfl
theorem c_mkt : Market.size.toNat = 464 := rfl
theorem c_pfl : PflOff.size.toNat = 976 := rfl
macro "consts" : tactic => `(tactic| (
  have := c_max
  have := c_leg
  have := c_hdr
  have := c_dex
  have := c_mkt
  have := c_pfl))
structure PFrame (d m p : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PflOff.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PflOff.size
  mp : spansDisjoint m Market.size p PflOff.size
theorem PFrame.arr {d m p : Ptr} (pf : PFrame d m p) : ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS :=
  ⟨pf.vp.1, by have := pf.vp.2; simp only [c_max, c_leg, c_hdr, c_pfl] at *; omega⟩
theorem legPtrAt_eq (p i : UInt64) : legPtrAt p i = arraySlotPtr p PortfolioHeader.size Leg.size i := rfl
theorem legPtrAt_toNat {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    (legPtrAt p i).toNat = p.toNat + 144 + i.toNat * 104 := by
  consts
  rw [legPtrAt_eq, pf.arr.slotPtr_toNat (by omega)]
  simp only [c_hdr, c_leg]
private theorem disjNat {a sa b sb : Ptr} (h : a.toNat + sa.toNat ≤ b.toNat ∨ b.toNat + sb.toNat ≤ a.toNat) :
    spansDisjoint a sa b sb := h
theorem PFrame.leg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) : Frame d m p (legPtrAt p i) := by
  have hLt := legPtrAt_toNat pf hi
  have := pf.vp.2
  have hdp := pf.dp
  have hmp := pf.mp
  unfold spansDisjoint at hdp hmp
  consts
  exact ⟨pf.vd, pf.vm, ⟨pf.vp.1, by omega⟩, legPtrAt_eq p i ▸ pf.arr.arraySlot_spanValid (by omega), pf.dm,
    disjNat (by omega), disjNat (by omega), disjNat (by omega), disjNat (by omega),
    legPtrAt_eq p i ▸ pf.arr.arraySlot_disj_hdr (by omega)⟩
theorem legs_disj {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : i ≠ j) : spansDisjoint (legPtrAt p i) Leg.size (legPtrAt p j) Leg.size := by
  consts
  exact pf.arr.arraySlot_disj_other (by omega) (by omega) hne
theorem Ctx.other_leg {s0 s : SvmState} {d m p : Ptr} {i j : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) : Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have fj := pf.leg hj
  refine Leg.read_eq_of_memStackOr fj.vl c.w fun x hx hW => ?_
  rcases hW with h | h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.dl) (inFieldSpans_inSpan fj.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.ml) (inFieldSpans_inSpan fj.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.pl) (inFieldSpans_inSpan fj.vp (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (legs_disj pf hj hi hne.symm)
      (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h) hx

/-! ### 4. Waterfall accounting -/
theorem creditTail_spec {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (toR : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : (if toR > 0 then (do let _ ← Market.add_realizedPool m toR; let _ ← Dex.add_totalResidual d toR; pure ())
          else pure () : SolanaM Unit) s = .ok () s') :
    Ctx s0 s' d m p lp { D with totalResidual := D.totalResidual + toR }
      { M with realizedPool := M.realizedPool + toR } H L ∧
    D.totalResidual.toNat + toR.toNat < 2 ^ 64 ∧ M.realizedPool.toNat + toR.toNat < 2 ^ 64 := by
  by_cases hq : toR > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    fin
    exact ⟨c, by omega, by omega⟩
  · fin
    obtain rfl := u64_eq_zero_of_not_pos hq
    exact ⟨by simpa using c, by u64_arith, by u64_arith⟩

private theorem creditMarketFromLoser_core {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
      D' = { D with totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat ∧
      M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
      M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditMarketFromLoser at h
  ctx_peel h
  dsimp only at h
  have hmin := minU_toNat capDeb M.insFronted
  simp only [minU] at hmin ⊢
  generalize (if capDeb < M.insFronted then capDeb else M.insFronted) = repay at h hmin ⊢
  let D1 : Dex := { D with totalInsurance := D.totalInsurance + repay }
  let M1 : Market :=
    { M with insFronted := M.insFronted - repay, insurance := M.insurance + repay,
             cumRepaid := M.cumRepaid + repay }
  have hex : ∃ s1,
      M.insurance.toNat + repay.toNat < 2 ^ 64 ∧ repay.toNat ≤ capDeb.toNat ∧
      D.totalInsurance.toNat + repay.toNat < 2 ^ 64 ∧ Ctx s s1 d m p lp D1 M1 H L ∧
      (if capDeb - repay > 0 then (Market.add_realizedPool m (capDeb - repay) >>= fun _ =>
        Dex.add_totalResidual d (capDeb - repay) >>= fun _ => pure ()) else pure () : SolanaM Unit) s1 = .ok () s' := by
    by_cases hp : repay > 0 <;> simp only [hp, ↓reduceIte] at h
    · ctx_peel h
      exact ⟨_, by assumption, by omega, by assumption, c, h⟩
    · obtain rfl := u64_eq_zero_of_not_pos hp
      exact ⟨_, M.insurance.toNat_lt, Nat.zero_le _, D.totalInsurance.toNat_lt, by simpa [D1, M1] using c, h⟩
  obtain ⟨s1, hno, hle, hdi, c1, hk⟩ := hex
  obtain ⟨c2, hn1, hn2⟩ := creditTail_spec f (capDeb - repay) c1 hk
  have hsub := toNat_sub_eq hle
  dsimp only [D1, M1] at c2 hn1 hn2
  refine ⟨_, _, c2, rfl, rfl, hmin, ?_, by rw [hsub] at hn2; exact hn2, hno⟩
  dsimp only
  rw [toNat_add_eq hdi, toNat_add_eq hn1]
  omega

theorem creditMarketFromLoser_spec {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
      D' = { D with totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat :=
  let ⟨D', M', c, h1, h2, h3, h4, _⟩ := creditMarketFromLoser_core f capDeb s s' hD hM hH hL h
  ⟨D', M', c, h1, h2, h3, h4⟩

/-! ### 5. `mulHi64`, `StepOK`, saturating `mulDiv64*` -/
private theorem u32_lo (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
private theorem u32_hi (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
theorem mulHi64_spec (a b : UInt64) : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hp {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by decide)
  have hA := a.toNat_lt
  have hB := b.toNat_lt
  have ha0 := (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
  have hb0 := (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
  have hP0 := hp (Nat.mod_lt a.toNat (by decide)) (Nat.mod_lt b.toNat (by decide))
  have hP1 := hp (Nat.mod_lt a.toNat (by decide)) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  have hP2 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (Nat.mod_lt b.toNat (by decide))
  have hP3 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  unfold mulHi64
  simp only [UInt64.toNat_add, UInt64.toNat_mul, u32_lo, u32_hi]
  generalize a.toNat % 2 ^ 32 = al at *
  generalize a.toNat / 2 ^ 32 = ah at *
  generalize b.toNat % 2 ^ 32 = bl at *
  generalize b.toNat / 2 ^ 32 = bh at *
  rw [Nat.mod_eq_of_lt hP0, Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt hP2, Nat.mod_eq_of_lt hP3]
  have hprod : a.toNat * b.toNat = (ah * bh) * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by
    rw [ha0, hb0, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from by decide]
    generalize (2 : Nat) ^ 32 = X
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have hlt := Nat.mul_lt_mul'' hA hB
  rw [hprod] at hlt ⊢
  repeat rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  omega

def StepOK (s s' : SvmState) (k : Nat) : Prop := StackStep s s' k ∧ MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOK.refl (s : SvmState) (k : Nat) : StepOK s s k := ⟨MathSpecs.StackStep.refl s k, MemStackOr.refl _ _, rfl⟩
theorem StepOK.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : StepOK s1 s2 k1) (h2 : StepOK s2 s3 k2) :
    StepOK s1 s3 (k1 + k2) := ⟨h1.1.trans h2.1, MemStackOr.trans_same h1.2.1 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOK.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOK s s' k1) (hle : k1 ≤ k2) : StepOK s s' k2 :=
  ⟨h.1.mono hle, h.2⟩
theorem StepOK.ofStack {s s' : SvmState} {k : Nat} (h1 : StackStep s s' k)
    (h2 : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (h3 : s'.slot = s.slot) : StepOK s s' k :=
  ⟨h1, memStackOr_false_of_stack h2, h3⟩
theorem mulDiv64_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, h5, h6, _, h8⟩ := mulDiv64_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h5 h6 h8⟩
theorem mulDiv64Ceil_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h6 h7 h9⟩
theorem mulHi_ge {a b d : UInt64} (hd : 0 < d.toNat) (h : d ≤ mulHi64 a b) : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
  have h1 := mulHi64_spec a b ▸ UInt64.le_iff_toNat_le.mp h
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp h1
theorem mulHi_lt {a b d : UInt64} (h : mulHi64 a b < d) : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
  have h1 := mulHi64_spec a b ▸ UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (2 ^ 64)]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp h1
theorem mulDiv64Sat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧ StepOK s s' 8 := by
  unfold mulDiv64Sat at h
  by_cases hc : mulHi64 a b ≥ d <;> simp only [hc, ↓reduceIte] at h
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have := mulHi_ge hd hc
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    exact ⟨by omega, StepOK.refl _ _⟩
  · have hlt := mulHi_lt (by simpa using hc)
    obtain ⟨_, hq, hs⟩ := mulDiv64_step hSp h
    exact ⟨by omega, hs⟩
theorem ceilNat_eq (N d : Nat) (hd : 0 < d) : (N + d - 1) / d = if N % d = 0 then N / d else N / d + 1 :=
  if h : N % d = 0 then by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_of_dvd hd h
  else by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_add_one_of_mod_pos hd h
theorem u64_lt_of_or_le {a b : UInt64} (h : (a ||| b) ≤ 0xFFFFFFFF) : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 := by
  have h1 := UInt64.toNat_or a b ▸ UInt64.le_iff_toNat_le.mp h
  have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  omega
private theorem ceilSat_finMod {N d : Nat} {qq q : UInt64} {s s1 s' : SvmState} (hd : 0 < d) (hq : qq.toNat = N / d)
    (hne : qq.toNat ≠ 2 ^ 64 - 1) (hs : StepOK s s1 8) (b0 : Bool) (hb : b0 = true ↔ N % d = 0)
    (h0 : (if b0 = true then pure qq else pure (qq + 1) : SolanaM UInt64) s1 = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((N + d - 1) / d) ∧ StepOK s s' 8 := by
  have hlt := qq.toNat_lt
  have hq1 : (qq + 1).toNat = qq.toNat + 1 :=
    toNat_add_eq (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;>
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h0 <;> refine ⟨?_, hs⟩ <;> rw [ceilNat_eq N d hd]
  · have hnz : ¬ N % d = 0 := fun hz => by have := hb.mpr hz; simp at this
    simp only [hnz, ↓reduceIte, hq1]
    omega
  · simp only [hb.mp rfl, ↓reduceIte]
    omega
theorem mulDiv64CeilSat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s s' 8 := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hceil := Nat.div_le_div_right (c := d.toNat) (show a.toNat * b.toNat ≤ a.toNat * b.toNat + d.toNat - 1 by omega)
  unfold mulDiv64CeilSat at h
  by_cases hc : mulHi64 a b ≥ d <;> simp only [hc, ↓reduceIte] at h
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have := mulHi_ge hd hc
    exact ⟨by omega, StepOK.refl _ _⟩
  · have hlt := mulHi_lt (by simpa using hc)
    bdn qq s1 h1
    obtain ⟨_, hq, hs⟩ := mulDiv64_step hSp h1
    by_cases hm : (qq == 0xFFFFFFFFFFFFFFFF) = true <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      rw [beq_iff_eq.mp hm] at hq
      exact ⟨by omega, hs⟩
    · have hne' : qq.toNat ≠ 2 ^ 64 - 1 := fun e => hm (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [e, eM])))
      by_cases hf : (a ||| b) ≤ 0xFFFFFFFF <;> simp only [hf, ↓reduceIte] at h
      · obtain ⟨ha, hb⟩ := u64_lt_of_or_le hf
        have hab := toNat_mul_eq (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' ha hb) (by decide : 2 ^ 32 * 2 ^ 32 = 2 ^ 64))
        exact ceilSat_finMod hd hq hne' hs _ (by rw [beq_iff_eq, eq_iff_toNat, UInt64.toNat_mod, hab]; rfl) h
      · have := Nat.div_add_mod (a.toNat * b.toNat) d.toNat
        have := Nat.mod_lt (a.toNat * b.toNat) hd
        have := d.toNat_lt
        refine ceilSat_finMod hd hq hne' hs _ ?_ h
        rw [beq_iff_eq, eq_iff_toNat, UInt64.toNat_mul, UInt64.toNat_mul, hq]
        rw [Nat.mul_comm (a.toNat * b.toNat / d.toNat)]
        exact ⟨fun hz => by omega, fun hz => by congr 1; omega⟩

/-! ### 6. Margin requirements & ADL helpers -/
theorem c_pos_scale : POS_SCALE.toNat = 1000000 := rfl
theorem c_bps_den : BPS_DEN.toNat = 10000 := rfl
theorem c_adl_one : ADL_ONE.toNat = 1000000000 := rfl
def marginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000
private theorem eff_zero_branch {eff r : UInt64} {s s' : SvmState} {k : Nat} {m : SolanaM UInt64} {f : Nat}
    (hm : eff.toNat ≠ 0 → m s = .ok r s' → r.toNat = f ∧ StepOK s s' k)
    (h : (if (eff == 0) = true then pure 0 else m) s = .ok r s') :
    r.toNat = (if eff.toNat = 0 then 0 else f) ∧ StepOK s s' k := by
  by_cases he : eff.toNat = 0
  · rw [ite_eq_left (beq_iff_eq.mpr (UInt64.toNat_inj.mp he))] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp [he], StepOK.refl _ _⟩
  · have hne : eff ≠ 0 := fun e => he (congrArg UInt64.toNat e)
    rw [ite_eq_right (by simp [beq_false_of_ne hne])] at h
    simpa [he] using hm he h
theorem computeMarginReq_spec {eff mark bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginReq eff mark bps s = .ok r s') :
    r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginReq at h
  unfold marginReqNat
  exact eff_zero_branch (fun _ h => by
    obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨-, hq1, hs1⟩ := mulDiv64Ceil_step (hSp.mono (by omega)) h1
    obtain ⟨-, hq2, hs2⟩ := mulDiv64Ceil_step (MathSpecs.StackStep.room_after (need := 8) (k := 8) hSp hs1.1) h2
    exact ⟨by rw [hq2, hq1, c_pos_scale, c_bps_den], hs1.trans hs2⟩) h
def marginFloorNat (eff mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps)
theorem computeMarginWithFloor_spec {eff mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    r.toNat = marginFloorNat eff.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginWithFloor at h
  unfold marginFloorNat
  exact eff_zero_branch (fun _ h => by
    obtain ⟨q, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hq, hs⟩ := computeMarginReq_spec hSp h1
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
    exact ⟨by rw [ite_lt_max, hq, Nat.max_comm], hs⟩) h
def adlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps + adlDustNat eff oi raw)
theorem adlDustMargin_toNat (eff oi raw : UInt64) :
    (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat := by
  unfold adlDustMargin adlDustNat
  have h1 : (raw == 0 || oi >= raw || eff == 0) = true ↔ (raw.toNat = 0 ∨ raw.toNat ≤ oi.toNat ∨ eff.toNat = 0) := by
    simp only [Bool.or_eq_true, beq_iff_eq, ge_iff_le, UInt64.le_iff_toNat_le, eq_iff_toNat,
      decide_eq_true_eq, UInt64.toNat_zero]
    exact or_assoc
  split <;> rename_i hc
  · simp [h1.mp hc]
  · have hnc : ¬ (raw.toNat = 0 ∨ raw.toNat ≤ oi.toNat ∨ eff.toNat = 0) := fun x => hc (h1.mpr x)
    have h2m : (2_000_000 : UInt64).toNat = 2_000_000 := rfl
    have h1n : (1 : UInt64).toNat = 1 := rfl
    simp only [hnc, ↓reduceIte]
    u64_arith
theorem computeMarginWithAdlFloor_spec {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    r.toNat = marginAdlFloorNat eff.toNat oi.toNat raw.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginWithAdlFloor at h
  unfold marginAdlFloorNat
  exact eff_zero_branch (fun _ h => by
    obtain ⟨_, _, h1, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨hq0, hs⟩ := computeMarginReq_spec hSp h1
    obtain ⟨_, _, hadd, hb2⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    obtain ⟨hq, _, rfl⟩ := checkedAdd64_lift hadd
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hb2
    rw [adlDustMargin_toNat, hq0] at hq
    exact ⟨by rw [ite_lt_max, hq, Nat.max_comm], hs⟩) h
theorem deriveAdlU64_spec {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    r.toNat ≤ 1000000000 ∧ StepOK s s' 8 := by
  unfold deriveAdlU64 at h
  by_cases hc : (raw == 0 || oi >= raw) = true <;> simp only [hc, ↓reduceIte] at h
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp [show raw = 0 ∨ raw ≤ oi by simpa using hc, c_adl_one], c_adl_one ▸ Nat.le_refl _, StepOK.refl _ _⟩
  · have hc' : ¬ (raw = 0 ∨ raw ≤ oi) := by simpa using hc
    obtain ⟨hd, hq, hs⟩ := mulDiv64_step hSp h
    have hlt : oi.toNat < raw.toNat := by have : ¬ raw ≤ oi := fun x => hc' (Or.inr x); u64_arith
    have := Nat.mul_le_mul_left 1000000000 (Nat.le_of_lt hlt)
    have : 1000000000 * oi.toNat / raw.toNat < 1000000000 + 1 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul]; omega)
    rw [c_adl_one] at hq
    exact ⟨by simp only [hc', ↓reduceIte, hq], by omega, hs⟩
def propClampNat (q a b rLeg : Nat) : Nat := min (max 1 ((q * a + b - 1) / b)) rLeg
private theorem propClamp_tail {x a b cap r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : (do let c ← mulDiv64Ceil x a b; let c1 := if c == 0 then 1 else c
             pure (if c1 < cap then c1 else cap) : SolanaM UInt64) s = .ok r s') :
    r.toNat = propClampNat x.toNat a.toNat b.toNat cap.toNat ∧ StepOK s s' 8 := by
  bdn c s1 hc
  obtain ⟨_, hq, hs⟩ := mulDiv64Ceil_step hSp hc
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  refine ⟨?_, hs⟩
  unfold propClampNat
  by_cases hz : c = 0
  · subst hz
    simp [← hq, ite_lt_min]
  · have hz' : c.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by rw [e]; rfl))
    simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, ite_lt_min, hq]
    rw [Nat.max_eq_right (Nat.pos_of_ne_zero (hq ▸ hz'))]
private theorem prop_ratio_common {z v x k a b cap r : UInt64} {oi raw : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hv : v.toNat = min x.toNat k.toNat)
    (h : (if (oi == 0 || raw == 0) = true then pure z else if (oi == raw) = true then pure v
          else do let c ← mulDiv64Ceil x a b; let c1 := if c == 0 then 1 else c
                  pure (if c1 < cap then c1 else cap) : SolanaM UInt64) s = .ok r s') :
    r.toNat = (if oi = 0 ∨ raw = 0 then z.toNat else if oi = raw then min x.toNat k.toNat
      else propClampNat x.toNat a.toNat b.toNat cap.toNat) ∧ StepOK s s' 8 := by
  by_cases h1 : (oi == 0 || raw == 0) = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp [show oi = 0 ∨ raw = 0 by simpa using h1], StepOK.refl _ _⟩
  · have h1' : ¬ (oi = 0 ∨ raw = 0) := by simpa using h1
    by_cases h2 : (oi == raw) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨by rw [ite_eq_right h1', ite_eq_left (beq_iff_eq.mp h2), hv], StepOK.refl _ _⟩
    · obtain ⟨hr, hs⟩ := propClamp_tail hSp h
      exact ⟨by rw [ite_eq_right h1', ite_eq_right (fun e => h2 (beq_iff_eq.mpr e)), hr], hs⟩
theorem proportionalRawRedU64_spec {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then rawLeg.toNat
      else if oiSide = rawSide then min qty.toNat rawLeg.toNat
      else propClampNat qty.toNat rawSide.toNat oiSide.toNat rawLeg.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem proportionalOiForRawU64_spec {rawClose oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then 0 else if oiSide = rawSide then min rawClose.toNat oiSide.toNat
      else propClampNat rawClose.toNat oiSide.toNat rawSide.toNat oiSide.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem postAdlRawAddU64_spec {qty oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    r.toNat = (if rawSide = 0 then qty.toNat else if oiSide = rawSide then qty.toNat
      else max qty.toNat (qty.toNat * rawSide.toNat / oiSide.toNat)) ∧
    (rawSide ≠ 0 → 0 < oiSide.toNat ∧ oiSide.toNat ≤ rawSide.toNat) ∧ StepOK s s' 8 := by
  unfold postAdlRawAddU64 at h
  by_cases h0 : rawSide = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨by simp, fun hn => absurd rfl hn, StepOK.refl _ _⟩
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
    pure_peel h
    have hpos' : 0 < oiSide.toNat := u64_pos_iff.mp (by simpa using (by assumption : decide (oiSide > 0) = true))
    by_cases h2 : oiSide = rawSide
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨by simp [h0], fun _ => ⟨hpos', Nat.le_refl _⟩, StepOK.refl _ _⟩
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
      pure_peel h
      have hlt' : oiSide.toNat < rawSide.toNat :=
        UInt64.lt_iff_toNat_lt.mp (by simpa using (by assumption : decide (oiSide < rawSide) = true))
      obtain ⟨r0, s3, h3, hC⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨-, hq, hs⟩ := mulDiv64_step hSp h3
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hC
      exact ⟨by simp only [h0, h2, ↓reduceIte, ite_lt_max, hq, Nat.max_comm], fun _ => ⟨hpos', Nat.le_of_lt hlt'⟩, hs⟩
theorem postAdlRawAddU64_err_wipedOut {qty oiSide rawSide : UInt64} (s : SvmState)
    (hr : rawSide ≠ 0) (ho : oiSide = 0) : postAdlRawAddU64 qty oiSide rawSide s = .err PErr.adlHaircutActive s := by
  subst ho
  simp [postAdlRawAddU64, beq_false_of_ne hr, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail]
theorem postAdlRawAddU64_err_overfull {qty oiSide rawSide : UInt64} (s : SvmState) (hr : rawSide ≠ 0)
    (ho : 0 < oiSide.toNat) (hgt : rawSide.toNat < oiSide.toNat) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.invalidParams s := by
  have h1 : decide (oiSide > 0) = true := by simpa using u64_pos_iff.mpr ho
  have h2 : (oiSide == rawSide) = false := beq_false_of_ne (by intro e; subst e; omega)
  have h3 : decide (oiSide < rawSide) = false :=
    decide_eq_false (fun hh => by have := UInt64.lt_iff_toNat_lt.mp hh; omega)
  simp [postAdlRawAddU64, beq_false_of_ne hr, h1, h2, h3, Bind.bind, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.fail]

/-! ### 7. `legEffectiveQty` -/
private theorem read_mkt_oi {m : Ptr} {s : SvmState} {M : Market} (hM : Market.read s m = M) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd = SIDE_LONG then M.oiLong else M.oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
  rw [← hM]
  by_cases hl : sd = SIDE_LONG
  · simp only [hl, beq_self_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  · simp only [hl, beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl⟩
theorem oi_raw_load {m : Ptr} {s s1 s2 : SvmState} {M : Market} {oi raw : UInt64} {side : UInt8}
    (hM : Market.read s m = M)
    (h1 : loadU64 m (if (side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) s = .ok oi s1)
    (h2 : loadU64 m (if (side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) s1 =
        .ok raw s2) :
    oi = (if side = SIDE_LONG then M.oiLong else M.oiShort) ∧
    raw = (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) ∧ s1 = s ∧ s2 = s :=
  let ⟨e1, s1'⟩ := (loadU64_ok_iff _ _ _ _ _).mp h1
  let ⟨e2, s2'⟩ := (loadU64_ok_iff _ _ _ _ _).mp h2
  ⟨e1.trans (read_mkt_oi hM side).1, e2.trans (by rw [s1']; exact (read_mkt_oi hM side).2), s1', s2'.trans s1'⟩
private theorem qty_step {rawB oi raw r : UInt64} {s s' : SvmState} {f : Nat} {m : SolanaM UInt64}
    (hm : m s = .ok r s' → r.toNat = f ∧ StepOK s s' 8)
    (h : (if (raw == 0) = true then pure 0 else if oi ≥ raw then pure rawB else m) s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else f) ∧ StepOK s s' 8 := by
  by_cases hr : raw = 0
  · subst hr
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp (by simpa using h)
    exact ⟨rfl, StepOK.refl _ _⟩
  · simp only [beq_false_of_ne hr, Bool.false_eq_true, hr, ↓reduceIte] at h ⊢
    by_cases hge : oi ≥ raw <;> simp only [hge, ↓reduceIte] at h ⊢
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, StepOK.refl _ _⟩
    · exact hm h
theorem effQtyCeil_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧ StepOK s s' 8 :=
  qty_step (fun hk => let ⟨_, hq, hs⟩ := mulDiv64Ceil_step hSp hk; ⟨hq, hs⟩) h
theorem effQtyCeil_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧ StepOK s s' 8 := effQtyCeil_step hSp h
theorem legCloseCap_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) ∧
    StepOK s s' 8 := qty_step (fun hk => let ⟨_, hq, hs⟩ := mulDiv64_step hSp hk; ⟨hq, hs⟩) h
theorem activeEffQty_spec {isActive : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : activeEffQty isActive rawB oi raw s = .ok r s') :
    r.toNat = (if isActive = true then (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) else 0) ∧ StepOK s s' 8 := by
  unfold activeEffQty at h
  cases isActive <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · exact effQtyCeil_step hSp h
theorem legEffectiveQty_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {r : UInt64} (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 8)
    (h : legEffectiveQty m lp s = .ok r s') :
    r.toNat = (if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
        else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
    StepOK s s' 8 ∧ Ctx s0 s' d m p lp D M H L := by
  unfold legEffectiveQty at h
  ctx_peel h
  by_cases hc : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · have hcb : (L.side == SIDE_FLAT || L.rawBasis == 0) = true := by rcases hc with h | h <;> simp [h]
    simp only [hcb, hc, ↓reduceIte] at h ⊢
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _, c⟩
  · have hcb : (L.side == SIDE_FLAT || L.rawBasis == 0) = false :=
      Bool.eq_false_iff.mpr fun ht => hc (by simpa using ht)
    simp only [hcb, hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold sideEffQty at h
    ctx_peel h
    obtain ⟨hq, hs⟩ := effQtyCeil_step hSp h
    obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
    rw [e1, e2] at hq
    exact ⟨hq, hs, c.stackOnly f hs.2.1⟩

/-! ### 8. Leg-array loops, `freeLegIfEmpty`, `verifyLegFreshAgainstMkt` -/
theorem lt8_of_not_ge {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : idx.toNat < 8 := by have := c_max; u64_arith
theorem ge8_of_ge {idx : UInt64} (h : idx ≥ MAX_LEGS) : 8 ≤ idx.toNat := by have := c_max; u64_arith
theorem succ_toNat {idx : UInt64} (h : idx.toNat < 8) : (idx + 1).toNat = idx.toNat + 1 := by u64_arith
private theorem idx8_ge {idx : UInt64} (h : 8 ≤ idx.toNat) : idx ≥ MAX_LEGS := by have := c_max; u64_arith
private theorem idx8_lt {idx : UInt64} (h : idx.toNat < 8) : ¬ (idx ≥ MAX_LEGS) := fun g =>
  by have := ge8_of_ge g; omega
def FirstRes (P : UInt64 → Prop) (idx r : UInt64) : Prop :=
  (r.toNat < 8 ∧ idx.toNat ≤ r.toNat ∧ P r ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < r.toNat → ¬ P j) ∨
  (r = MAX_LEGS ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → ¬ P j)
theorem FirstRes.stop {P : UInt64 → Prop} {idx : UInt64} (h : 8 ≤ idx.toNat) : FirstRes P idx MAX_LEGS :=
  Or.inr ⟨rfl, fun _ hj hj8 => by omega⟩
theorem FirstRes.here {P : UInt64 → Prop} {idx : UInt64} (h8 : idx.toNat < 8) (hp : P idx) : FirstRes P idx idx :=
  Or.inl ⟨h8, Nat.le_refl _, hp, fun _ hj hjr => by omega⟩
theorem FirstRes.skip {P : UInt64 → Prop} {idx r : UInt64} (h8 : idx.toNat < 8) (hn : ¬ P idx)
    (hr : FirstRes P (idx + 1) r) : FirstRes P idx r := by
  have hs := succ_toNat h8
  have hstep {b : Nat} (hb : ∀ j : UInt64, (idx + 1).toNat ≤ j.toNat → j.toNat < b → ¬ P j) (j : UInt64)
      (hj : idx.toNat ≤ j.toNat) (hjb : j.toNat < b) : ¬ P j :=
    if hje : j.toNat = idx.toNat then UInt64.toNat_inj.mp hje ▸ hn else hb j (by omega) hjb
  rcases hr with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by omega, h3, hstep h4⟩
  · exact Or.inr ⟨h1, hstep h2⟩
private theorem idx8_ind (P : UInt64 → SvmState → Prop) (hbase : ∀ idx s, 8 ≤ idx.toNat → P idx s)
    (hstep : ∀ idx s, idx.toNat < 8 → (∀ s1, P (idx + 1) s1) → P idx s) (idx : UInt64) (s : SvmState) : P idx s := by
  suffices ∀ n idx s, 8 - idx.toNat = n → P idx s from this _ idx s rfl
  intro n
  induction n using Nat.strongRecOn with | _ n ih =>
  intro idx s hn
  by_cases h8 : 8 ≤ idx.toNat
  · exact hbase idx s h8
  · have hs := succ_toNat (by omega : idx.toNat < 8)
    exact hstep idx s (by omega) fun s1 => ih (8 - (idx + 1).toNat) (by omega) _ s1 rfl
def LegMatch (s : SvmState) (p mid j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).marketId = mid
theorem findLegLoop_spec (p mid idx r : UInt64) (s s' : SvmState) (h : findLegLoop p mid idx s = .ok r s') :
    s' = s ∧ FirstRes (LegMatch s p mid) idx r :=
  idx8_ind (fun idx s => findLegLoop p mid idx s = .ok r s' → s' = s ∧ FirstRes (LegMatch s p mid) idx r)
    (fun idx s h8 h => by
      rw [findLegLoop] at h
      simp only [idx8_ge h8, ↓reduceDIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, FirstRes.stop h8⟩)
    (fun idx s h8 ih h => by
      rw [findLegLoop] at h
      simp only [idx8_lt h8, ↓reduceDIte] at h
      pure_peel h
      split at h
      · rename_i hact
        pure_peel h
        split at h
        · rename_i hmid
          obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact ⟨rfl, FirstRes.here h8 ⟨by simpa using hact, by simpa using hmid⟩⟩
        · rename_i hmid
          obtain ⟨hs', hr⟩ := ih _ h
          exact ⟨hs', FirstRes.skip h8 (fun ⟨_, hh⟩ => hmid (by simpa using hh)) hr⟩
      · rename_i hact
        obtain ⟨hs', hr⟩ := ih _ h
        exact ⟨hs', FirstRes.skip h8 (fun ⟨hh, _⟩ => hact (by simpa using hh)) hr⟩) idx s h
theorem findEmptySlotLoop_spec (p idx r : UInt64) (s s' : SvmState) (h : findEmptySlotLoop p idx s = .ok r s') :
    s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r :=
  idx8_ind (fun idx s => findEmptySlotLoop p idx s = .ok r s' →
      s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r)
    (fun idx s h8 h => by
      rw [findEmptySlotLoop] at h
      simp only [idx8_ge h8, ↓reduceDIte] at h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, FirstRes.stop h8⟩)
    (fun idx s h8 ih h => by
      rw [findEmptySlotLoop] at h
      simp only [idx8_lt h8, ↓reduceDIte] at h
      pure_peel h
      split at h
      · rename_i hz
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        exact ⟨rfl, FirstRes.here h8 (by simpa using hz)⟩
      · rename_i hz
        obtain ⟨hs', hr⟩ := ih _ h
        exact ⟨hs', FirstRes.skip h8 (fun hh => hz (by simpa using hh)) hr⟩) idx s h
theorem checkAllLegsFlatLoop_spec (p idx : UInt64) (s s' : SvmState) (h : checkAllLegsFlatLoop p idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT :=
  idx8_ind (fun idx s => checkAllLegsFlatLoop p idx s = .ok () s' → s' = s ∧ ∀ j : UInt64,
      idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (fun idx s h8 h => by
      rw [checkAllLegsFlatLoop] at h
      simp only [idx8_ge h8, ↓reduceDIte] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨rfl, fun _ hj _ => by omega⟩)
    (fun idx s h8 ih h => by
      rw [checkAllLegsFlatLoop] at h
      simp only [idx8_lt h8, ↓reduceDIte] at h
      pure_peel h
      obtain ⟨hs', hr⟩ := ih _ h
      refine ⟨hs', fun j hj hj8 => ?_⟩
      by_cases hje : j.toNat = idx.toNat
      · rw [UInt64.toNat_inj.mp hje]
        simpa only [Bool.and_eq_true, beq_iff_eq] using hg
      · exact hr j (by have := succ_toNat h8; omega) hj8) idx s h
theorem checkAllLegsFlatLoop_succeeds (p idx : UInt64) (s : SvmState)
    (hflat : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFlatLoop p idx s = .ok () s :=
  idx8_ind (fun idx s => (∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) →
      checkAllLegsFlatLoop p idx s = .ok () s)
    (fun idx s h8 _ => by
      rw [checkAllLegsFlatLoop]
      simp only [idx8_ge h8, ↓reduceDIte]
      exact (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩)
    (fun idx s h8 ih hfl => by
      have hs := succ_toNat h8
      rw [checkAllLegsFlatLoop]
      simp only [idx8_lt h8, ↓reduceDIte]
      exact (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (Leg.get_active_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, (Leg.get_side_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩,
        (bind_ok_iff _ _ _ _ _).mpr ⟨(), s, (require_ok_iff _ _ _ _ _).mpr
          ⟨by simp only [Bool.and_eq_true, beq_iff_eq]; exact hfl idx (Nat.le_refl _) h8, rfl⟩,
        ih s fun j hj hj8 => hfl j (by omega) hj8⟩⟩⟩) idx s hflat
theorem zeroWordsLoop_eq (base : UInt64) : ∀ (n : Nat) (o w : UInt64), w.toNat = n →
    zeroWordsLoop base o w = CPI.zeroWords base o w := fun n => by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro o w hn
  rw [zeroWordsLoop, CPI.zeroWords]
  split
  · rfl
  · rename_i hw
    have hne : w.toNat ≠ 0 := fun hz => hw (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hz]; rfl)))
    have hsub : (w - 1).toNat = w.toNat - 1 := toNat_sub_eq (by rw [UInt64.toNat_one]; omega)
    exact congrArg (storeU64 base o 0 >>= fun _ => ·) (ih (w - 1).toNat (by omega) (o + 8) (w - 1) rfl)
def zeroLeg : Leg :=
  { active := 0, side := 0, bankruptMark := 0, postOracle := 0, marketId := 0, market := Pubkey.zero,
    rawBasis := 0, entryK := 0, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
theorem legSlotFrame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (hw : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s') :
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m :=
  let fi := pf.leg hi
  let hfit : ∀ g ∈ [(⟨0, Leg.size⟩ : FieldSpan)], g.off.toNat + g.size.toNat ≤ Leg.size.toNat :=
    fun _ hg => List.mem_singleton.mp hg ▸ Nat.le_refl _
  ⟨fun _ hj hne => Leg.read_eq_of_structMemWrites (pf.leg hj).vl fi.vl hfit (legs_disj pf hj hi hne) hw,
   PortfolioHeader.read_eq_of_structMemWrites fi.vp fi.vl hfit fi.pl hw,
   Dex.read_eq_of_structMemWrites fi.vd fi.vl hfit fi.dl hw,
   Market.read_eq_of_structMemWrites fi.vm fi.vl hfit fi.ml hw⟩
theorem freeLegIfEmpty_spec {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s' ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0 → Leg.read s' (legPtrAt p i) = zeroLeg) ∧
    (¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m := by
  have fi := pf.leg hi
  let mk (hw : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s')
      (ha : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p i)).lockedMm = 0 → Leg.read s' (legPtrAt p i) = zeroLeg)
      (hb : ¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
        (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
        (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) :=
    And.intro hw (And.intro ha (And.intro hb (legSlotFrame pf hi hw)))
  unfold freeLegIfEmpty at h
  pure_peel h
  split at h
  · rename_i hact
    pure_peel h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [zeroWordsLoop_eq _ _ _ _ rfl] at h
      obtain ⟨hW, _, _, _, hR8, _, _, hR64, hRPk⟩ := zeroInit_all_zero_fields _ _ fi.vl (by decide) h
      refine mk hW (fun _ => ?_) (fun hn => absurd ⟨by simpa using hact, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩ hn)
      unfold Leg.read zeroLeg
      congr 1 <;> first | exact hR8 _ (by decide) | exact hR64 _ (by decide) | exact hRPk _ (by decide)
    · rename_i hc
      fin
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact mk (StructMemWrites.refl _ _ _) (fun ⟨_, a, b, c, d⟩ => absurd ⟨⟨⟨a, b⟩, c⟩, d⟩ hc) (fun _ => rfl)
  · rename_i hact
    fin
    exact mk (StructMemWrites.refl _ _ _) (fun hh => absurd (by simpa using hh.1) hact) (fun _ => rfl)
def VerifyStable : Prop := ∀ (pfl lp fc cur : UInt64) (rl : Bool) (s1 s2 : SvmState),
  verifyLegMktFresh pfl lp fc cur rl s1 = .ok () s2 → MemStackOr s1 s2 (fun _ => False)
theorem legRead_stable {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) {s s2 : SvmState}
    (hs : MemStackOr s s2 (fun _ => False)) : Leg.read s2 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
  Leg.read_eq_of_memStackOr (pf.leg hj).vl hs (fun _ _ h => h)
def FreshFact (s : SvmState) (p fc cur : UInt64) (rl : Bool) (j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).lastRefreshSlot = cur ∧
  (rl = true → (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
    (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm) ∧
  (fc ≠ 0 → ∃ s1 s2, verifyLegMktFresh p (legPtrAt p j) fc cur rl s1 = .ok () s2)
private theorem fresh_step_fin {d m p : Ptr} (pf : PFrame d m p) {fc cur idx : UInt64} {rl : Bool} {s s2 s' : SvmState}
    (h8 : idx.toNat < 8) (hm : MemStackOr s s2 (fun _ => False))
    (ih : ∀ s1, checkAllLegsFreshLoop p fc cur (idx + 1) rl s1 = .ok () s' →
      MemStackOr s1 s' (fun _ => False) ∧ ∀ j : UInt64, (idx + 1).toNat ≤ j.toNat → j.toNat < 8 →
        (Leg.read s1 (legPtrAt p j)).active ≠ 0 → (Leg.read s1 (legPtrAt p j)).side ≠ SIDE_FLAT →
        FreshFact s1 p fc cur rl j)
    (hr : checkAllLegsFreshLoop p fc cur (idx + 1) rl s2 = .ok () s')
    (hidx : (Leg.read s (legPtrAt p idx)).active ≠ 0 → (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl idx) :
    MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j := by
  have hs := succ_toNat h8
  obtain ⟨hm2, hf⟩ := ih s2 hr
  refine ⟨MemStackOr.trans_same hm hm2, fun j hj hj8 hact hside => ?_⟩
  by_cases hje : j.toNat = idx.toNat
  · have ej := UInt64.toNat_inj.mp hje
    subst ej
    exact hidx hact hside
  · have e := legRead_stable pf hj8 hm
    have h1 := hf j (by omega) hj8 (by rw [e]; exact hact) (by rw [e]; exact hside)
    unfold FreshFact at h1 ⊢
    rwa [e] at h1
theorem checkAllLegsFreshLoop_spec {d m p : Ptr} (pf : PFrame d m p) (hV : VerifyStable) (fc cur idx : UInt64)
    (rl : Bool) (s s' : SvmState) (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j :=
  idx8_ind (fun idx s => checkAllLegsFreshLoop p fc cur idx rl s = .ok () s' →
      MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
        (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
        FreshFact s p fc cur rl j)
    (fun idx s h8 h => by
      rw [checkAllLegsFreshLoop] at h
      simp only [idx8_ge h8, ↓reduceDIte] at h
      obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact ⟨MemStackOr.refl _ _, fun _ hj _ => by omega⟩)
    (fun idx s h8 ih h => by
      rw [checkAllLegsFreshLoop] at h
      simp only [idx8_lt h8, ↓reduceDIte] at h
      pure_peel h
      split at h
      · rename_i hact
        pure_peel h
        split at h
        · rename_i hside
          pure_peel h
          have hlr : (Leg.read s (legPtrAt p idx)).lastRefreshSlot = cur := beq_iff_eq.mp hg
          have mk {s5 : SvmState} (hm5 : MemStackOr s s5 (fun _ => False))
              (hrl : rl = true → (Leg.read s (legPtrAt p idx)).bankruptMark = 0 ∧
                (Leg.read s (legPtrAt p idx)).cachedMm ≤ (Leg.read s (legPtrAt p idx)).lockedMm)
              (hh : (if (fc != 0) = true then
                (verifyLegMktFresh p (legPtrAt p idx) fc cur rl >>=
                  fun _ => checkAllLegsFreshLoop p fc cur (idx + 1) rl)
                else checkAllLegsFreshLoop p fc cur (idx + 1) rl) s5 = .ok () s') :
              MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
                (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
                FreshFact s p fc cur rl j := by
            split at hh
            · obtain ⟨_, s6, h6, hh⟩ := (bind_ok_iff _ _ _ _ _).mp hh
              exact fresh_step_fin pf h8 (hm5.trans_same (hV _ _ _ _ _ _ _ h6)) ih hh
                (fun _ _ => ⟨hlr, hrl, fun _ => ⟨s5, s6, h6⟩⟩)
            · rename_i hfc
              exact fresh_step_fin pf h8 hm5 ih hh
                (fun _ _ => ⟨hlr, hrl, fun hne => absurd (by simpa using hne) hfc⟩)
          split at h
          · pure_peel h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hg
            exact mk (MemStackOr.refl _ _) (fun _ => ⟨hg.1, hg.2⟩) h
          · rename_i hrl
            exact mk (MemStackOr.refl _ _) (fun hh => absurd hh hrl) h
        · rename_i hside
          exact fresh_step_fin pf h8 (MemStackOr.refl _ _) ih h (fun _ hh => absurd (by simpa using hside) hh)
      · rename_i hact
        exact fresh_step_fin pf h8 (MemStackOr.refl _ _) ih h (fun hh => absurd (by simpa using hact) hh)) idx s h
def kSideOf (M : Market) (side : UInt8) : UInt64 := if side == SIDE_LONG then M.kLong else M.kShort
private theorem mkt_side_eq (m : Ptr) (s : SvmState) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      kSideOf (Market.read s m) sd ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd == SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd == SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) := by
  unfold kSideOf
  by_cases hl : sd = SIDE_LONG
  · simp only [hl, beq_self_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
  · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl⟩
theorem verifyLegFreshAgainstMkt_spec (pfl lp mkt progId cur : UInt64) (rl : Bool) (s s' : SvmState)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur rl s = .ok () s') :
    let M := Market.read s (AccountView.dataPtr mkt)
    let L := Leg.read s lp
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf M L.side ∧ (M.lastOracleSlot ≠ cur ∨ L.postOracle = 1) ∧
      let oiSide := if L.side == SIDE_LONG then M.oiLong else M.oiShort
      let rawSide := if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      ∃ s1 effRaw s2 expMm0, effQtyCeil L.rawBasis oiSide rawSide s = .ok effRaw s1 ∧
        computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.mmBps M.minMm s1 = .ok expMm0 s2 ∧
        (Leg.read s2 lp).cachedMm = (if L.rawBasis > 0 && expMm0 < M.minMm then M.minMm else expMm0) ∧
        (rl = true → ∃ s3 expIm0, computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.imBps M.minMm s2 =
            .ok expIm0 s3 ∧
          (Leg.read s3 lp).cachedIm = (if L.rawBasis > 0 && expIm0 < M.minMm then M.minMm else expIm0))) ∨
    (L.bankruptMark ≠ 0 ∧ rl = false ∧ kSideOf M L.side < L.entryK ∧ ∃ s1 loss,
      mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf M L.side) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
      (Leg.read s1 lp).posPnl.toNat + (PortfolioHeader.read s1 pfl).capital.toNat +
        (Leg.read s1 lp).lockedMm.toNat < loss.toNat) := by
  intro M L
  unfold verifyLegFreshAgainstMkt at h
  pure_peel h
  obtain ⟨hkEq, hoi, hrw⟩ := mkt_side_eq (AccountView.dataPtr mkt) s L.side
  rw [hkEq] at h
  split at h
  · pure_peel h
    bdn eff sA hA
    bdn e0 sB hB
    pure_peel h
    have hq := hg
    rw [hoi, hrw] at hA hB
    refine Or.inl ⟨by simpa using (by assumption : (L.bankruptMark == 0) = true),
      by simpa using (by assumption : (L.entryK == kSideOf M L.side) = true),
      by simpa [bne_iff_ne] using (by assumption : (M.lastOracleSlot != cur || L.postOracle == 1) = true),
      sA, eff, sB, e0, hA, hB, by simpa using hq, fun hrl => ?_⟩
    rw [ite_eq_left hrl] at h
    bdn i0 sC hC
    pure_peel h
    obtain ⟨hqi, -⟩ := (require_ok_iff _ _ _ _ _).mp h
    rw [hoi, hrw] at hC
    exact ⟨sC, i0, hC, by simpa using hqi⟩
  · rename_i hcase
    pure_peel h
    bdn loss sL hL
    pure_peel h
    obtain ⟨hlt, hs'⟩ := (require_ok_iff _ _ _ _ _).mp h
    subst s'
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcase
    have hlt' := UInt64.lt_iff_toNat_lt.mp (by simpa using hlt :
      (Leg.read sL lp).posPnl + (PortfolioHeader.read sL pfl).capital + (Leg.read sL lp).lockedMm < loss)
    rw [toNat_add_eq (by assumption), toNat_add_eq (by assumption)] at hlt'
    exact Or.inr ⟨hcase.1, by simpa using hcase.2, by simpa using hg, sL, loss, hL, hlt'⟩

/-! ### 9. Winner realization, shortfall & `writeOffShortfall` -/
def MktPnlSolvent (M : Market) : Prop := M.totalPosPnl.toNat + M.insFronted.toNat ≤ M.realizedPool.toNat
theorem MktPnlSolvent.weak {M : Market} (h : MktPnlSolvent M) :
    M.totalPosPnl.toNat ≤ M.realizedPool.toNat + M.insFronted.toNat := by unfold MktPnlSolvent at h; omega
theorem checkedAdd_step {a b r : UInt64} {s s1 : SvmState} (h : checkedAdd64 a b s = .ok r s1) :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ s1 = s :=
  let ⟨h1, h2, _, h4⟩ := (checkedAdd64_ok_iff a b r s s1).mp h
  ⟨h1, h2, h4⟩
def MktRel (D D' : Dex) (M M' : Market) : Prop :=
  (MktGlobalInv M → MktGlobalInv M') ∧ mktFrozenFields M' = mktFrozenFields M ∧
  D'.quoteMint = D.quoteMint ∧ D'.vaultPda = D.vaultPda
theorem MktRel.refl {D : Dex} {M : Market} : MktRel D D M M := ⟨id, rfl, rfl, rfl⟩
theorem MktRel.trans {D D1 D2 : Dex} {M M1 M2 : Market} (h1 : MktRel D D1 M M1) (h2 : MktRel D1 D2 M1 M2) :
    MktRel D D2 M M2 :=
  ⟨fun h => h2.1 (h1.1 h), h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
private theorem sub_minU0_s {x a b : UInt64} (h1 : x.toNat ≤ a.toNat) (h2 : x.toNat ≤ b.toNat)
    (hx : x = a ∨ x = b) : x - minU a b = 0 := by
  have hm := minU_toNat a b
  have he : x.toNat = min a.toNat b.toNat := by rcases hx with rfl | rfl <;> omega
  exact UInt64.toNat_inj.mp (by rw [toNat_sub_eq (by rw [hm]; omega), hm, UInt64.toNat_zero]; omega)
theorem credit_mkt_inv_spec {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                          insurance := M.insurance + minU capDeb M.insFronted,
                          cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                          realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  refine ⟨h1, h2, h3, ?_, fun hb => by show M.insFronted - _ = 0; rw [hz hb]; simp [minU], h6⟩
  by_cases hF : M.insFronted = 0
  · exact Or.inr (by show M.insFronted - _ = 0; rw [hF]; simp [minU])
  · by_cases hc : capDeb.toNat ≤ M.insFronted.toNat
    · exact Or.inl (by show _ + _ = 0; rw [sub_minU0_s (Nat.le_refl _) hc (Or.inl rfl), hmx.resolve_right hF]; rfl)
    · exact Or.inr (sub_minU0_s (by omega) (Nat.le_refl _) (Or.inr rfl))
theorem optR_k {α : Type} {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (fromR : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (k : SolanaM α) (r : α)
    (h : (if fromR > 0 then (Market.sub_realizedPool m fromR >>= fun _ => Dex.sub_totalResidual d fromR >>= fun _ => k)
          else k) s = .ok r s') :
    ∃ s1 D' M', Ctx s0 s1 d m p lp D' M' H L ∧ D' = { D with totalResidual := D.totalResidual - fromR } ∧
      M' = { M with realizedPool := M.realizedPool - fromR } ∧
      fromR.toNat ≤ M.realizedPool.toNat ∧ fromR.toNat ≤ D.totalResidual.toNat ∧ k s1 = .ok r s' := by
  by_cases hq : fromR > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    exact ⟨_, _, _, c, rfl, rfl, by omega, by omega, h⟩
  · obtain rfl := u64_eq_zero_of_not_pos hq
    exact ⟨_, _, _, c, by simp, by simp, by simp, by simp, h⟩
theorem optIns_k {α : Type} {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (fromIns : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (k : SolanaM α) (r : α)
    (h : (if fromIns > 0 then (do
            let _ ← Market.sub_insurance m fromIns; let _ ← Dex.sub_totalInsurance d fromIns
            let _ ← Market.add_insFronted m fromIns; let cf ← Market.get_cumFronted m
            let _ ← Market.set_cumFronted m (cf + fromIns); k) else k) s = .ok r s') :
    ∃ s1 D' M', Ctx s0 s1 d m p lp D' M' H L ∧ D' = { D with totalInsurance := D.totalInsurance - fromIns } ∧
      M' = { M with insurance := M.insurance - fromIns, insFronted := M.insFronted + fromIns,
                    cumFronted := M.cumFronted + fromIns } ∧
      fromIns.toNat ≤ M.insurance.toNat ∧ fromIns.toNat ≤ D.totalInsurance.toNat ∧
      M.insFronted.toNat + fromIns.toNat < 2 ^ 64 ∧ k s1 = .ok r s' := by
  by_cases hq : fromIns > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    exact ⟨_, _, _, c, rfl, rfl, by omega, by omega, by omega, h⟩
  · obtain rfl := u64_eq_zero_of_not_pos hq
    exact ⟨_, _, _, c, by simp, by simp, by simp, by simp, M.insFronted.toNat_lt, h⟩
theorem capTail_spec {s0 s s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : (do let _ ← PortfolioHeader.add_capital p pos; let _ ← Dex.add_totalCapital d pos
             let _ ← Market.sub_totalPosPnl m pos; pure 0 : SolanaM UInt64) s = .ok ret s') :
    ret = 0 ∧ ∃ D' M' H', Ctx s0 s' d m p lp D' M' H' L ∧ D' = { D with totalCapital := D.totalCapital + pos } ∧
      M' = { M with totalPosPnl := M.totalPosPnl - pos } ∧ H' = { H with capital := H.capital + pos } ∧
      pos.toNat ≤ M.totalPosPnl.toNat ∧ D.totalCapital.toNat + pos.toNat < 2 ^ 64 ∧
      H.capital.toNat + pos.toNat < 2 ^ 64 := by
  ctx_peel h
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr0, _, _, _, c, rfl, rfl, rfl, by omega, by omega, by omega⟩
theorem realizeFrontedPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') : rPool.toNat + availIns.toNat < 2 ^ 64 ∧
    ((ret = posPnl ∧ s' = s ∧ ¬ (totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat)) ∨
     (ret = 0 ∧ totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
        D' = { D with totalResidual := D.totalResidual - minU posPnl rPool,
                      totalInsurance := D.totalInsurance - (posPnl - minU posPnl rPool),
                      totalCapital := D.totalCapital + posPnl } ∧
        M' = { M with realizedPool := M.realizedPool - minU posPnl rPool,
                      insurance := M.insurance - (posPnl - minU posPnl rPool),
                      insFronted := M.insFronted + (posPnl - minU posPnl rPool),
                      cumFronted := M.cumFronted + (posPnl - minU posPnl rPool),
                      totalPosPnl := M.totalPosPnl - posPnl } ∧
        H' = { H with capital := H.capital + posPnl } ∧ posPnl.toNat ≤ M.totalPosPnl.toNat ∧
        H'.capital.toNat = H.capital.toNat + posPnl.toNat ∧ bucketSum D' = bucketSum D ∧
        D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeFrontedPnl at h
  bd
  obtain ⟨hn, hv, rfl⟩ := checkedAdd_step hk
  subst hv
  refine ⟨hn, ?_⟩
  by_cases hc : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    have hc1 : totPnl.toNat ≤ rPool.toNat + availIns.toNat := by u64_arith
    have hc2 : posPnl.toNat ≤ totPnl.toNat := by u64_arith
    generalize hfr : (if posPnl < rPool then posPnl else rPool) = fromR at h
    have hRn : fromR.toNat = min posPnl.toNat rPool.toNat := by rw [← hfr]; exact minU_toNat posPnl rPool
    obtain ⟨s1, D1, M1, c1, hD1, hM1, hf1, hf2, h⟩ := optR_k f fromR c _ _ h
    obtain ⟨s2, D2, M2, c2, hD2, hM2, hf3, hf4, hf5, h⟩ := optIns_k f (posPnl - fromR) c1 _ _ h
    obtain ⟨hr0, D3, M3, H3, c3, hD3, hM3, hH3, hf6, hf7, hf8⟩ := capTail_spec f posPnl ret c2 h
    subst hD1 hM1 hD2 hM2 hD3 hM3 hH3
    have hsub := toNat_sub_eq (show fromR.toNat ≤ posPnl.toNat by omega)
    dsimp only at *
    rw [show minU posPnl rPool = fromR from hfr]
    refine ⟨hr0, hc1, hc2, _, _, _, c3, rfl, rfl, rfl, hf6, by dsimp only; rw [toNat_add_eq hf8], ?_, rfl, ?_⟩
    · unfold bucketSum; dsimp only; rw [toNat_sub_eq hf2, toNat_sub_eq hf4, hsub, toNat_add_eq hf7]; omega
    · intro hs
      unfold MktPnlSolvent at hs ⊢
      dsimp only
      rw [toNat_sub_eq hf6, toNat_add_eq hf5, hsub, toNat_sub_eq hf1]
      omega
  · left
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le] at hc
    rw [toNat_add_eq hn] at hc
    exact ⟨rfl, rfl, hc⟩
def WinnerOut (s s' : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader)
    (L : Leg) (pos ret : UInt64) : Prop :=
  (ret = pos ∧ Ctx s s' d m p lp D M H L) ∨ (ret = 0 ∧ pos.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ H'.capital.toNat = H.capital.toNat + pos.toNat ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      ((M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧
        D' = { D with totalResidual := D.totalResidual - pos, totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos }) ∨
       (D' = { D with totalResidual := D.totalResidual - minU pos M.realizedPool,
                      totalInsurance := D.totalInsurance - (pos - minU pos M.realizedPool),
                      totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - minU pos M.realizedPool,
                      insurance := M.insurance - (pos - minU pos M.realizedPool),
                      insFronted := M.insFronted + (pos - minU pos M.realizedPool),
                      cumFronted := M.cumFronted + (pos - minU pos M.realizedPool),
                      totalPosPnl := M.totalPosPnl - pos } ∧ H' = { H with capital := H.capital + pos })))
theorem frontedFinish {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    WinnerOut s s' d m p lp D M H L pos ret := by
  obtain ⟨-, ⟨hr0, rfl, -⟩ | ⟨hr0, -, -, D', M', H', c', hD, hM, hH, hpos, hcap, hb, hv, hsol⟩⟩ :=
    realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s' c.rd c.rm c.rh c.rl h
  · exact Or.inl ⟨hr0, c⟩
  · exact Or.inr ⟨hr0, hpos, D', M', H', c.trans c', hcap, hb, hv, hsol, Or.inr ⟨hD, hM, hH⟩⟩
theorem realizeWinnerPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  by_cases hp0 : (posPnl == 0) = true <;> simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0.trans (eq_of_beq hp0).symm, c⟩
  · ctx_peel h
    by_cases hst : (M.status != STATUS_ACTIVE) = true <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact Or.inl ⟨hr0, c⟩
    · by_cases hc : (decide (M.realizedPool ≥ M.totalPosPnl) && decide (M.totalPosPnl > 0)) = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      · ctx_peel h
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
        have hR : posPnl.toNat ≤ M.realizedPool.toNat := by assumption
        have hRd : posPnl.toNat ≤ D.totalResidual.toNat := by assumption
        have hP : posPnl.toNat ≤ M.totalPosPnl.toNat := by assumption
        have hCa : D.totalCapital.toNat + posPnl.toNat < 2 ^ 64 := by assumption
        exact Or.inr ⟨hr0, hP, _, _, _, c, by dsimp only; rw [toNat_add_eq (by assumption)],
          by unfold bucketSum; dsimp only; rw [toNat_sub_eq hRd, toNat_add_eq hCa]; omega, rfl,
          fun hs => by unfold MktPnlSolvent at hs ⊢; dsimp only; rw [toNat_sub_eq hP, toNat_sub_eq hR]; omega,
          Or.inl ⟨UInt64.le_iff_toNat_le.mp hc.1, rfl, rfl, rfl⟩⟩
      · ctx_peel h
        by_cases hf : (decide (M.maxFrontBps > 0) && decide (M.totalPosPnl > 0)) = true <;>
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        · ctx_peel h
          by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at h <;> bd
          · obtain ⟨hv, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
            subst hv
            exact frontedFinish f posPnl ret _ c h
          · obtain ⟨_, -, -, -, -, hFr, -, -⟩ := mulDiv64_full_spec _ _ _ _ _ _ hSp hk
            exact frontedFinish f posPnl ret _ (c.stackOnly f (memStackOr_false_of_stack hFr)) h
        · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
          exact Or.inl ⟨hr0, c⟩
theorem realizeWinnerPnl_mf0 {d m p posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hr : ret = 0)
    (hm : (Market.read s m).maxFrontBps = 0) :
    (Market.read s m).totalPosPnl.toNat ≤ (Market.read s m).realizedPool.toNat ∨ posPnl = 0 := by
  unfold realizeWinnerPnl at h
  by_cases hp0 : (posPnl == 0) = true <;> simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr (eq_of_beq hp0)
  · pure_peel h
    split at h
    · obtain ⟨h0, _⟩ := (pure_ok_iff _ _ _ _).mp h
      exact Or.inr (h0.symm.trans hr)
    · by_cases hc : (decide ((Market.read s m).realizedPool ≥ (Market.read s m).totalPosPnl) &&
          decide ((Market.read s m).totalPosPnl > 0)) = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
        exact Or.inl (UInt64.le_iff_toNat_le.mp hc.1)
      · pure_peel h
        split at h
        · rename_i hf
          simp [hm] at hf
        · obtain ⟨h0, _⟩ := (pure_ok_iff _ _ _ _).mp h
          exact Or.inr (h0.symm.trans hr)
theorem minU_zero_left (x : UInt64) : minU 0 x = 0 := by
  unfold minU
  split <;> u64_arith
theorem creditMarketFromLoser_bounds {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
    M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 :=
  let ⟨_, _, _, _, _, _, _, hb⟩ := creditMarketFromLoser_core f capDeb s s' hD hM hH hL h
  hb
private theorem creditLoss_solv (rPool insF totPnl cap : UInt64)
    (hbR : rPool.toNat + (cap.toNat - (minU cap insF).toNat) < 2 ^ 64)
    (hs : totPnl.toNat + insF.toNat ≤ rPool.toNat) :
    totPnl.toNat + (insF - minU cap insF).toNat ≤ (rPool + (cap - minU cap insF)).toNat := by
  have hmr := minU_toNat cap insF
  have hsub : (cap - minU cap insF).toNat = cap.toNat - (minU cap insF).toNat := toNat_sub_eq (by omega)
  rw [← hsub] at hbR
  rw [toNat_add_eq hbR, hsub, toNat_sub_eq (by omega)]
  omega
theorem writeOffShortfall_spec {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    ret = sf ∧ ((sf = 0 ∧ Ctx s s' d m p lp D M H L) ∨ (sf ≠ 0 ∧ allowBankrupt = true ∧
      ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
        D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                      totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                      totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
        M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                      insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                      insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                      cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                      realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
        bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold writeOffShortfall at h
  by_cases hs0 : (sf == 0) = true <;> simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨hr0.trans (eq_of_beq hs0).symm, Or.inl ⟨eq_of_beq hs0, c⟩⟩
  · cases allowBankrupt
    · obtain ⟨_, _, hk, _⟩ := (bind_ok_iff _ _ _ _ _).mp (by simpa using h)
      exact absurd hk (fun hk => (fail_ok_iff _ _ _ _).mp hk)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      have hmin := minU_toNat sf M.buffer
      generalize hcv : (if sf < M.buffer then sf else M.buffer) = cc at h
      have hcv' : cc = minU sf M.buffer := hcv.symm
      rw [← hcv'] at hmin ⊢
      have hne : sf ≠ 0 := fun hz => hs0 (by simp [hz])
      by_cases hcp : cc > 0 <;> simp only [hcp, ↓reduceIte] at h
      · ctx_peel h
        bd
        obtain ⟨D2, M2, c2, hD2, hM2, -, hsum, hbR, -⟩ := creditMarketFromLoser_core f cc _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        subst hD2 hM2
        refine ⟨hr0, Or.inr ⟨hne, rfl, _, _, c.trans c2, rfl, rfl, ?_, rfl, fun hs => by
          dsimp only at hbR
          exact creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩⟩
        unfold bucketSum
        dsimp only at hsum ⊢
        rw [toNat_sub_eq (by assumption)]
        omega
      · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        obtain rfl := u64_eq_zero_of_not_pos hcp
        exact ⟨hr0, Or.inr ⟨hne, rfl, _, _, c, by simp [minU_zero_left], by simp [minU_zero_left],
          by simp, by simp, fun hs => by simpa [minU_zero_left] using hs⟩⟩

/-! ### 10. `syncLegMargins` and exact `Σ` invariants -/
def effNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
    let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
    let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
      else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat
def newMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat else marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat
def lockRebal (oldLock newMm cap tlm : UInt64) : UInt64 × UInt64 × UInt64 :=
  if oldLock > newMm then (newMm, cap + (oldLock - newMm), tlm - (oldLock - newMm))
  else if newMm > oldLock then
    (if minU (newMm - oldLock) cap > 0
     then (oldLock + minU (newMm - oldLock) cap, cap - minU (newMm - oldLock) cap, tlm + minU (newMm - oldLock) cap)
     else (oldLock, cap, tlm))
  else (oldLock, cap, tlm)
def LockFacts (oldLock newMm cap tlm : UInt64) : Prop :=
  (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).2.2.toNat = cap.toNat + tlm.toNat ∧
  (lockRebal oldLock newMm cap tlm).2.2.toNat + oldLock.toNat = tlm.toNat + (lockRebal oldLock newMm cap tlm).1.toNat
theorem lockFacts_A {oldLock newMm cap tlm : UInt64} (hA : oldLock > newMm) (hle : (oldLock - newMm).toNat ≤ tlm.toNat)
    (hno : cap.toNat + (oldLock - newMm).toNat < 2 ^ 64) : LockFacts oldLock newMm cap tlm := by
  unfold LockFacts lockRebal
  simp only [hA, ↓reduceIte]
  have hsub := toNat_sub_eq (UInt64.le_iff_toNat_le.mp (Nat.le_of_lt hA))
  have hlt := UInt64.lt_iff_toNat_lt.mp hA
  rw [toNat_add_eq hno, toNat_sub_eq hle, hsub]
  omega
theorem lockFacts_C {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : ¬ newMm > oldLock) :
    LockFacts oldLock newMm cap tlm := by simp [LockFacts, lockRebal, hA, hB]
theorem lockFacts_B {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : newMm > oldLock)
    (hT : minU (newMm - oldLock) cap > 0) (hno : tlm.toNat + (minU (newMm - oldLock) cap).toNat < 2 ^ 64) :
    LockFacts oldLock newMm cap tlm := by
  have hm := minU_toNat (newMm - oldLock) cap
  have hsub := toNat_sub_eq (UInt64.le_iff_toNat_le.mp (Nat.le_of_lt hB))
  rw [hsub] at hm
  have hlt := UInt64.lt_iff_toNat_lt.mp hB
  have := oldLock.toNat_lt
  have := newMm.toNat_lt
  unfold LockFacts lockRebal
  simp only [hA, hB, hT, ↓reduceIte]
  rw [toNat_sub_eq (by omega), toNat_add_eq hno, toNat_add_eq (by rw [hm]; omega)]
  omega
theorem lockFacts_B0 {oldLock newMm cap tlm : UInt64} (hA : ¬ oldLock > newMm) (hB : newMm > oldLock)
    (hT : ¬ minU (newMm - oldLock) cap > 0) : LockFacts oldLock newMm cap tlm := by
  simp [LockFacts, lockRebal, hA, hB, hT]
theorem newMargin_toNat {L : Leg} {M : Market} {bps eff n0 newMm : UInt64} (heff : eff.toNat = effNat L M)
    (hq : n0.toNat = marginAdlFloorNat eff.toNat (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat M.markPrice.toNat bps.toNat M.minMm.toNat)
    (hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
            then M.minMm else n0) = newMm) : newMm.toNat = newMarginNat L M bps := by
  subst hNM
  unfold newMarginNat
  dsimp only
  rw [← heff, ← hq]
  have heq : ((L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true) ↔
      ((L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ n0.toNat < M.minMm.toNat) := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    rfl
  split <;> rename_i hc
  · rw [ite_eq_left (heq.mp hc)]
  · rw [ite_eq_right (fun x => hc (heq.mpr x))]
theorem tot_nat {tot old new : UInt64} (hn : (if tot ≥ old then tot - old else 0).toNat + new.toNat < 2 ^ 64)
    (hle : old.toNat ≤ tot.toNat) :
    ((if tot ≥ old then tot - old else 0) + new).toNat + old.toNat = tot.toNat + new.toNat := by
  have hg : tot ≥ old := UInt64.le_iff_toNat_le.mpr hle
  simp only [hg, ↓reduceIte] at hn ⊢
  u64_arith
private theorem effNat_eq_active {L : Leg} {M : Market} {eff : UInt64}
    (hq : eff.toNat = if (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true then
      (if (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = 0 then 0
       else if (if L.side = SIDE_LONG then M.oiLong else M.oiShort) ≥
         (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) then L.rawBasis.toNat
       else (L.rawBasis.toNat * (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat +
         (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat - 1) /
         (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
      else 0) : eff.toNat = effNat L M := by
  rw [hq]
  unfold effNat
  by_cases hf : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  · have hb : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = false := by rcases hf with h | h <;> simp [h]
    simp only [hf, hb, Bool.false_eq_true, ↓reduceIte]
  · have hb : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hf ⊢
      exact ⟨hf.1, Nat.pos_of_ne_zero fun hz => hf.2 (UInt64.toNat_inj.mp hz)⟩
    simp only [hf, hb, ↓reduceIte]
theorem syncLegMargins_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ∃ newMm newIm : UInt64, newMm.toNat = newMarginNat L M M.mmBps ∧ newIm.toNat = newMarginNat L M M.imBps ∧
      Ctx s s' d m p (legPtrAt p slotIdx) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
                 capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm ∧
      (L.cachedMm.toNat ≤ H.totalMm.toNat →
        ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm).toNat + L.cachedMm.toNat =
          H.totalMm.toNat + newMm.toNat) ∧
      (L.cachedIm.toNat ≤ H.totalIm.toNat →
        ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm).toNat + L.cachedIm.toNat =
          H.totalIm.toNat + newIm.toNat) ∧
      (∃ sm : SvmState, StackStep s sm 40) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold syncLegMargins at h
  dsimp only at h
  ctx_peel h
  bdn eff _ hkEff
  obtain ⟨hqEff, hs⟩ := activeEffQty_spec (hSp.mono (by omega)) hkEff
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  rw [e1, e2] at hqEff
  have hq0 := effNat_eq_active hqEff
  have c := c.stackOnly f hs.2.1
  ctx_peel h
  bdn newMm0 _ hkMm
  have hR : StackRoom _ 32 := MathSpecs.StackStep.room_after (need := 32) (k := 8) (hSp.mono (by omega)) hs.1
  obtain ⟨hq1, hs1⟩ := computeMarginWithAdlFloor_spec (hR.mono (by omega)) hkMm
  rw [e1, e2] at hq1
  have c := c.stackOnly f hs1.2.1
  have hR2 : StackRoom _ 16 := MathSpecs.StackStep.room_after (need := 16) (k := 16) hR hs1.1
  ctx_peel h
  bdn newIm0 _ hkIm
  obtain ⟨hq2, hs2⟩ := computeMarginWithAdlFloor_spec hR2 hkIm
  rw [e1, e2] at hq2
  have c := c.stackOnly f hs2.2.1
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newMm0 < M.minMm)) = true
    then M.minMm else newMm0) = newMm at h
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newIm0 < M.minMm)) = true
    then M.minMm else newIm0) = newIm at h
  ctx_peel h
  refine ⟨newMm, newIm, newMargin_toNat hq0 hq1 hNM, newMargin_toNat hq0 hq2 hNI, ?_⟩
  suffices hpair : Ctx _ s' d m p (legPtrAt p slotIdx) D M
      { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
               totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
               capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
               totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
      { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
               postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
               lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm from
    ⟨hpair.1, hpair.2, fun hle => tot_nat (by assumption) hle, fun hle => tot_nat (by assumption) hle,
      _, (hs.1.trans hs1.1).trans hs2.1⟩
  by_cases hA : L.lockedMm > newMm <;> simp only [hA, ↓reduceIte] at h
  · ctx_peel h
    fin
    exact ⟨by simpa only [lockRebal, hA, ↓reduceIte] using c, lockFacts_A hA (by assumption) (by assumption)⟩
  · by_cases hB : newMm > L.lockedMm <;> simp only [hB, ↓reduceIte] at h
    · ctx_peel h
      generalize hTU : (if newMm - L.lockedMm < H.capital then newMm - L.lockedMm else H.capital) = topUp at h
      have hmu : minU (newMm - L.lockedMm) H.capital = topUp := hTU
      by_cases hT : topUp > 0 <;> simp only [hT, ↓reduceIte] at h
      · ctx_peel h
        obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl h
        rw [c.rl] at r
        have c := c.wL f (by decide) (by decide) r w
        exact ⟨by simpa only [lockRebal, hA, hB, hmu, hT, ↓reduceIte] using c,
          lockFacts_B hA hB (hmu ▸ hT) (hmu ▸ by assumption)⟩
      · fin
        exact ⟨by simpa only [lockRebal, hA, hB, hmu, hT, ↓reduceIte] using c, lockFacts_B0 hA hB (hmu ▸ hT)⟩
    · fin
      exact ⟨by simpa only [lockRebal, hA, hB, ↓reduceIte] using c, lockFacts_C hA hB⟩
def legSum (f : Leg → UInt64) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum
abbrev sumCachedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedMm s p
abbrev sumCachedIm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedIm s p
abbrev sumLockedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.lockedMm s p
theorem sum_update (g g' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j, j < n → j ≠ i → g' j = g j) →
      ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hi hj
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hin : i = n
    · subst hin
      have : ((List.range i).map g').sum = ((List.range i).map g).sum := congrArg List.sum (List.map_congr_left
        fun j hjm => hj j (by have := List.mem_range.mp hjm; omega) (by have := List.mem_range.mp hjm; omega))
      omega
    · have := ih (by omega) (fun j hjl hne => hj j (by omega) hne)
      have := hj n (by omega) (fun e => hin e.symm)
      omega
theorem le_sum (g : Nat → Nat) (i : Nat) (hi : i < 8) : g i ≤ ((List.range 8).map g).sum := by
  have := sum_update g (fun j => if j = i then 0 else g j) i 8 hi (fun j _ hne => by simp [hne])
  simp at this
  omega
theorem ofNat_toNat' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
theorem legSum_ge (f : Leg → UInt64) (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ legSum f s p := by
  simpa only [UInt64.ofNat_toNat, legSum] using
    le_sum (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat hi
theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [ofNat_toNat' hj]
  exact hj
theorem ofNat_ne {j : Nat} {i : UInt64} (hj : j < 8) (hne : j ≠ i.toNat) : UInt64.ofNat j ≠ i :=
  fun e => hne (by rw [← e, ofNat_toNat' hj])
theorem legSum_upd (f : Leg → UInt64) {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    legSum f s' p + (f (Leg.read s (legPtrAt p i))).toNat =
      legSum f s p + (f (Leg.read s' (legPtrAt p i))).toNat := by
  have := sum_update (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat)
    (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat 8 hi
    (fun j hj hne => by rw [Ctx.other_leg pf hi (ofNat_lt8 hj) (ofNat_ne hj hne).symm c])
  unfold legSum
  simpa only [UInt64.ofNat_toNat] using this
theorem syncLegMargins_sums {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ((PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p →
      (PortfolioHeader.read s' p).totalMm.toNat = sumCachedMm s' p) ∧
    ((PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p →
      (PortfolioHeader.read s' p).totalIm.toNat = sumCachedIm s' p) ∧
    ((PortfolioHeader.read s p).totalLockedMm.toNat = sumLockedMm s p →
      (PortfolioHeader.read s' p).totalLockedMm.toNat = sumLockedMm s' p) ∧
    (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨newMm, newIm, -, -, c, hLF, hMt, hIt, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hsum (gf : Leg → UInt64) (oldTot newTot : UInt64)
      (hNew : newTot.toNat + (gf (Leg.read s (legPtrAt p slotIdx))).toNat =
        oldTot.toNat + (gf (Leg.read s' (legPtrAt p slotIdx))).toNat) (hT : oldTot.toNat = legSum gf s p) :
      newTot.toNat = legSum gf s' p := by
    have := legSum_upd gf pf hi c
    omega
  refine ⟨fun hT => c.rh ▸ hsum Leg.cachedMm _ _ (by rw [c.rl]; exact hMt (hT ▸ legSum_ge Leg.cachedMm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.cachedIm _ _ (by rw [c.rl]; exact hIt (hT ▸ legSum_ge Leg.cachedIm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.lockedMm _ _ (by rw [c.rl]; exact hLF.2) hT, c.rh ▸ hLF.1,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩

/-! ### 11. `settleFirewallLoss` -/
theorem ite_bind_unit {β : Type} (c : Prop) [Decidable c] (A : SolanaM Unit) (k : Unit → SolanaM β) :
    ((if c then A else pure ()) >>= k) = (if c then A >>= k else k ()) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  rfl
theorem sbind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s <;> rfl
theorem spure_bind {α β : Type} (a : α) (f : α → SolanaM β) : ((pure a : SolanaM α) >>= f) = f a := rfl
def burnStep (m : Ptr) (pb : UInt64) : SolanaM Unit :=
  if pb > 0 then (Market.sub_totalPosPnl m pb >>= fun _ => pure ()) else pure ()
def freeStep (p : Ptr) (freeCap fd : UInt64) : SolanaM Unit :=
  if fd > 0 then PortfolioHeader.set_capital p (freeCap - fd) else pure ()
def lockStep (p lp : Ptr) (legLock ld : UInt64) : SolanaM Unit :=
  if ld > 0 then
    (Leg.set_lockedMm lp (legLock - ld) >>= fun _ =>
      PortfolioHeader.sub_totalLockedMm p ld >>= fun _ => pure ())
  else pure ()
def capStep (d m : Ptr) (capDeb : UInt64) : SolanaM Unit :=
  if capDeb > 0 then (Dex.sub_totalCapital d capDeb >>= fun _ => creditMarketFromLoser d m capDeb) else pure ()
def sflModel (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) : SolanaM (UInt64 × UInt64) := do
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let sf ← writeOffShortfall d m (((loss - pb) - fd) - ld) ab
  capStep d m (fd + ld)
  return (posPnl - pb, sf)
theorem sfl_eq_model (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) :
    settleFirewallLoss d m p lp posPnl loss ab = sflModel d m p lp posPnl loss ab := by
  unfold settleFirewallLoss sflModel burnStep freeStep lockStep capStep
  simp only [ite_bind_unit, sbind_assoc, spure_bind]
theorem burnStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : burnStep m pb s = .ok () s1) :
    ∃ M', Ctx s0 s1 d m p lp D M' H L ∧ M' = { M with totalPosPnl := M.totalPosPnl - pb } ∧
      pb.toNat ≤ M.totalPosPnl.toNat := by
  unfold burnStep at h; by_cases hq : pb > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h; fin; exact ⟨_, c, rfl, by omega⟩
  · fin; obtain rfl := u64_eq_zero_of_not_pos hq; exact ⟨_, c, by simp, by simp⟩
theorem freeStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (freeCap fd : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hfc : freeCap = H.capital) (h : freeStep p freeCap fd s = .ok () s1) :
    ∃ H', Ctx s0 s1 d m p lp D M H' L ∧ H' = { H with capital := H.capital - fd } := by
  unfold freeStep at h; subst hfc; by_cases hq : fd > 0 <;> simp only [hq, ↓reduceIte] at h
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h; rw [c.rh] at r
    exact ⟨_, c.wH f (by decide) (by decide) r w, rfl⟩
  · fin; obtain rfl := u64_eq_zero_of_not_pos hq; exact ⟨_, c, by simp⟩
theorem lockStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (legLock ld : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hll : legLock = L.lockedMm) (h : lockStep p lp legLock ld s = .ok () s1) :
    ∃ H' L', Ctx s0 s1 d m p lp D M H' L' ∧ H' = { H with totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ (ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) := by
  unfold lockStep at h; subst hll; by_cases hq : ld > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h; fin; exact ⟨_, _, c, rfl, rfl, fun _ => by omega⟩
  · fin; obtain rfl := u64_eq_zero_of_not_pos hq; exact ⟨_, _, c, by simp, by simp, fun h => absurd h hq⟩
theorem capStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m capDeb s = .ok () s1) :
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧ capDeb.toNat ≤ D.totalCapital.toNat ∧
      D' = { D with totalCapital := D.totalCapital - capDeb,
                    totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') := by
  unfold capStep at h; by_cases hq : capDeb > 0 <;> simp only [hq, ↓reduceIte] at h
  · ctx_peel h; have hCap : capDeb.toNat ≤ D.totalCapital.toNat := by assumption
    obtain ⟨D2, M2, c2, hD2, hM2, -, hsum, hbR, -⟩ := creditMarketFromLoser_core f capDeb _ _ c.rd c.rm c.rh c.rl h
    subst hD2 hM2
    refine ⟨_, _, c.trans c2, hCap, rfl, rfl, ?_, rfl,
      fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩
    unfold bucketSum; dsimp only at hsum ⊢; rw [toNat_sub_eq hCap]; omega
  · fin; obtain rfl := u64_eq_zero_of_not_pos hq
    exact ⟨_, _, c, by simp, by simp [minU_zero_left], by simp [minU_zero_left], by simp, by simp,
      fun hs => by simpa [minU_zero_left] using hs⟩
theorem minU_zero_right (x : UInt64) : minU x 0 = 0 := by unfold minU; split <;> u64_arith
theorem writeOff_unified {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64)
    (allowBankrupt : Bool) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s1) :
    ret = sf ∧ (sf ≠ 0 → allowBankrupt = true) ∧ ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧
      D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                    totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                    totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                    insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                    insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                    cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                    realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') := by
  obtain ⟨hr, ⟨hz, c2⟩ | ⟨hne, hab, D', M', c2, hD, hM, hb, hv, hs⟩⟩ :=
    writeOffShortfall_spec f sf ret allowBankrupt s s1 c.rd c.rm c.rh c.rl h
  · subst hz
    exact ⟨hr, fun h => absurd rfl h, _, _, c.trans c2,
      by simp [minU_zero_left], by simp [minU_zero_left], by simp, rfl, id⟩
  · exact ⟨hr, fun _ => hab, _, _, c.trans c2, hD, hM, hb, hv, hs⟩
private theorem sub_minU_zero {x y : UInt64} (h : 0 < (x - minU x y).toNat) : y - minU x y = 0 := by
  have hm := minU_toNat x y
  have hle : (minU x y).toNat ≤ x.toNat := by omega
  have hy : (minU x y).toNat ≤ y.toNat := by omega
  rw [toNat_sub_eq hle, hm] at h
  exact UInt64.toNat_inj.mp (by rw [toNat_sub_eq hy, hm, UInt64.toNat_zero]; omega)
theorem settleFirewallLoss_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s') :
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    ret.1 = posPnl - pb ∧ ret.2 = ((loss - pb) - fd) - ld ∧ (ret.2 ≠ 0 → allowBankrupt = true) ∧
    pb.toNat ≤ M.totalPosPnl.toNat ∧ ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧
      H' = { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ D'.totalCapital = D.totalCapital - (fd + ld) ∧
      D'.vaultBalance = D.vaultBalance ∧ D'.totalRewards = D.totalRewards ∧ M'.totalPosPnl = M.totalPosPnl - pb ∧
      bucketSum D' = bucketSum D ∧ (Cons5 D → Cons5 D') ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0) := by
  intro pb fd ld
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h; unfold sflModel at h; dsimp only at h
  generalize hpb : (if loss < posPnl then loss else posPnl) = pb' at h; have hpbE : pb' = pb := hpb.symm; subst hpbE
  bd; obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f pb c hk; ctx_peel h
  generalize hfd : (if loss - pb < H.capital then loss - pb else H.capital) = fd' at h
  have hfdE : fd' = fd := hfd.symm
  subst hfdE
  bd; obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk; ctx_peel h
  generalize hld : (if (loss - pb) - fd < L.lockedMm then (loss - pb) - fd else L.lockedMm) = ld' at h
  have hldE : ld' = ld := hld.symm; subst hldE
  bd; obtain ⟨H3, L3, c, hH3, hL3, _⟩ := lockStep_spec f _ ld c rfl hk
  bd; obtain ⟨hret, hab, D2, M2, c, hD2, hM2, hb2, hv2, hs2⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd; obtain ⟨D3, M3, c, _, hD3, hM3, hb3, hv3, hs3⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hr0 hret hD2 hM2 hD3 hM3 hM1 hH2 hH3 hL3
  refine ⟨rfl, rfl, hab, hpbLe, _, _, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl, hb3.trans hb2,
    fun h5 => by unfold Cons5 at h5 ⊢; rw [hb3, hb2, hv3, hv2]; exact h5,
    fun hs => hs3 (hs2 (by unfold MktPnlSolvent at hs ⊢; dsimp only; rw [toNat_sub_eq hpbLe]; omega)), fun hne => ?_⟩
  have hsf : 0 < ((loss - pb - fd) - ld).toNat :=
    Nat.pos_of_ne_zero fun hz => hne (UInt64.toNat_inj.mp (by simpa using hz))
  have hld0 : L.lockedMm - ld = 0 := sub_minU_zero hsf
  have hle3 : ld.toNat ≤ ((loss - pb) - fd).toNat := by rw [minU_toNat]; exact Nat.min_le_left _ _
  rw [toNat_sub_eq hle3] at hsf
  exact ⟨by dsimp only; exact sub_minU_zero (Nat.pos_of_ne_zero fun hz => by rw [hz] at hsf; omega), hld0⟩

/-! ### 12. `settleAndRefreshLeg` -/
theorem storeU8_sp {q o : UInt64} {v : UInt8} {s s' : SvmState} (h : storeU8 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU8_stackSp h
theorem storeU64_sp {q o v : UInt64} {s s' : SvmState} (h : storeU64 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU64_stackSp h
theorem StackStep.of_sp {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k) (e : s2.stackSp = s1.stackSp) :
    StackStep s s2 k := PeelFrameAuto.StackStep.trans_sp_eq h e
def SpKeeps {α : Type} (m : SolanaM α) (k : Nat) : Prop := ∀ s a s', m s = .ok a s' → StackStep s s' k
theorem satAddGain_toNat (a pp tp : UInt64) :
    (satAddGain a pp tp).toNat + tp.toNat ≤ 2 ^ 64 - 1 ∧ (satAddGain a pp tp).toNat ≤ a.toNat := by
  unfold satAddGain; dsimp only; split <;> split <;> u64_arith
theorem creditSatGain_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rawGain r : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditSatGain m posPnl rawGain s = .ok r s') :
    let gain := satAddGain rawGain posPnl M.totalPosPnl
    r = posPnl + gain ∧ s'.stackSp = s.stackSp ∧ gain.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    Ctx s s' d m p lp D { M with totalPosPnl := M.totalPosPnl + gain } H L := by
  intro gain; have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditSatGain at h; getM Market.get_totalPosPnl_ok_iff; bd
  obtain ⟨r1, w1⟩ := Market.read_after_set_totalPosPnl _ _ _ _ f.vm hk; rw [c.rm] at r1
  have c := c.wM f (by decide) (by decide) r1 w1; obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, storeU64_sp hk, (satAddGain_toNat rawGain posPnl M.totalPosPnl).1, c⟩
theorem winner_direct_mkt_inv_s {M : Market} {pos : UInt64} (hI : MktGlobalInv M)
    (hpR : pos.toNat ≤ M.realizedPool.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } := by
  refine ⟨hI.1, hI.2.1, hI.2.2.1, ?_, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
  rcases hI.2.2.2.1 with hR | hF
  · rw [hR, UInt64.toNat_zero] at hpR
    exact Or.inl (UInt64.toNat_inj.mp (by rw [hR, toNat_sub_eq (by omega), UInt64.toNat_zero]; omega))
  · exact Or.inr hF
theorem fronted_mkt_inv_s {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - minU pos rPool,
                          insurance := M.insurance - (pos - minU pos rPool),
                          insFronted := M.insFronted + (pos - minU pos rPool),
                          cumFronted := M.cumFronted + (pos - minU pos rPool),
                          totalPosPnl := M.totalPosPnl - pos } := by
  subst hRP; have hmin := minU_toNat pos M.realizedPool
  refine ⟨hI.1, hI.2.1, hI.2.2.1, ?_, fun hb => by
    show M.insFronted + _ = 0; rw [hAv hb, UInt64.toNat_zero] at hg
    rw [sub_minU0_s (Nat.le_refl _) (by omega) (Or.inl rfl), hI.2.2.2.2.1 hb]; rfl, hI.2.2.2.2.2⟩
  show M.realizedPool - _ = 0 ∨ M.insFronted + _ = 0
  by_cases hx : (pos - minU pos M.realizedPool).toNat = 0
  · rcases hI.2.2.2.1 with hR | hF
    · exact Or.inl (by rw [hR, minU_zero_right]; rfl)
    · exact Or.inr (by rw [UInt64.toNat_inj.mp (hx.trans UInt64.toNat_zero.symm), hF]; rfl)
  · have hlt : (minU pos M.realizedPool).toNat < pos.toNat :=
      Nat.lt_of_not_le fun hge => hx (by rw [toNat_sub_eq (by omega)]; omega)
    exact Or.inl (sub_minU0_s (by omega) (Nat.le_refl _) (Or.inr rfl))
theorem winner_norm_rel {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret)
    (hm : ret = 0 → M.maxFrontBps = 0 → M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨ pos = 0) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) ∧
      MktRel D D2 M M2 := by
  rcases wo with ⟨-, c⟩ | ⟨hr0, hp, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id, MktRel.refl⟩
  · rcases hf with ⟨hle, hD, hM, hH⟩ | ⟨hD, hM, hH⟩ <;> subst hD hM hH
    · exact ⟨_, _, _, c, rfl, hb, hV, hsol, fun hI => winner_direct_mkt_inv_s hI (Nat.le_trans hp hle), rfl, rfl, rfl⟩
    · refine ⟨_, _, _, c, rfl, hb, hV, hsol, fun hI => ?_, rfl, rfl, rfl⟩
      by_cases hmb : M.maxFrontBps = 0
      · rcases hm hr0 hmb with hle | rfl
        · exact fronted_mkt_inv_s hI rfl (fun _ => rfl) ⟨by simpa using Nat.le_trans hp hle, Nat.le_refl _⟩
        · simpa [minU_zero_left] using hI
      · exact fronted_mkt_inv_s (totPnl := pos) (availIns := pos) hI rfl (fun h => absurd h hmb)
          ⟨by omega, Nat.le_refl _⟩
theorem winner_norm {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) := by
  rcases wo with ⟨-, c⟩ | ⟨-, -, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id⟩
  · refine ⟨D2, M2, H2, c, ?_, hb, hV, hsol⟩; rcases hf with ⟨-, -, -, hH⟩ | ⟨-, -, hH⟩ <;> rw [hH]
def FinOut (d m p lp : Ptr) (s1 s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r0 r : UInt64) : Prop :=
  r = r0 ∧ ∃ D' M' H' L', Ctx s1 s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧
    D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    (H.totalLockedMm.toNat = sumLockedMm s1 p → H'.totalLockedMm.toNat = sumLockedMm s' p) ∧ MktRel D D' M M'
def tailK (d m p slotIdx curSlot pp r0 : UInt64) : SolanaM UInt64 := do
  let x ← realizeWinnerPnl d m p pp; Leg.set_posPnl (legPtrAt p slotIdx) x
  syncLegMargins m p slotIdx curSlot; pure r0
theorem tailK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') : FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi; unfold tailK at h; bdn v s2 hk
  have hwo := realizeWinnerPnl_spec f pp v s1 s2 hD hM hH hL (hSp.mono (by omega)) hk
  obtain ⟨D2, M2, H2, c, hlk, hb, hV, hsol, hm⟩ :=
    winner_norm_rel hwo fun hr hm0 => hM ▸ realizeWinnerPnl_mf0 hk hr (hM ▸ hm0)
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk; bdn v3 s3 hk3
  obtain ⟨r1, w1⟩ := Leg.read_after_set_posPnl _ _ _ _ f.vl hk3; rw [c.rl] at r1
  have c := c.wL f (by decide) (by decide) r1 w1
  have hroom := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hst (storeU64_sp hk3)); bdn v4 s4 hk4
  obtain ⟨_, _, -, -, c', -, -, -, -⟩ := syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨-, -, hLk, -, -⟩ := syncLegMargins_sums pf hi curSlot s3 s4 hroom hk4
  obtain ⟨hr, hs4⟩ := (pure_ok_iff _ _ _ _).mp h; subst hs4
  refine ⟨hr, _, _, _, _, c.trans c', hb, hV, hsol, fun hT => ?_, hm⟩
  have hs := legSum_upd Leg.lockedMm pf hi c; rw [hL, c.rl] at hs; rw [c.rh] at hLk
  exact c'.rh ▸ hLk (by rw [hlk, hT]; unfold sumLockedMm at *; dsimp only at hs; omega)
def finK (d m p slotIdx curSlot kSide pp r0 : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p slotIdx) kSide; tailK d m p slotIdx curSlot pp r0
theorem finK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi; have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h; bdn v s2 hk; obtain ⟨r1, w1⟩ := Leg.read_after_set_entryK _ _ _ _ f.vl hk
  rw [c.rl] at r1; have c := c.wL f (by decide) (by decide) r1 w1
  obtain ⟨hr, D', M', H', L', c', hb, hV, hsol, hlk, hm⟩ :=
    tailK_spec pf hi curSlot pp r0 r s2 s' c.rd c.rm c.rh c.rl (StackRoom.of_sp_eq hSp (storeU64_sp hk)) hRW h
  refine ⟨hr, D', M', H', L', c.trans c', hb, hV, hsol, fun hT => ?_, hm⟩
  have hs := legSum_upd Leg.lockedMm pf hi c; rw [hL, c.rl] at hs
  exact hlk (by unfold sumLockedMm at *; dsimp only at hs ⊢; omega)
def PreOut (d m p lp : Ptr) (s s1 : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg) (g : Nat) : Prop :=
  Ctx s s1 d m p lp D1 M1 H1 L1 ∧ bucketSum D1 = bucketSum D ∧ D1.vaultBalance = D.vaultBalance ∧
  (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
  (L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
    H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat)
def MainConcl (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
    (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ Ctx s s1 d m p lp D1 M1 H1 L1 ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
    (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
      M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
    (MktPnlSolvent M1 → MktPnlSolvent M') ∧
    (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p) ∧ MktRel D D' M M'
theorem compose {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {s s1 s' : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader} {L L1 : Leg} {g : Nat} {r0 r : UInt64}
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hg : g ≤ M1.totalPosPnl.toNat - M.totalPosPnl.toNat)
    (pre : PreOut d m p (legPtrAt p slotIdx) s s1 D M H L D1 M1 H1 L1 g)
    (fin : FinOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 r0 r) (hm1 : MktRel D D1 M M1 := by exact MktRel.refl) :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H := by
  obtain ⟨c1, hb1, hV1, hsol1, hlk1⟩ := pre; obtain ⟨-, D', M', H', L', c2, hb2, hV2, hsol2, hlk2, hm2⟩ := fin
  refine ⟨D', M', H', L', s1, D1, M1, H1, L1, c1.trans c2, c1, hb2.trans hb1, hV2.trans hV1,
    fun hs => Nat.le_trans (hsol1 hs) (Nat.add_le_add_left hg _), hsol2, fun hT => ?_, hm1.trans hm2⟩
  have hs := legSum_upd Leg.lockedMm pf hi c1; rw [hL, c1.rl] at hs
  have hge := legSum_ge Leg.lockedMm s p hi; rw [hL] at hge
  apply hlk2; have := hlk1 (by unfold sumLockedMm legSum at *; omega); unfold sumLockedMm at *; omega
theorem ld_le (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by rw [minU_toNat]; omega
theorem lockRel_loss (ld lk tot : UInt64) (hld : ld.toNat ≤ lk.toNat) (h : lk.toNat ≤ tot.toNat) :
    (tot - ld).toNat + lk.toNat = tot.toNat + (lk - ld).toNat := by u64_arith
theorem settleFirewallLoss_mktRel {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    MktRel D (Dex.read s' d) M (Market.read s' m) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  dsimp only at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f _ c hk
  ctx_peel h
  bd
  obtain ⟨_, c, _⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  bd
  obtain ⟨_, _, c, _⟩ := lockStep_spec f _ _ c rfl hk
  bd
  obtain ⟨_, _, D2, M2, c, hD2, hM2, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨D3, M3, c, _, hD3, hM3, _⟩ := capStep_spec f _ c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  rw [c.rd, c.rm]
  have r1 : MktRel D D M M1 := by
    rw [hM1]
    exact ⟨fun hI => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩, rfl, rfl, rfl⟩
  have r2 : MktRel D D2 M1 M2 := by
    rw [hD2, hM2]
    exact ⟨fun hI => credit_mkt_inv_spec ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩,
      rfl, rfl, rfl⟩
  have r3 : MktRel D2 D3 M2 M3 := by
    rw [hD3, hM3]
    exact ⟨fun hI => credit_mkt_inv_spec hI, rfl, rfl, rfl⟩
  exact r1.trans (r2.trans r3)
private theorem mktRel_totPnl {D : Dex} {M : Market} {x : UInt64} :
    MktRel D D M { M with totalPosPnl := M.totalPosPnl + x } :=
  ⟨fun hI => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩, rfl, rfl, rfl⟩
theorem settleAndRefreshLeg_core {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H ∧ (rr ≠ 0 → ab = true) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  let zg (c0 : Ctx s s d m p (legPtrAt p slotIdx) D M H L)
      (hF : FinOut d m p (legPtrAt p slotIdx) s s' D M H 0 rr) :
      MainConcl d m p (legPtrAt p slotIdx) s s' D M H ∧ (rr ≠ 0 → ab = true) :=
    ⟨compose pf hi hL (Nat.zero_le _) ⟨c0, rfl, rfl, fun hs => by unfold MktPnlSolvent at hs; omega,
      fun _ => by omega⟩ hF MktRel.refl, fun hne => absurd hF.1 hne⟩
  unfold settleAndRefreshLeg at h
  dsimp only at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by unfold POS_SCALE K_SCALE; decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    by_cases hg : kS > L.entryK <;> simp only [hg, ↓reduceIte] at h
    · bdn rg sA hk1
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨-, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hst := StackStep.of_sp hstep.1 hspB
      have hF := finK_spec pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (MathSpecs.StackStep.room_after hSp hst) hRW h
      have hga := satAddGain_toNat rg L.posPnl M.totalPosPnl
      have htp : M.totalPosPnl.toNat + (satAddGain rg L.posPnl M.totalPosPnl).toNat < 2 ^ 64 := by
        have := hga.1
        omega
      refine ⟨compose pf hi hL (g := (satAddGain rg L.posPnl M.totalPosPnl).toNat)
        (by dsimp only; rw [toNat_add_eq htp]; omega)
        ⟨c, rfl, rfl, fun hs => ?_, fun _ => by omega⟩ hF mktRel_totPnl, fun hne => absurd hF.1 hne⟩
      unfold MktPnlSolvent at hs
      dsimp only
      rw [toNat_add_eq htp]
      omega
    · by_cases hl : L.entryK > kS <;> simp only [hl, ↓reduceIte] at h
      · bdn loss sA hk1
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        have hspB := hSF _ _ _ _ _ hk2
        obtain ⟨hx1, hx2, hab, hpb, D1, M1, H1, L1, cB, hH1, hL1, -, hV, -, hMp, hb5, -, hsol, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have hm1 := settleFirewallLoss_mktRel f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        rw [cB.rd, cB.rm] at hm1
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 hspB
        have hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
            H1.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L1.lockedMm.toNat :=
          fun hle => by subst hH1 hL1; exact lockRel_loss _ _ _ (ld_le _ _) hle
        have mkFin {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p slotIdx) D1 Mx H1 L1)
            (hmC : MktRel D D1 M Mx) (e1 : Mx.totalPosPnl = M1.totalPosPnl)
            (e2 : Mx.insFronted = M1.insFronted) (e3 : Mx.realizedPool = M1.realizedPool)
            (hstC : StackStep s sC 8) (h' : finK d m p slotIdx curSlot kS x.fst x.snd sC = .ok rr s') :
            MainConcl d m p (legPtrAt p slotIdx) s s' D M H ∧ (rr ≠ 0 → ab = true) := by
          have hF := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' cC.rd cC.rm cC.rh cC.rl
            (MathSpecs.StackStep.room_after hSp hstC) hRW h'
          refine ⟨compose pf hi hL (Nat.zero_le _) ⟨cC, hb5, hV, fun hs => ?_, hlock⟩ hF hmC,
            fun hne => hab (hF.1 ▸ hne)⟩
          have := hsol hs
          unfold MktPnlSolvent at this
          rw [e1, e2, e3]
          omega
        by_cases hs : x.snd > 0 <;> simp only [hs, ↓reduceIte] at h
        · ctx_peel h
          by_cases hw : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true <;>
            simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
          · setM Market.read_after_set_status
            exact mkFin c (hm1.trans ⟨fun hI => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
              fun hw => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from hw) (by decide)⟩, rfl, rfl, rfl⟩)
              rfl rfl rfl (StackStep.of_sp hst (storeU8_sp hk)) h
          · exact mkFin c hm1 rfl rfl rfl hst h
        · exact mkFin c hm1 rfl rfl rfl hst h
      · exact zg c (finK_spec pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h)
  · exact zg c (tailK_spec pf hi curSlot _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h)
theorem settleAndRefreshLeg_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    (∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
      (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
        M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
      (MktPnlSolvent M1 → MktPnlSolvent M') ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)) ∧
    (rr ≠ 0 → ab = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV, hs1, hs2, hlk, _⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  refine ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV, fun h5 => ?_, hs1, hs2, hlk⟩, hab,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
  unfold Cons5 at *
  rw [hb, hV]
  exact h5
end Percolator.Core.Kernels.Specs

namespace Percolator.Verify.KernelSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
def AccMemUnchanged (s s' : SvmState) : Prop := memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)
theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s := memEqOutside_refl s.mem _
theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState} (h12 : AccMemUnchanged s1 s2) (h23 : AccMemUnchanged s2 s3) :
    AccMemUnchanged s1 s3 := memEqOutside_trans h23 h12
theorem AccMemUnchanged.to_memStackOr {s s' : SvmState} {R : UInt64 → Prop} (h : AccMemUnchanged s s') :
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ R x) := DoStep.memEqOutside_union_left h
theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat} (h : MathSpecs.StackStep s1 s2 k1) (hle : k1 ≤ k2) :
    MathSpecs.StackStep s1 s2 k2 := ⟨by have := h.1; omega, h.2⟩
theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := SvmPeel.bind_loadU32_ok h
theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α} {r : α}
    {s s' : SvmState} (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h ⊢
  · rcases h with ⟨⟨⟩, s1, h1, h2⟩
    exact ⟨s1, h1, h2⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩
theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
  · exact h
  · exact h
end Percolator.Verify.KernelSpecs
