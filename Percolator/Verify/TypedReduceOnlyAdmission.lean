import Percolator.Verify.PureTradeCore
import Percolator.Verify.TypedCompanionSuite
import LeanSVM.Verify.Hygiene

/-!
# Reduce-only admission (issue #90)

Core side: the pure model `PureTradeCore.tcClose` whose only margin stage is `imAfterClose`.
Matcher side: the compiled `oracleAmmQuoteBody`, through `oracleAmm_nonReducing_clamp_exact`.
Scope notes: the matcher result is backward (it assumes the quote returned `.ok`). Non-rejection is not proved.
The Core theorem is exact: off-mark closes still gate the worse-priced side. IM/MM monotonicity is `≤`, not `<`.
-/

namespace Percolator.Verify.TypedReduceOnlyAdmission

open Percolator.Verify.PureTradeCore LeanSVM LeanSVM.Input LeanSVM.Verify
open Percolator.Verify.TypedCompanionSuite Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter

/-! ### Core: the close margin gate -/

/-- Exact characterisation of Core's close margin stage (`mode = 1`, `imAfterClose`). -/
theorem imAfterClose_iff (e : Env) (px : Nat) (w : World) :
    imAfterClose e px w = some w ↔ px = 0 ∨ px = (w.mkts e.j).markPrice ∨
      ((w.mkts e.j).markPrice < px ∧ imOk e.cur w.pb = true) ∨
      (px < (w.mkts e.j).markPrice ∧ imOk e.cur w.pa = true) := by
  unfold imAfterClose requireIm World.pfl
  by_cases h0 : px = 0
  · simp [h0]
  by_cases hm : px = (w.mkts e.j).markPrice
  · simp [hm]
  by_cases hl : (w.mkts e.j).markPrice < px
  · simp [h0, hm, hl]
    intro h
    omega
  · have : px < (w.mkts e.j).markPrice := by omega
    simp [h0, hm, hl, this]

/-- **Requirement 1 (gate).** A reducing close at the mark (or with no price) is admitted by Core's margin
    stage for ANY portfolio state: no `imOk` premise, so `equity < IM` does not block it. -/
theorem core_reducing_trade_passes_margin (e : Env) (px : Nat) (w : World)
    (hpx : px = 0 ∨ px = (w.mkts e.j).markPrice) : imAfterClose e px w = some w :=
  (imAfterClose_iff e px w).2 (by omega)

/-- Off-mark: the long seller (`pa`) is never gated when it sells at or above mark. Only the buyer's `imOk` is. -/
theorem core_seller_ungated_at_or_above_mark (e : Env) (px : Nat) (w : World)
    (hpx : (w.mkts e.j).markPrice ≤ px) (hb : px ≠ 0 → px ≠ (w.mkts e.j).markPrice → imOk e.cur w.pb = true) :
    imAfterClose e px w = some w := by
  refine (imAfterClose_iff e px w).2 ?_
  by_cases h0 : px = 0
  · exact Or.inl h0
  by_cases hm : px = (w.mkts e.j).markPrice
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, hb h0 hm⟩))

/-! ### Core: reduction never raises margin -/

theorem mulDivCeil_mono {a b : Nat} (h : a ≤ b) (x d : Nat) : mulDivCeil a x d ≤ mulDivCeil b x d :=
  Nat.div_le_div_right (by have := Nat.mul_le_mul_right x h
                           omega)

theorem marginReq_mono {a b : Nat} (h : a ≤ b) (mark bps : Nat) : marginReq a mark bps ≤ marginReq b mark bps := by
  unfold marginReq
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact mulDivCeil_mono (mulDivCeil_mono h _ _) _ _

theorem marginFloor_mono {a b : Nat} (h : a ≤ b) (mark bps fl : Nat) :
    marginFloor a mark bps fl ≤ marginFloor b mark bps fl := by
  have := marginReq_mono h mark bps
  unfold marginFloor
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    by_cases c1 : marginReq a mark bps < fl
    · by_cases c2 : marginReq b mark bps < fl
      · simp only [c1, c2, ↓reduceIte, Nat.le_refl]
      · simp only [c1, c2, ↓reduceIte]
        omega
    · by_cases c2 : marginReq b mark bps < fl
      · simp only [c1, c2, ↓reduceIte]
        omega
      · simp only [c1, c2, ↓reduceIte]
        exact this

theorem legEff_mono (m : PureMarket) {l l' : PureLeg} (hs : l'.side = l.side ∨ l'.side = 0)
    (hr : l'.rawBasis ≤ l.rawBasis) : legEff m l' ≤ legEff m l := by
  unfold legEff
  by_cases h0 : l'.side = 0
  · have h1 : (l'.side = 0 ∨ l'.rawBasis = 0) := Or.inl h0
    simp only [h1, ↓reduceIte]
    exact Nat.zero_le _
  have hs' : l'.side = l.side := hs.resolve_right h0
  rw [hs']
  by_cases h2 : l.side = 0 ∨ l'.rawBasis = 0
  · simp only [h2, ↓reduceIte]
    exact Nat.zero_le _
  · have h3 : ¬(l.side = 0 ∨ l.rawBasis = 0) := by omega
    simp only [h2, h3, ↓reduceIte]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hr)

theorem floor_mono {P' P : Prop} [Decidable P] [Decidable P'] {x x' fl : Nat} (hx : x' ≤ x) (hP : P' → P) :
    (if P' ∧ x' < fl then fl else x') ≤ (if P ∧ x < fl then fl else x) := by
  by_cases a : P' ∧ x' < fl
  · have a1 := a.1
    have a2 := a.2
    by_cases b : P ∧ x < fl
    · simp only [a1, a2, b.1, b.2, and_self, ↓reduceIte, Nat.le_refl]
    · have : ¬x < fl := fun hx' => b ⟨hP a1, hx'⟩
      simp only [a1, a2, b, and_self, ↓reduceIte]
      omega
  · by_cases b : P ∧ x < fl
    · have := b.2
      simp only [a, b.1, b.2, and_self, ↓reduceIte]
      omega
    · simp only [a, b, ↓reduceIte]
      exact hx

/-- Fixed-market monotonicity in the `PureTradeCore` model: a reduction (same side with smaller `rawBasis`, or a
    transition to `SIDE_FLAT`, `side = 0`) never raises the leg's new MM or IM, and `rawBasis = 0` gives `0`.
    The market `m` is held fixed, and the compiled Core recomputes ADL (`effQtyCeil`, `adlDustMargin`). -/
theorem reduction_lowers_margin (m : PureMarket) {l l' : PureLeg} (hs : l'.side = l.side ∨ l'.side = 0)
    (hr : l'.rawBasis ≤ l.rawBasis) :
    newMmOf m l' ≤ newMmOf m l ∧ newImOf m l' ≤ newImOf m l ∧
      (l'.rawBasis = 0 → newMmOf m l' = 0 ∧ newImOf m l' = 0) := by
  have e := legEff_mono m hs hr
  have mm := marginFloor_mono e m.markPrice m.mmBps m.minMm
  have im := marginFloor_mono e m.markPrice m.imBps m.minMm
  have hP : (l'.side ≠ 0 ∧ 0 < l'.rawBasis) → (l.side ≠ 0 ∧ 0 < l.rawBasis) :=
    fun h => ⟨by rcases hs with hs | hs
                 · exact hs ▸ h.1
                 · exact absurd hs h.1, by omega⟩
  refine ⟨floor_mono mm hP, floor_mono im hP, fun h0 => ?_⟩
  · have : legEff m l' = 0 := by simp [legEff, h0]
    simp [newMmOf, newImOf, this, marginFloor, h0]

/-- No-ADL exactness (`oi = rMkt`): reducing `0 < qty ≤ rLeg ≤ rMkt` shrinks the leg's `rawBasis` by exactly `qty`. -/
theorem core_close_red_exact {rMkt rLeg qty : Nat} (hq : 0 < qty) (hl : qty ≤ rLeg) (hm : rLeg ≤ rMkt) :
    sideCapAndRed rMkt rMkt rLeg qty = some qty := by
  have hl0 : 0 < rLeg := by omega
  have hm0 : 0 < rMkt := by omega
  have h1 : qty ≤ rMkt := Nat.le_trans hl hm
  unfold sideCapAndRed proportionalRawRed
  by_cases hf : qty = rLeg
  · subst hf
    simp [hl0, hm0, h1]
  · have hne : rMkt ≠ 0 := by omega
    simp [hf, hne, Nat.min_eq_left hl, hq, hl, hm, h1, hl0, hm0]

/-! ### Matcher: reducing fills are sized exactly -/

/-- `oracleAmmQuoteBody`'s own reducing predicate: AMM leg `invSlot` holds inventory opposed to the taker. -/
def AmmReducing (s : SvmState) (portfolio : Ptr) (invSlot : UInt64) (mode takerLong : UInt8) : Prop :=
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  ((buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)) = true

/-- AMM inventory (`rawBasis`) of leg `invSlot`. -/
def ammInvOf (s : SvmState) (portfolio : Ptr) (invSlot : UInt64) : Nat :=
  (if invSlot < MAX_LEGS then
    s.readU64 (portfolio + PflOff.headerSize + invSlot * PflOff.legStride + LegOff.rawBasis) else 0).toNat

section Matcher

variable {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
  {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
  (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
    mode takerLong ramp s = .ok () t)
include hSpan hMark h

/-- **Requirement 2.** If the quote returned `.ok` and the fill is inventory-reducing, the quote body applies
    no #59 entry cap, ramp/pause/exit gate or toxic/vol surcharge to the quantity: the written fill is
    exactly `min maxQty maxFillQty inv`, positive, and equals the request whenever `req ≤ maxFillQty` and
    `req ≤ inv`. A request of exactly `inv` closes the AMM leg to `inv - qty = 0`.
    This is a backward sizing characterisation of successful reducing quotes: success of the quote is a
    hypothesis. Forward non-rejection is not proved (mode 4 also checks the ADL ramp guard). -/
theorem oracleAmm_reducing_fill_admitted : ∃ maxFillState, AmmFeedAccepted slot feed maxFillState ∧
    ∃ invSlot, findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      (AmmReducing s portfolio invSlot mode takerLong →
        let cap := (maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
        let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
        let inv := ammInvOf s portfolio invSlot
        0 < qty ∧ qty = min (min maxQty.toNat cap) inv ∧
          (maxQty.toNat ≤ cap → maxQty.toNat ≤ inv → qty = maxQty.toNat) ∧
          (maxQty.toNat = inv → inv ≤ cap → qty = inv ∧ inv - qty = 0)) := by
  obtain ⟨st, hf, invSlot, ds, ad, dl, hSlot, _, hb⟩ := oracleAmm_nonReducing_clamp_exact hSpan hMark h
  refine ⟨st, hf, invSlot, hSlot, fun hr => ?_⟩
  obtain ⟨_, _, _, hRed, _⟩ := hb
  have hr' : (let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)) = true := hr
  obtain ⟨hq, hpos⟩ := hRed hr'
  simp only [ammInvOf]
  refine ⟨hpos, hq, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · omega
  · omega

end Matcher

/-! ### Frame: the clock/feed/confidence chain leaves memory at or above `STACK_MEM_HI` unchanged -/

open LeanSVM.Math in
theorem getClock_mem_eq {r : UInt64 × UInt64} {s s' : SvmState} (hSp : 40 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : getClockSlotAndTs s = .ok r s') :
    MathSpecs.StackStep s s' 40 ∧ ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold getClockSlotAndTs at h
  svm_symexec h
  refine ⟨hstack, fun x hx => hframe.mem x ?_⟩
  unfold MathSpecs.StackStep at hstack
  simp only [SymExec.WSpan, not_or]
  have := x.toNat_lt
  have := buf.toNat_lt
  omega

theorem divU128_pure {hi lo d r : UInt64} {s s' : SvmState} (h : divU128By64 hi lo d s = .ok r s') : s' = s := by
  unfold divU128By64 at h
  svm_symexec +split h
  all_goals exact hpost

theorem divU128Ceil_pure {hi lo d r : UInt64} {s s' : SvmState} (h : divU128By64Ceil hi lo d s = .ok r s') :
    s' = s := by
  unfold divU128By64Ceil at h
  svm_symexec +split h using [divU128_pure]
  all_goals first | exact hpost | exact hs₁

theorem scale64_pure {v n r : UInt64} {s s' : SvmState} (h : scaleU64ToE6 v n s = .ok r s') : s' = s := by
  unfold scaleU64ToE6 at h
  svm_symexec +split h
  all_goals exact hpost

theorem scale64Ceil_pure {v n r : UInt64} {s s' : SvmState} (h : scaleU64ToE6Ceil v n s = .ok r s') : s' = s := by
  unfold scaleU64ToE6Ceil at h
  svm_symexec +split h using [scale64_pure]
  all_goals first | exact hpost | exact hs₁

theorem scale128_pure {hi lo n r : UInt64} {s s' : SvmState} (h : scaleU128ToE6 hi lo n s = .ok r s') : s' = s := by
  unfold scaleU128ToE6 at h
  svm_symexec +split h using [scale64_pure, divU128_pure]
  all_goals first | exact hpost | exact hs₁

theorem parse_pure {feed : AccountView} {k o f : Ptr} {ft : UInt8} {pin st : Bool} {ma cs ct : UInt64}
    {r : UInt64 × UInt64} {s s' : SvmState}
    (h : parseOracleFeed feed k o f ft pin st ma cs ct s = .ok r s') : s' = s := by
  unfold parseOracleFeed at h
  svm_symexec +split h using [scale64_pure, scale64Ceil_pure, scale128_pure, divU128_pure, divU128Ceil_pure]
  all_goals first
    | exact hpost
    | exact hs₁
    | exact (scale64Ceil_pure hscaleU64ToE6Ceil).trans hs₁
    | exact (scale128_pure hscaleU128ToE6).trans hs₁
    | exact (divU128Ceil_pure hdivU128By64Ceil).trans hs₁
    | cases h

theorem feedChain_mem_eq {slot : Ptr} {feed : AccountView} {s st : SvmState}
    (hSp : 48 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hA : AmmFeedAcceptedFrom s slot feed st) : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x := by
  obtain ⟨bp, ap, cs, ct, fp, cf, mc, hc, hp, hm, -⟩ := hA
  obtain ⟨hb, hcm⟩ := getClock_mem_eq (by omega) hHi hc
  unfold MathSpecs.StackStep at hb
  obtain rfl := parse_pure hp
  intro x hx
  have hmd := (Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hm).2.2.2 x (Or.inr (by
    rw [UInt64.le_iff_toNat_le]
    omega))
  rw [hmd, hcm x hx]

/-! ### Composition -/

/-- **Requirement 3** (long taker, full close `pos ≤ inv` at mark or `px = 0`). Given the quote returned `.ok`
    and the fill is reducing, with `qty` the matcher's written quantity, `px` its written execution price,
    `pos` the long taker's Core leg `(w.leg e true).rawBasis`, and no ADL on the long side (`oiLong = rawBasisLong`):
    (1) the matcher writes `qty = pos`, so `0 < qty ≤ maxQty`
    (2) at `px = 0` or `px = mark`, Core's margin stage admits the close with no `imOk` premise
    (3) Core's leg reduction on the market's long side is exactly `qty`, leaving `pos - qty = 0`.
    The AMM slot's `maxFillQty` is unchanged by the clock/feed/confidence steps (`feedChain_mem_eq`), given
    stack room and `hSlotMem` (the slot field lies at or above `STACK_MEM_HI`, without wrap).
    The partial case `pos > inv`, off-mark post-spread closes, short takers, and Op 23 price/limit guards are
    outside this theorem's scope. -/
theorem trader_reducing_close_admitted_core_and_matcher
    {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
    {ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (_hMark : 0 < mark)
    (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
      1 1 ramp s = .ok () t)
    (e : Env) (w : World) (pos : Nat) (hpos : maxQty.toNat = pos) (hLeg : (w.leg e true).rawBasis = pos)
    (hNoAdl : (w.mkts e.j).oiLong = (w.mkts e.j).rawBasisLong)
    (hPosMkt : pos ≤ (w.mkts e.j).rawBasisLong)
    (invSlot : UInt64) (hSlot : findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s)
    (hRed : AmmReducing s portfolio invSlot 1 1)
    (hInv : pos ≤ ammInvOf s portfolio invSlot)
    (hStk : 48 ≤ s.stackSp.toNat) (hStkHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSlotMem : STACK_MEM_HI.toNat ≤ (slot + AmmSlotOff.maxFillQty).toNat ∧
      (slot + AmmSlotOff.maxFillQty).toNat + 8 ≤ 2 ^ 64)
    (hCap : pos ≤ (s.readU64 (slot + AmmSlotOff.maxFillQty)).toNat)
    (hpx : (t.readU64 (d + AmmOff.quotesBase)).toNat = 0 ∨
      (t.readU64 (d + AmmOff.quotesBase)).toNat = (w.mkts e.j).markPrice) :
    (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat = pos ∧ 0 < pos ∧ pos ≤ maxQty.toNat ∧
      imAfterClose e (t.readU64 (d + AmmOff.quotesBase)).toNat w = some w ∧
      sideCapAndRed (w.mkts e.j).oiLong (w.mkts e.j).rawBasisLong (w.leg e true).rawBasis
        (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        some (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat ∧
      (w.leg e true).rawBasis - (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat = 0 := by
  obtain ⟨st, iS, hf, hS, hq⟩ := oracleAmm_reducing_clamp_exact_from hSpan h
  have hiS : iS = invSlot := by
    have := hS.symm.trans hSlot
    simpa using this
  subst hiS
  obtain ⟨hq3, hq0⟩ := hq hRed
  have hSame : st.readU64 (slot + AmmSlotOff.maxFillQty) = s.readU64 (slot + AmmSlotOff.maxFillQty) :=
    readU64_eq_of_mem_agree hSlotMem.2 fun x hx =>
      feedChain_mem_eq hStk hStkHi hf x (Nat.le_trans hSlotMem.1 hx.1)
  rw [hSame] at hq3
  have hqe : (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat = pos := by
    unfold ammInvOf at hInv
    omega
  rw [hqe, hLeg, hNoAdl]
  refine ⟨rfl, by omega, by omega, core_reducing_trade_passes_margin e _ w hpx, ?_, by omega⟩
  exact core_close_red_exact (by omega) (by omega) hPosMkt

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyAdmission."

end Percolator.Verify.TypedReduceOnlyAdmission
