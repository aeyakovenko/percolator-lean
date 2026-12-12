import Percolator.Verify.TypedReduceOnlyForwardStep

/-!
Constructive forward existence of the REAL `oracleAmmQuoteBody` on an inventory-reducing quote, and its
composition with Core's reduce-only margin admission.
-/

namespace Percolator.Verify.TypedReduceOnlyForward

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.PureTradeCore Percolator.Verify.TypedCompanionSuite
open Percolator.Verify.TypedReduceOnlyAdmission Percolator.Verify.TypedReduceOnlyForwardPrefix
open Percolator.Verify.TypedReduceOnlyForwardStep LeanSVM.Verify.ExecAuto

/-- The exact reducing quantity, expressed without word arithmetic. -/
def execQty (reqQty maxFillQty oppInv : Nat) : Nat := min (min reqQty maxFillQty) oppInv

theorem reducing_quantity (reqQty maxFillQty oppInv : UInt64)
    (hr : 0 < reqQty.toNat) (hc : 0 < maxFillQty.toNat) (hi : 0 < oppInv.toNat) :
    let raw := if reqQty < maxFillQty then reqQty else maxFillQty
    let fill := if raw > oppInv then oppInv else raw
    0 < fill.toNat ∧ fill.toNat = execQty reqQty.toNat maxFillQty.toNat oppInv.toNat ∧
      fill ≤ oppInv :=
  reducing_clamp reqQty maxFillQty oppInv hr hc hi

theorem reducing_quantity_full_fill (reqQty maxFillQty oppInv : Nat)
    (h : reqQty ≤ maxFillQty ∧ reqQty ≤ oppInv) :
    execQty reqQty maxFillQty oppInv = reqQty := by
  unfold execQty
  omega

private theorem word_of_value (q : UInt64) (n : Nat) (h : q.toNat = n) :
    q = UInt64.ofNat n := by
  rw [← h]
  exact UInt64.ofNat_toNat.symm

theorem mulDiv64_exact_word (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s =
        .ok (UInt64.ofNat (floorMulDiv a.toNat b.toNat d.toNat)) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨q, t, run, value, step, frame⟩ := mulDiv64_exists a b d s hd bound room
  rw [word_of_value q _ value] at run
  exact ⟨t, run, step, frame⟩

theorem mulDiv64Ceil_exact_word (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (bound : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ t, LeanSVM.Math.mulDiv64Ceil a b d s =
        .ok (UInt64.ofNat (ceilMulDiv a.toNat b.toNat d.toNat)) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨q, t, run, value, _, step, frame, _⟩ :=
    mulDiv64Ceil_succeeds_full a b d s hd bound room
  rw [word_of_value q _ value] at run
  refine ⟨t, run, step, ?_⟩
  exact fun x hx => frame x (fun h => hx (Or.inl h))

/-- The raw reducing-price arithmetic, with the already computed reference price as input. -/
def reducingRawPrice (buying : Bool) (refP skewBps redSp : UInt64) : SolanaM UInt64 := do
  if skewBps ≥ redSp then
    let dlt ← LeanSVM.Math.mulDiv64 refP (skewBps - redSp) BPS_DEN
    if buying then
      pure (if refP > dlt then refP - dlt else 1)
    else
      checkedAdd64 refP dlt
  else
    let dlt ← LeanSVM.Math.mulDiv64Ceil refP (redSp - skewBps) BPS_DEN
    if buying then
      checkedAdd64 refP dlt
    else
      pure (if refP > dlt then refP - dlt else 1)

def reducingDelta (refP skewBps redSp : UInt64) : Nat :=
  if skewBps ≥ redSp then
    floorMulDiv refP.toNat (skewBps - redSp).toNat BPS_DEN.toNat
  else
    ceilMulDiv refP.toNat (redSp - skewBps).toNat BPS_DEN.toNat

def reducingAdds (buying : Bool) (skewBps redSp : UInt64) : Bool :=
  if skewBps ≥ redSp then !buying else buying

def reducingRawValue (buying : Bool) (refP skewBps redSp : UInt64) : UInt64 :=
  let dlt := UInt64.ofNat (reducingDelta refP skewBps redSp)
  if reducingAdds buying skewBps redSp then refP + dlt
  else if refP > dlt then refP - dlt else 1

/-- Explicit division and addition bounds suffice for all four reducing-price branches. -/
theorem reducingRawPrice_exists (buying : Bool) (refP skewBps redSp : UInt64) (s : SvmState)
    (bound : reducingDelta refP skewBps redSp < 2 ^ 64)
    (addBound : reducingAdds buying skewBps redSp = true →
      refP.toNat + reducingDelta refP skewBps redSp < 2 ^ 64)
    (room : StackRoom s 8) :
    ∃ t, reducingRawPrice buying refP skewBps redSp s =
        .ok (reducingRawValue buying refP skewBps redSp) t ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  have hd : BPS_DEN ≠ 0 := by decide
  by_cases hr : skewBps ≥ redSp
  · have hb : floorMulDiv refP.toNat (skewBps - redSp).toNat BPS_DEN.toNat < 2 ^ 64 := by
      simpa only [reducingDelta, hr, ↓reduceIte] using bound
    obtain ⟨t, run, step, frame⟩ := mulDiv64_exact_word refP (skewBps - redSp) BPS_DEN s hd hb room
    refine ⟨t, ?_, step, frame⟩
    cases buying
    · have ha := addBound (by simp only [reducingAdds, hr, ↓reduceIte, Bool.not_false])
      have hn : (UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat =
          reducingDelta refP skewBps redSp := Nat.mod_eq_of_lt bound
      have add := checkedAdd64_exists refP (UInt64.ofNat (reducingDelta refP skewBps redSp)) t
        (by rw [hn]
            exact ha)
      simpa only [reducingRawPrice, reducingRawValue, reducingAdds, reducingDelta,
        hr, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bind.bind, SolanaM.bind, run] using add
    · simp only [reducingRawPrice, reducingRawValue, reducingAdds, reducingDelta,
        hr, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bind.bind, SolanaM.bind, run]
      rfl
  · have hb : ceilMulDiv refP.toNat (redSp - skewBps).toNat BPS_DEN.toNat < 2 ^ 64 := by
      simpa only [reducingDelta, hr, ↓reduceIte] using bound
    obtain ⟨t, run, step, frame⟩ := mulDiv64Ceil_exact_word refP (redSp - skewBps) BPS_DEN s hd hb room
    refine ⟨t, ?_, step, frame⟩
    cases buying
    · simp only [reducingRawPrice, reducingRawValue, reducingAdds, reducingDelta,
        hr, ↓reduceIte, Bool.false_eq_true, Bind.bind, SolanaM.bind, run]
      rfl
    · have ha := addBound (by simp only [reducingAdds, hr, ↓reduceIte])
      have hn : (UInt64.ofNat (reducingDelta refP skewBps redSp)).toNat =
          reducingDelta refP skewBps redSp := Nat.mod_eq_of_lt bound
      have add := checkedAdd64_exists refP (UInt64.ofNat (reducingDelta refP skewBps redSp)) t
        (by rw [hn]
            exact ha)
      simpa only [reducingRawPrice, reducingRawValue, reducingAdds, reducingDelta,
        hr, ↓reduceIte, Bind.bind, SolanaM.bind, run] using add

/-- Directional mode-4 guard and clamp from the real reducing branch. -/
def reducingBand (mode : UInt8) (buying : Bool) (rawExec markLo markHi : UInt64) : SolanaM UInt64 := do
  if mode == 1 then pure rawExec
  else if buying then
    SolanaM.require (rawExec ≤ markHi) AErr.oracleDiverged
    pure (if rawExec < markLo then markLo else rawExec)
  else
    SolanaM.require (rawExec ≥ markLo) AErr.oracleDiverged
    pure (if rawExec > markHi then markHi else rawExec)

def reducingBandValue (mode : UInt8) (buying : Bool) (rawExec markLo markHi : UInt64) : UInt64 :=
  if mode == 1 then rawExec
  else if buying then if rawExec < markLo then markLo else rawExec
  else if rawExec > markHi then markHi else rawExec

theorem reducingBand_exists (mode : UInt8) (buying : Bool) (rawExec markLo markHi : UInt64)
    (s : SvmState) (guard : mode ≠ 1 → if buying then rawExec ≤ markHi else rawExec ≥ markLo) :
    reducingBand mode buying rawExec markLo markHi s =
      .ok (reducingBandValue mode buying rawExec markLo markHi) s := by
  by_cases hm : mode = 1
  · simp only [reducingBand, reducingBandValue, hm, beq_self_eq_true, ↓reduceIte]
    rfl
  · have hg := guard hm
    have he : (mode == 1) = false := beq_eq_false_iff_ne.mpr hm
    cases buying
    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hg
    all_goals simp only [reducingBand, reducingBandValue, he, Bool.false_eq_true, ↓reduceIte,
      SolanaM.require, hg, decide_true, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]

/-- Core composition for an explicitly supplied execution price and inventory-bounded quantity. -/
theorem reducing_quantity_core_margin (e : Env) (w : World) (m : PureMarket)
    (l l' : PureLeg) (reqQty maxFillQty oppInv px : Nat)
    (hpx : px = 0 ∨ px = (w.mkts e.j).markPrice)
    (hs : l'.side = l.side ∨ l'.side = 0) (hr : l'.rawBasis ≤ l.rawBasis)
    (hq : 0 < reqQty) (hc : 0 < maxFillQty) (hi : 0 < oppInv) :
    0 < execQty reqQty maxFillQty oppInv ∧
      execQty reqQty maxFillQty oppInv ≤ oppInv ∧
      imAfterClose e px w = some w ∧
      newMmOf m l' ≤ newMmOf m l ∧ newImOf m l' ≤ newImOf m l ∧
      (l'.rawBasis = 0 → newMmOf m l' = 0 ∧ newImOf m l' = 0) := by
  have hm := reduction_lowers_margin m hs hr
  refine ⟨?_, ?_, core_reducing_trade_passes_margin e px w hpx, hm⟩
  all_goals unfold execQty
  all_goals omega


def redRef (buying : Bool) (markP feedP pad : UInt64) : UInt64 :=
  if buying then (if markP > feedP then markP else feedP) + pad
  else let lo := if markP < feedP then markP else feedP
    if lo > pad then lo - pad else 1

def redSkew (isRamping : UInt8) (rs maxSkew : UInt64) : UInt64 :=
  if (isRamping &&& 2 != 0) = true then 0 else if rs < maxSkew then rs else maxSkew

def PriceOk (buying : Bool) (mode : UInt8) (refP skewBps redSp markLo markHi : UInt64) : Prop :=
  reducingDelta refP skewBps redSp < 2 ^ 64 ∧
  (reducingAdds buying skewBps redSp = true → refP.toNat + reducingDelta refP skewBps redSp < 2 ^ 64) ∧
  (mode ≠ 1 → if buying then reducingRawValue buying refP skewBps redSp ≤ markHi
    else reducingRawValue buying refP skewBps redSp ≥ markLo) ∧
  0 < (reducingBandValue mode buying (reducingRawValue buying refP skewBps redSp) markLo markHi).toNat ∧
  (reducingBandValue mode buying (reducingRawValue buying refP skewBps redSp) markLo markHi).toNat ≤
    MAX_PRICE.toNat


theorem seq_req {c : Bool} {e : UInt64} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : c = true) (k : ∃ u, f () s = .ok () u ∧ P u) :
    ∃ u, (SolanaM.require c e >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s) ⟨(), s, require_succeeds _ _ _ h, rfl⟩ fun _ _ ht => ht ▸ k

theorem seq_add {a b : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : a.toNat + b.toNat < 2 ^ 64) (k : ∃ u, f (a + b) s = .ok () u ∧ P u) :
    ∃ u, (checkedAdd64 a b >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a + b ∧ t = s) ⟨_, s, checkedAdd64_exists a b s h, rfl, rfl⟩ fun _ _ ht => ht.1 ▸ ht.2 ▸ k
theorem rd8 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64}
    (hv : SpanValid P sz) {off : UInt64} (fit : off.toNat + 1 ≤ sz.toNat) :
    x.readU8 (P + off) = s.readU8 (P + off) := c.readU8_outside hv fit fun h => h

theorem rd16 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64}
    (hv : SpanValid P sz) {off : UInt64} (fit : off.toNat + 2 ≤ sz.toNat) :
    x.readU16 (P + off) = s.readU16 (P + off) :=
  have ⟨_, hNW, _⟩ := hv.field_noWrap fit
  DoStep.readU16_eq_of_mem_eq_outside hNW c fun y hy h => h.elim (fun hl => absurd hy.1 (by omega)) id

theorem rd32 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64}
    (hv : SpanValid P sz) {off : UInt64} (fit : off.toNat + 4 ≤ sz.toNat) :
    x.readU32 (P + off) = s.readU32 (P + off) := c.readU32_outside hv fit fun _ _ h => h

theorem seq_if {c : Prop} [Decidable c] {a b : SolanaM Unit} {s : SvmState} {P : SvmState → Prop} (h : c)
    (k : ∃ u, a s = .ok () u ∧ P u) : ∃ u, (if c then a else b) s = .ok () u ∧ P u := by
  rw [ite_eq_left h]
  exact k

theorem seq_u {m : SolanaM Unit} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    {Q : SvmState → Prop} (h : ∃ t, m s = .ok () t ∧ Q t) (k : ∀ t, Q t → ∃ u, f () t = .ok () u ∧ P u) :
    ∃ u, (m >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => Q t) (h.elim fun t q => ⟨(), t, q.1, q.2⟩) fun _ t q => k t q

theorem response_writes_rb (d : Ptr) (execPrice fillQty reqSeq : UInt64) (s : SvmState)
    (W : Ptr → Prop) (hv : SpanValid d AmmOff.size) (hw : ∀ x, inSpan d AmmOff.size x → W x) :
    ∃ u, (do
      storeU64 d AmmOff.quotesBase execPrice
      storeU64 d (AmmOff.quotesBase + 8) fillQty
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq reqSeq : SolanaM Unit) s = .ok () u ∧ MemStackOr s u W ∧
      u.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  obtain ⟨u, run, m⟩ := response_writes_ok d execPrice fillQty reqSeq s W hv hw
  refine ⟨u, run, m, ?_⟩
  svm_symexec run
  svm_frame_close

theorem seq_ld {α : Type} {m : SolanaM α} {v : α} {f : α → SolanaM Unit} {s : SvmState}
    {P : SvmState → Prop} (h : m s = .ok v s) (k : ∃ u, f v s = .ok () u ∧ P u) :
    ∃ u, (m >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = v ∧ t = s) ⟨v, s, h, rfl, rfl⟩ fun _ _ h => h.1 ▸ h.2 ▸ k

def isBuyingB (mode takerIsLong : UInt8) : Bool :=
  mode != 1 && takerIsLong != 0 || mode == 1 && takerIsLong == 0

theorem amm_reducing_facts (s : SvmState) (p : Ptr) (k : UInt64) (mode tl : UInt8) (hk : k < MAX_LEGS)
    (h : AmmReducing s p k mode tl) :
    (isBuyingB mode tl && s.readU8 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.side) == SIDE_LONG &&
      decide (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) > 0) ||
      !isBuyingB mode tl && s.readU8 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.side) == SIDE_SHORT &&
      decide (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) > 0)) = true ∧
    0 < (s.readU64 (p + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)).toNat := by
  simp only [AmmReducing, hk, ↓reduceIte] at h
  refine ⟨h, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals exact UInt64.lt_iff_toNat_lt.mp h

theorem fill_of_reducing (b : Bool) (hb : b = true) (q cap inv : UInt64) (hq : 0 < q.toNat)
    (hc : 0 < cap.toNat) (hi : 0 < inv.toNat) :
    0 < (if (b && decide ((if q < cap then q else cap) > inv)) = true then inv
      else if q < cap then q else cap).toNat ∧
    (if (b && decide ((if q < cap then q else cap) > inv)) = true then inv
      else if q < cap then q else cap).toNat = execQty q.toNat cap.toNat inv.toNat := by
  subst hb
  simp only [Bool.true_and, decide_eq_true_eq]
  exact (reducing_quantity q cap inv hq hc hi).imp id (·.1)

def VolBound (s : SvmState) (d sPtr fData : Ptr) (k feedP : UInt64) : Prop :=
  let prevP := s.readU64 (sPtr + AmmSlotOff.lastFeedPrice)
  let prevSlot := s.readU64 (sPtr + AmmSlotOff.lastQuoteSlot)
  prevP > 0 ∧ (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide))
    (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side))
    (s.readU64 (sPtr + AmmSlotOff.lastAmmInv))
    (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)) > 0 ∨
    prevSlot ≠ 0 ∧ (if s.slot > prevSlot then s.slot - prevSlot else 0) <
      (s.readU16 (d + AmmOff.ewmaDecaySlots)).toUInt64) →
  floorMulDiv (if feedP > prevP then feedP - prevP else prevP - feedP).toNat
    (BPS_DEN * VOL_SUB_SCALE).toNat prevP.toNat < 2 ^ 64

theorem rd64 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64}
    (hv : SpanValid P sz) {off : UInt64} (fit : off.toNat + 8 ≤ sz.toNat) :
    x.readU64 (P + off) = s.readU64 (P + off) := c.readU64_outside hv fit fun _ _ h => h

theorem jp_buy (mode : UInt8) (rawExec markLo markHi : UInt64) (K : UInt64 → SolanaM Unit) (s : SvmState)
    (P : SvmState → Prop) (g : mode ≠ 1 → rawExec ≤ markHi)
    (hK : ∃ u, K (reducingBandValue mode true rawExec markLo markHi) s = .ok () u ∧ P u) :
    ∃ u, (if (mode == 1) = true then do
        let execPrice ← pure rawExec
        K execPrice
      else do
        SolanaM.require (decide (rawExec ≤ markHi)) AErr.oracleDiverged
        let execPrice ← pure (if rawExec < markLo then markLo else rawExec)
        K execPrice) s = .ok () u ∧ P u := by
  by_cases hm : (mode == 1) = true
  · simp only [hm, ↓reduceIte, reducingBandValue] at hK ⊢
    exact seq_pure hK
  · have hg : decide (rawExec ≤ markHi) = true :=
      decide_eq_true (g (fun e => hm (by simp only [e, beq_self_eq_true])))
    simp only [hm, ↓reduceIte, reducingBandValue, Bool.false_eq_true] at hK ⊢
    exact seq (Q := fun _ t => t = s) ⟨(), s, require_succeeds _ _ _ hg, rfl⟩ fun _ _ h => h ▸ seq_pure hK

theorem jp_sell (mode : UInt8) (rawExec markLo markHi : UInt64) (K : UInt64 → SolanaM Unit) (s : SvmState)
    (P : SvmState → Prop) (g : mode ≠ 1 → rawExec ≥ markLo)
    (hK : ∃ u, K (reducingBandValue mode false rawExec markLo markHi) s = .ok () u ∧ P u) :
    ∃ u, (if (mode == 1) = true then do
        let execPrice ← pure rawExec
        K execPrice
      else do
        SolanaM.require (decide (rawExec ≥ markLo)) AErr.oracleDiverged
        let execPrice ← pure (if rawExec > markHi then markHi else rawExec)
        K execPrice) s = .ok () u ∧ P u := by
  by_cases hm : (mode == 1) = true
  · simp only [hm, ↓reduceIte, reducingBandValue] at hK ⊢
    exact seq_pure hK
  · have hg : decide (rawExec ≥ markLo) = true :=
      decide_eq_true (g (fun e => hm (by simp only [e, beq_self_eq_true])))
    simp only [hm, ↓reduceIte, reducingBandValue, Bool.false_eq_true] at hK ⊢
    exact seq (Q := fun _ t => t = s) ⟨(), s, require_succeeds _ _ _ hg, rfl⟩ fun _ _ h => h ▸ seq_pure hK

theorem reducing_price_and_fill_cont_ok (buying : Bool) (mode isRamping : UInt8) (d : Ptr)
    (markP feedP pad markLo markHi fillQty ammInv maxInv maxSkew : UInt64)
    (s : SvmState) (K : UInt64 → SolanaM Unit) (P : SvmState → Prop) (hd : SpanValid d AmmOff.size)
    (room : StackRoom s 16) (hmode : (mode == 1 || mode == 4) = true)
    (hramp : (mode == 1 || isRamping &&& 2 == 0) = true) (hfill : 0 < fillQty.toNat) (hinv : 0 < maxInv.toNat)
    (hadd : buying = true → (if markP > feedP then markP else feedP).toNat + pad.toNat < 2 ^ 64)
    (hpx : ∀ rs : UInt64, rs.toNat = floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat
      maxSkew.toNat maxInv.toNat → PriceOk buying mode (redRef buying markP feedP pad)
      (redSkew isRamping rs maxSkew) (s.readU64 (d + AmmOff.reduceSpreadBps)) markLo markHi)
    (hK : ∀ rs px t, Fr s t 16 → rs.toNat = floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat
      maxSkew.toNat maxInv.toNat → px = reducingBandValue mode buying (reducingRawValue buying
      (redRef buying markP feedP pad) (redSkew isRamping rs maxSkew)
      (s.readU64 (d + AmmOff.reduceSpreadBps))) markLo markHi → ∃ u, K px t = .ok () u ∧ P u) :
    ∃ u, (do
      SolanaM.require (mode == 1 || mode == 4) PErr.invalidParams
      SolanaM.require (mode == 1 || isRamping &&& 2 == 0) AErr.paused
      SolanaM.require (decide (fillQty > 0)) PErr.invalidParams
      have effInvR : UInt64 := if ammInv < maxInv then ammInv else maxInv
      let rawSkew ← LeanSVM.Math.mulDiv64 effInvR maxSkew maxInv
      have skewBps : UInt64 :=
        if (isRamping &&& 2 != 0) = true then 0 else if rawSkew < maxSkew then rawSkew else maxSkew
      let redSp ← loadU64 d AmmOff.reduceSpreadBps
      if buying = true then do
        let refP ← checkedAdd64 (if markP > feedP then markP else feedP) pad
        have jp : UInt64 → SolanaM Unit := fun rawExec =>
          if (mode == 1) = true then do
            let execPrice ← pure rawExec
            K execPrice
          else do
            SolanaM.require (decide (rawExec ≤ markHi)) AErr.oracleDiverged
            let execPrice ← pure (if rawExec < markLo then markLo else rawExec)
            K execPrice
        if skewBps ≥ redSp then
          have reb := skewBps - redSp
          do
          let dlt ← LeanSVM.Math.mulDiv64 refP reb BPS_DEN
          let rawExec ← pure (if refP > dlt then refP - dlt else 1)
          jp rawExec
        else
          have net := redSp - skewBps
          do
          let dlt ← LeanSVM.Math.mulDiv64Ceil refP net BPS_DEN
          let rawExec ← checkedAdd64 refP dlt
          jp rawExec
      else
        have lo := if markP < feedP then markP else feedP
        have refP := if lo > pad then lo - pad else 1
        have jp : UInt64 → SolanaM Unit := fun rawExec =>
          if (mode == 1) = true then do
            let execPrice ← pure rawExec
            K execPrice
          else do
            SolanaM.require (decide (rawExec ≥ markLo)) AErr.oracleDiverged
            let execPrice ← pure (if rawExec > markHi then markHi else rawExec)
            K execPrice
        if skewBps ≥ redSp then
          have reb := skewBps - redSp
          do
          let dlt ← LeanSVM.Math.mulDiv64 refP reb BPS_DEN
          let rawExec ← checkedAdd64 refP dlt
          jp rawExec
        else
          have net := redSp - skewBps
          do
          let dlt ← LeanSVM.Math.mulDiv64Ceil refP net BPS_DEN
          let rawExec ← pure (if refP > dlt then refP - dlt else 1)
          jp rawExec) s = .ok () u ∧ P u := by
  have hf : decide (fillQty > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hfill)
  have b1 : floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat < 2 ^ 64 := by
    have le : (if ammInv < maxInv then ammInv else maxInv).toNat ≤ maxInv.toNat := by
      split
      · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
      · exact Nat.le_refl _
    exact Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) maxSkew.toNat_lt
  refine seq_req hmode (seq_req hramp (seq_req hf ?_))
  refine seq_mul (fun e => absurd (e ▸ hinv) (by decide)) b1 (room.mono (by omega)) fun rs w fr hrs => ?_
  have hpx := hpx rs hrs
  have hK := fun px t fr => hK rs px t fr hrs
  have e := fr.2.readU64_outside hd (off := AmmOff.reduceSpreadBps) (by decide) (fun _ _ h => h)
  refine seq_ld rfl ?_
  rw [e]
  have hsk : (if (isRamping &&& 2 != 0) = true then 0 else if rs < maxSkew then rs else maxSkew) =
      redSkew isRamping rs maxSkew := rfl
  rw [hsk]
  generalize redSkew isRamping rs maxSkew = skew at hpx hK ⊢
  generalize s.readU64 (d + AmmOff.reduceSpreadBps) = redSp at hpx hK ⊢
  have r1 : StackRoom w 8 := fr.1.room_after (room.mono (by omega))
  cases buying
  · have hrf : (if (if markP < feedP then markP else feedP) > pad then (if markP < feedP then markP else feedP) - pad
        else 1) = redRef false markP feedP pad := rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrf]
    generalize redRef false markP feedP pad = refP at hpx hK ⊢
    have fin : ∀ w2 raw, Fr s w2 16 → raw = reducingRawValue false refP skew redSp →
        ∃ u, (if (mode == 1) = true then do
          let execPrice ← pure raw
          K execPrice
        else do
          SolanaM.require (decide (raw ≥ markLo)) AErr.oracleDiverged
          let execPrice ← pure (if raw > markHi then markHi else raw)
          K execPrice) w2 = .ok () u ∧ P u := fun w2 raw fr' h =>
      jp_sell mode raw markLo markHi K w2 P (fun hm => h ▸ hpx.2.2.1 hm) (h ▸ hK _ w2 fr' rfl)
    by_cases hg : skew ≥ redSp
    · simp only [hg, ↓reduceIte]
      refine seq_mul (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hpx.1) r1
        fun dl w2 fr2 hdl => ?_
      have ha := hpx.2.1 (by simp only [reducingAdds, hg, ↓reduceIte, Bool.not_false])
      simp only [reducingDelta, hg, ↓reduceIte] at ha
      refine seq_add (by omega) ?_
      refine fin w2 _ ⟨fr.1.trans fr2.1, MemStackOr.trans_same fr.2 fr2.2⟩ ?_
      rw [word_of_value dl _ hdl]
      simp only [reducingRawValue, reducingAdds, reducingDelta, hg, ↓reduceIte, Bool.not_false]
    · simp only [hg, ↓reduceIte]
      refine seq_mulCeil (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hpx.1) r1
        fun dl w2 fr2 hdl => seq_pure (fin w2 _ ⟨fr.1.trans fr2.1, MemStackOr.trans_same fr.2 fr2.2⟩ ?_)
      rw [word_of_value dl _ hdl]
      simp only [reducingRawValue, reducingAdds, reducingDelta, hg, ↓reduceIte, Bool.false_eq_true]
  · have hrf : (if markP > feedP then markP else feedP) + pad = redRef true markP feedP pad := rfl
    simp only [↓reduceIte]
    refine seq_add (hadd rfl) ?_
    rw [hrf]
    generalize redRef true markP feedP pad = refP at hpx hK ⊢
    have fin : ∀ w2 raw, Fr s w2 16 → raw = reducingRawValue true refP skew redSp →
        ∃ u, (if (mode == 1) = true then do
          let execPrice ← pure raw
          K execPrice
        else do
          SolanaM.require (decide (raw ≤ markHi)) AErr.oracleDiverged
          let execPrice ← pure (if raw < markLo then markLo else raw)
          K execPrice) w2 = .ok () u ∧ P u := fun w2 raw fr' h =>
      jp_buy mode raw markLo markHi K w2 P (fun hm => h ▸ hpx.2.2.1 hm) (h ▸ hK _ w2 fr' rfl)
    by_cases hg : skew ≥ redSp
    · simp only [hg, ↓reduceIte]
      refine seq_mul (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hpx.1) r1
        fun dl w2 fr2 hdl => seq_pure (fin w2 _ ⟨fr.1.trans fr2.1, MemStackOr.trans_same fr.2 fr2.2⟩ ?_)
      rw [word_of_value dl _ hdl]
      simp only [reducingRawValue, reducingAdds, reducingDelta, hg, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true]
    · simp only [hg, ↓reduceIte]
      refine seq_mulCeil (by decide) (by simpa only [reducingDelta, hg, ↓reduceIte] using hpx.1) r1
        fun dl w2 fr2 hdl => ?_
      have ha := hpx.2.1 (by simp only [reducingAdds, hg, ↓reduceIte])
      simp only [reducingDelta, hg, ↓reduceIte] at ha
      refine seq_add (by omega) ?_
      refine fin w2 _ ⟨fr.1.trans fr2.1, MemStackOr.trans_same fr.2 fr2.2⟩ ?_
      rw [word_of_value dl _ hdl]
      simp only [reducingRawValue, reducingAdds, reducingDelta, hg, ↓reduceIte]

structure QuoteHyps (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8)
    (s st : SvmState) (k feedP feedC : UInt64) : Prop where
  hk : k < MAX_LEGS
  hd : SpanValid d AmmOff.size
  hlv : SpanValid (fData + PflOff.headerSize + k * PflOff.legStride) PflOff.legStride
  hs : sPtr = d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
  hm : mSlot < MAX_LEGS
  acc : FeedWith s sPtr feedAcc feedP feedC st
  slot : findPflLegSlotLoop fData mid 0 s = .ok k s
  hRed : AmmReducing s fData k mode takerIsLong
  hls : s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.lastRefreshSlot) = s.slot
  hbk : (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.bankruptMark) == 0) = true
  hpo : (isRamping &&& 4 == 0 ||
    s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.postOracle) == 1) = true
  cap : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64
  mhb : markP.toNat + floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  mmb : floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  cpb : confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) < 2 ^ 64
  hvol : VolBound s d sPtr fData k feedP
  hinv : 0 < (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
  hq : 0 < maxQty.toNat
  hmf : 0 < (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat
  hmode : (mode == 1 || mode == 4) = true
  hramp : (mode == 1 || isRamping &&& 2 == 0) = true
  hrew : (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide))
    (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side))
    (s.readU64 (sPtr + AmmSlotOff.lastAmmInv))
    (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis))).toNat * feedP.toNat /
      POS_SCALE.toNat < 2 ^ 64
  hadd : ∀ pad : UInt64, pad.toNat = confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) →
    isBuyingB mode takerIsLong = true → (if markP > feedP then markP else feedP).toNat + pad.toNat < 2 ^ 64
  hpx : ∀ pad md rs : UInt64, pad.toNat = confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) →
    md.toNat = floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat →
    rs.toNat = floorMulDiv (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
      s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
      LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat →
    PriceOk (isBuyingB mode takerIsLong) mode (redRef (isBuyingB mode takerIsLong) markP feedP pad)
      (redSkew isRamping rs (s.readU64 (d + AmmOff.maxSkewBps))) (s.readU64 (d + AmmOff.reduceSpreadBps))
      (if markP > md then markP - md else 1) (markP + md)
  room : 400 ≤ s.stackSp.toNat
  hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  align : s.stackSp.toNat % 8 = 0

/-- Forward existence of the real `oracleAmmQuoteBody` on an inventory-reducing quote: it returns `.ok`,
leaves memory unchanged outside stack memory and the AMM context (`MemStackOr s t (inSpan d AmmOff.size)`),
and writes matcher fill `min (min reqQty maxFillQty) oppInv`. -/
theorem oracleAmmQuoteBody_reducing_exists {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) := by
  obtain ⟨hk, hd, hlv, hs, hm, acc, slot, hRed, hls, hbk, hpo, cap, mhb, mmb, cpb, hvol, hinv, hq, hmf, hmode,
    hramp, hrew, hadd, hpx, room, hi, align⟩ := H
  obtain ⟨b, cs, ct, mc, hclock, hparse, hmul, hconf⟩ := acc
  obtain ⟨hcs, hb1, hb2, clockC⟩ := clock_cert (by omega) hi align hclock
  obtain ⟨hmq, hq1, hq2, mulC⟩ := mul_cert (by omega) (by omega) hmul
  unfold oracleAmmQuoteBody
  iterate 23 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  have cst : MemStackOr s st (fun _ => False) := by svm_wire_commit
  have rst : StackRoom st 352 :=
    StackStep.room_after (StackStep.room_after (k := 40) ⟨room, hi⟩ ⟨hb1, hb2⟩) ⟨hq1, hq2⟩
  refine confPad_cont_ok feedC _ _ _ _ ?_ ?_ ?_
  · rw [rd64 cst hd (by decide)]
    exact cpb
  · exact rst.mono (by decide)
  intro pad t1 fr1 hpad
  rw [rd64 cst hd (by decide)] at hpad
  obtain ⟨fs1, fm1⟩ := fr1
  have hc : (decide (k < MAX_LEGS) &&
      s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side) != SIDE_FLAT) = true := by
    have h := hRed
    simp only [AmmReducing, hk, ↓reduceIte] at h
    simp only [hk, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
    intro e
    simp [e, SIDE_FLAT, SIDE_LONG, SIDE_SHORT] at h
  have rt1 : StackRoom t1 344 := fs1.room_after rst
  refine seq_mul (by decide) mmb (rt1.mono (by decide)) fun md w fr hmd => ?_
  have rw0 : StackRoom w 336 := fr.1.room_after rt1
  have cum : MemStackOr s w (fun _ => False) := (cst.trans_same fm1).trans_same fr.2
  refine seq_add (by omega) ?_
  refine seq_ld rfl (seq_ld rfl ?_)
  refine good_have _ _ _ _ ?_
  intro jp hjp
  subst hjp
  rw [ite_eq_left hc]
  refine seq_ld rfl (seq_ld rfl (seq_req ?_ (seq_ld rfl (seq_req ?_ ?_))))
  · rw [rd8 cum hlv (by decide), rd64 cum hlv (by decide), Bool.and_eq_true]
    exact ⟨hbk, by simp only [hls, hcs, beq_self_eq_true]⟩
  · rw [rd8 cum hlv (by decide)]
    exact hpo
  show ∃ u, _ = _ ∧ _
  iterate 5 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  obtain ⟨hS, hSin⟩ := ammSlot_in_context d mSlot hd hm
  rw [← hs] at hS hSin
  refine ewma_vol_cont_ok _ _ _ _ _ _ _ _ _ _ (rw0.mono (by decide)) ?_ ?_ fun vol w2 fr2 hvol2 => ?_
  · rw [rd32 cum hS (by decide)]
    simp only [UInt32.toNat_toUInt64]
    exact UInt32.toNat_lt _
  · simp (disch := decide) only [rd64 cum hS, rd8 cum hS, rd16 cum hd, hcs]
    exact hvol
  show ∃ u, _ = _ ∧ _
  have cum2 : MemStackOr s w2 (fun _ => False) := cum.trans_same fr2.2
  have rw2 : StackRoom w2 320 := fr2.1.room_after rw0
  refine ewma_flow_cont_ok _ _ _ _ _ _ _ _ _ (rw2.mono (by decide)) ?_ ?_ fun flow w3 fr3 => ?_
  · split
    · decide
    · simp only [UInt32.toNat_toUInt64]
      exact UInt32.toNat_lt _
  · intro _ _
    rw [rd64 cst hS (by decide)]
    exact hinv
  show ∃ u, _ = _ ∧ _
  have cum3 : MemStackOr s w3 (fun _ => False) := cum2.trans_same fr3.2
  have rw3 : StackRoom w3 304 := fr3.1.room_after rw2
  have hfacts := amm_reducing_facts s fData k mode takerIsLong hk hRed
  refine seq_if hfacts.1 ?_
  refine reducing_price_and_fill_cont_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd (rw3.mono (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hmode
  · exact hramp
  · rw [rd64 cst hS (by decide)]
    exact (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).1
  · rw [rd64 cst hS (by decide)]
    exact hinv
  · exact hadd pad hpad
  · intro rs hrs
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 cum3 hd] at hrs ⊢
    exact hpx pad md rs hpad hmd hrs
  · intro rs px t fr4 hrs hpx'
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 cum3 hd] at hrs hpx'
    have hP := hpx pad md rs hpad hmd hrs
    have hb : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat := hpx' ▸ ⟨hP.2.2.2.1, hP.2.2.2.2⟩
    have hreq : (decide (px > 0) && decide (px ≤ MAX_PRICE)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      exact hb
    have cum4 : MemStackOr s t (fun _ => False) := cum3.trans_same fr4.2
    have rt : StackRoom t 288 := fr4.1.room_after rw3
    refine seq_u (updateAmmRewardCounters_exists d _ feedP _ cs t hd (rt.mono (by decide)) ?_) fun t1 ⟨m1, _⟩ => ?_
    · simp (disch := decide) only [rd64 cum hS, rd8 cum hS]
      exact hrew
    refine seq_req hreq ?_
    refine seq_u (persistAmmInvLegacy_exists d sPtr _ _ _ _ t1 hd hS hSin) fun t2 ⟨m2, _⟩ => ?_
    refine persist_writeback_cont_ok sPtr _ _ _ _ _ _ _ _ _ _ t2 (inSpan d AmmOff.size) (fun _ => _) _ hS hSin
      fun t3 m3 => ?_
    obtain ⟨u, run, m, rb⟩ := response_writes_rb d px _ reqSeq t3 (inSpan d AmmOff.size) hd fun _ h => h
    refine ⟨u, run, ((cum4.weaken fun _ h => h.elim).trans_same m1).trans_same (m2.trans_same (m3.trans_same m)),
      ?_⟩
    rw [rb, rd64 cst hS (by decide)]
    have h := (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).2
    simp only [ammInvOf, hk, ↓reduceIte]
    exact h

/-- When the request fits both the slot's `maxFillQty` and the AMM inventory, the written fill is the request. -/
theorem oracleAmmQuoteBody_reducing_full_fill {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC)
    (h1 : maxQty.toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat)
    (h2 : maxQty.toNat ≤ ammInvOf s fData k) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat = maxQty.toNat := by
  obtain ⟨t, run, mem, fill⟩ := oracleAmmQuoteBody_reducing_exists H
  exact ⟨t, run, mem, fill.trans (reducing_quantity_full_fill _ _ _ ⟨h1, h2⟩)⟩

/-- Forward `OracleAmmMatcher.oracleAmmQuoteBody` reducing admission composed with pure-Core margin
monotonicity and conditional `imAfterClose` admission: the real matcher succeeds, writes positive fill `q`,
reducing a leg `l` by `q` in the world's market `w.mkts e.j` never raises MM/IM (and zeroes both on full
close), and when the written execution price equals the market's mark price `markP`, `imAfterClose` admits
the close with no `imOk` premise. (Full Core `tradeWithMatcher` CPI execution is outside this pure-Core
margin-stage composition.) -/
theorem trader_reducing_close_forward_core_and_matcher {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64}
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC)
    (e : Env) (w : World) (hMark : markP.toNat = (w.mkts e.j).markPrice)
    (l l' : PureLeg) (hs : l'.side = l.side ∨ l'.side = 0)
    (hr : l'.rawBasis = l.rawBasis -
      execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k)) :
    let m := w.mkts e.j
    let q := execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k)
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
        mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat = q ∧ 0 < q ∧
      ((t.readU64 (d + AmmOff.quotesBase)).toNat = markP.toNat →
        imAfterClose e (t.readU64 (d + AmmOff.quotesBase)).toNat w = some w) ∧
      newMmOf m l' ≤ newMmOf m l ∧ newImOf m l' ≤ newImOf m l ∧
      (l'.rawBasis = 0 → newMmOf m l' = 0 ∧ newImOf m l' = 0) := by
  have hi := (amm_reducing_facts _ _ _ _ _ H.hk H.hRed).2
  obtain ⟨t, run, mem, fill⟩ := oracleAmmQuoteBody_reducing_exists H
  have hle : l'.rawBasis ≤ l.rawBasis := by omega
  obtain ⟨c1, c2, c3⟩ := reduction_lowers_margin (w.mkts e.j) hs hle
  refine ⟨t, run, mem, fill, ?_, fun hpx => core_reducing_trade_passes_margin e _ w (Or.inr (hpx.trans hMark)),
    c1, c2, c3⟩
  simp only [execQty, ammInvOf, H.hk, ↓reduceIte] at hi ⊢
  have := H.hq
  have := H.hmf
  omega

end Percolator.Verify.TypedReduceOnlyForward

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyForward."
