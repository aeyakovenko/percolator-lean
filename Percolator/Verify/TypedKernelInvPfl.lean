/-
  Percolator.Verify.TypedKernelInvPfl
  Portfolio-side shared-kernel invariants proved directly on `Percolator.Core.Kernels`:
  `PflMmExactRead`, `InactiveLegsClean`, `MktGlobalInv`, `mktFrozenFields`, `DexBucketsConserved`,
  and `legSumRead_eq_chainLegSum` bridging `SvmState` leg sums to `TypedChainComposition.PflMmExact`.
-/
import Percolator.Verify.TypedKernelSpecs

namespace Percolator.Verify.TypedKernelInvPfl

open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)

abbrev legSumRead (s : SvmState) (p : Ptr) : Nat := sumLockedMm s p
def PflMmExactRead (s : SvmState) (p : Ptr) : Prop := (PortfolioHeader.read s p).totalLockedMm.toNat = legSumRead s p
def InactiveLegsClean (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 → (Leg.read s (legPtrAt p j)).lockedMm = 0
def PflFoot (d m p : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨ inSpan p PflOff.size x
theorem wall_pflFoot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : PflFoot d m p x := by
  have fi := pf.leg hi
  rcases h with hd | hm | hh | hl
  · exact Or.inl hd
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (legLayout.hdrSpan_sub_totalSpan (inFieldSpans_inSpan fi.vp (by decide) hh)))
  · have inside := inFieldSpans_inSpan fi.vl (by decide) hl
    rw [← legLayout_ptr] at inside
    exact Or.inr (Or.inr (legLayout.elemSpan_sub_totalSpan pf.vp hi inside))

/-! ## 1. `syncLegMargins` -/
theorem syncLegMargins_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40) (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (PflFoot d m p) :=
  let ⟨_, _, _, _, c, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  let ⟨_, _, hLk, _, hoth⟩ := syncLegMargins_sums pf hi curSlot s s' hSp h
  ⟨hLk, c.rd, c.rm, hoth, MemStackOr.weaken (fun _ hx => wall_pflFoot pf hi hx) c.w⟩

/-! ## 2. `freeLegIfEmpty` -/
theorem legSum_congr (f : Leg → UInt64) {s s' : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → f (Leg.read s' (legPtrAt p j)) = f (Leg.read s (legPtrAt p j))) :
    legSum f s' p = legSum f s p :=
  congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg UInt64.toNat (h (UInt64.ofNat j) (Specs.ofNat_lt8 (List.mem_range.mp hj))))
theorem freeLegIfEmpty_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ (InactiveLegsClean s p → InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (inSpan (legPtrAt p i) Leg.size) := by
  obtain ⟨hw, hz, hn, hoth, hH, hD, hM⟩ := freeLegIfEmpty_spec pf i hi s s' h
  let P (L : Leg) := L.active ≠ 0 ∧ L.side = SIDE_FLAT ∧ L.rawBasis = 0 ∧ L.posPnl = 0 ∧ L.lockedMm = 0
  have hLk : (Leg.read s' (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm :=
    if hc : P (Leg.read s (legPtrAt p i)) then hc.2.2.2.2.symm ▸ congrArg Leg.lockedMm (hz hc) else by rw [hn hc]
  have hsum := legSum_congr Leg.lockedMm fun j hj =>
    if hji : j = i then hji ▸ hLk else congrArg Leg.lockedMm (hoth j hj hji)
  refine ⟨fun hx => ?_,
    fun hx j hj ha => ?_,
    hD, hM, hH, hoth, MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      obtain rfl := List.mem_singleton.mp hg
      exact inFieldSpans_inSpan (pf.leg hi).vl (by decide) ⟨_, List.mem_singleton.mpr rfl, hx⟩) hw⟩
  · unfold PflMmExactRead legSumRead sumLockedMm at hx ⊢
    rwa [hH, hsum]
  · by_cases hji : j = i
    · subst hji
      by_cases hc : P (Leg.read s (legPtrAt p j))
      · rw [hz hc]
        rfl
      · rw [hn hc] at ha ⊢
        exact hx j hj ha
    · rw [hoth j hj hji] at ha ⊢
      exact hx j hj ha

/-! ## 3. `findOrAllocLegSlot` -/
theorem findLegLoop_pure (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' → s' = s ∧ r.toNat ≤ 8 :=
  fun _ idx r s s' _ h => match findLegLoop_spec p mid idx r s s' h with
  | ⟨hs, .inl ⟨h8, _⟩⟩ => ⟨hs, Nat.le_of_lt h8⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide)⟩
theorem findEmptySlotLoop_pure (p : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findEmptySlotLoop p idx s = .ok r s' →
    s' = s ∧ r.toNat ≤ 8 ∧ (r.toNat < 8 → (Leg.read s (legPtrAt p r)).active = 0) :=
  fun _ idx r s s' _ h => match findEmptySlotLoop_spec p idx r s s' h with
  | ⟨hs, .inl ⟨h8, _, ha, _⟩⟩ => ⟨hs, Nat.le_of_lt h8, fun _ => ha⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide), fun hh => absurd hh (hr ▸ (by decide))⟩
theorem legMarket_disj {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {k : Ptr}
    (hK : spansDisjoint k 32 p PflOff.size) : spansDisjoint (legPtrAt p i + Leg.marketOff) 32 k 32 := by
  apply spansDisjoint_sub_left (pf.leg hi).vl (by decide)
  rw [← legLayout_ptr]
  have external : (legLayout.totalSpan p).Disjoint (k, 32) := spansDisjoint_symm hK
  exact (legLayout.elemSpan_within_totalSpan pf.vp hi).disjoint external
theorem findOrAllocLegSlot_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64) {mid slot : UInt64}
    (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ (PflMmExactRead s p → InactiveLegsClean s p → PflMmExactRead s' p ∧ InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) := by
  unfold findOrAllocLegSlot at h
  bdn ex s1 hk
  obtain ⟨hs1, -⟩ := findLegLoop_pure p mid _ 0 ex s s1 rfl hk
  subst s1
  split at h
  · bdn _ s2 hk2
    obtain ⟨_, hs2⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hk2
    subst s2
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨UInt64.lt_iff_toNat_lt.mp (by assumption : slot < MAX_LEGS), And.intro, rfl, rfl, MemStackOr.refl _ _⟩
  · bdn emp s2 hk2
    obtain ⟨hs2, -, hact⟩ := findEmptySlotLoop_pure p _ 0 emp s s2 rfl hk2
    subst s2
    bdn _ s3 hk3
    obtain ⟨hreq, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hk3
    subst s3
    have hempLt : emp.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hreq)
    have f := pf.leg hempLt
    have c : Ctx s s d m p (legPtrAt p emp) _ _ _ _ := Ctx.init
    ctx_peel h
    bd
    obtain ⟨r, w⟩ := Leg.read_after_copy_market _ _ _ _ f.vl (legMarket_disj pf hempLt hK) hKnw hk
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    ctx_peel h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hs := legSum_upd Leg.lockedMm pf hempLt c
    refine ⟨hempLt, fun hE hC => ⟨?_, fun j hj ha => ?_⟩, c.rd, c.rm,
      MemStackOr.weaken (fun _ hx => wall_pflFoot pf hempLt hx) c.w⟩
    · unfold PflMmExactRead legSumRead sumLockedMm at *
      rw [c.rh]
      rw [c.rl] at hs
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [hC slot hempLt (hact hempLt)] at hs
      simp only [h0] at hs
      omega
    · by_cases hje : j = slot
      · subst hje
        rw [c.rl] at ha
        simp at ha
      · rw [Ctx.other_leg pf hempLt hj (Ne.symm hje) c] at ha ⊢
        exact hC j hj ha

/-! ## 4. `creditLegRaw` / `debitLegRaw` -/
theorem addU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kAddU64AtErr_sp h
theorem subU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kSubU64At_sp h
set_option hygiene false
macro "stL_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, w⟩ := $t
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stM_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, rv, rn, ro, w⟩ := $t
    rw [c.rm] at r rv rn ro
    have c := c.wM f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stL8 " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU8_sp)
macro "stL " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU64_sp)
macro "aM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.TypedKernelInvPfl.addU64AtErr_sp)
macro "sM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.TypedKernelInvPfl.subU64At_sp)
set_option hygiene true
theorem pflMm_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D M H L')
    (hHt : H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl, hL] at hs
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh, hHt]
  omega
theorem addRawSync_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8) (rawAdd cur : UInt64)
    (s s' : SvmState) (hSp : StackRoom s 40)
    (h : (do
      let _ ← Leg.add_rawBasis (legPtrAt p slot) rawAdd
      syncLegMargins m p slot cur) s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
    Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slot) _ _ _ _ := Ctx.init
  adL Leg.read_after_add_rawBasis
  obtain ⟨hMm, hD, hM, _, hW⟩ :=
    syncLegMargins_preserves_lockedMm pf hi cur _ s' (StackRoom.of_sp_eq hSp (addU64AtErr_sp hk)) h
  exact ⟨fun hx => hMm (pflMm_of_ctx pf hi c rfl rfl hx), hD.trans c.rd, hM.trans c.rm,
    MemStackOr.trans_same (MemStackOr.weaken (fun _ hx => wall_pflFoot pf hi hx) c.w) hW⟩
def PflKernelInv (d m p : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
  (∃ a, Market.read s' m = { Market.read s m with activeLegs := a }) ∧ MemStackOr s s' (PflFoot d m p)
theorem PflKernelInv.refl (d m p : Ptr) (s : SvmState) : PflKernelInv d m p s s :=
  ⟨id, rfl, ⟨_, rfl⟩, MemStackOr.refl _ _⟩
theorem PflKernelInv.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : PflKernelInv d m p s1 s2)
    (h2 : PflKernelInv d m p s2 s3) : PflKernelInv d m p s1 s3 :=
  let ⟨a1, d1, ⟨_, m1⟩, w1⟩ := h1
  let ⟨a2, d2, ⟨_, m2⟩, w2⟩ := h2
  ⟨fun h => a2 (a1 h), d2.trans d1, ⟨_, by rw [m2, m1]⟩, MemStackOr.trans_same w1 w2⟩
theorem mkt_activeLegs_inv (M : Market) (a : UInt64) :
    (MktGlobalInv M → MktGlobalInv { M with activeLegs := a }) ∧
    mktFrozenFields { M with activeLegs := a } = mktFrozenFields M := ⟨id, rfl⟩
theorem PflKernelInv.mkt {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) :=
  let ⟨_, _, ⟨_, ha⟩, _⟩ := h
  ha ▸ mkt_activeLegs_inv _ _
theorem PflKernelInv.dex {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    DexBucketsConserved (Dex.read s d) → DexBucketsConserved (Dex.read s' d) := h.2.1 ▸ id
private theorem pfl_ctx_finish {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {s s1 s' : SvmState} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s1 d m p (legPtrAt p slot) (Dex.read s d) M H L)
    (hHt : H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hLt : L.lockedMm = (Leg.read s (legPtrAt p slot)).lockedMm)
    (hMm : PflMmExactRead s1 p → PflMmExactRead s' p) (hDs : Dex.read s' d = Dex.read s1 d)
    (a : UInt64) (hMs : Market.read s' m = { Market.read s m with activeLegs := a })
    (hW : MemStackOr s1 s' (PflFoot d m p)) : PflKernelInv d m p s s' :=
  ⟨fun hx => hMm (pflMm_of_ctx pf hi c hHt hLt hx), hDs.trans c.rd, ⟨a, hMs⟩,
    MemStackOr.trans_same (MemStackOr.weaken (fun _ hx => wall_pflFoot pf hi hx) c.w) hW⟩
theorem creditLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : PflKernelInv d m p s s' := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slot) _ _ _ _ := Ctx.init
  unfold creditLegRaw at h
  ctx_peel h
  split at h
  all_goals
    ctx_peel h
    have facts := syncLegMargins_preserves_lockedMm pf hi cur _ s' (StackRoom.of_sp_eq hSp ?_) h
    · obtain ⟨mm, dex, market, _, writes⟩ := facts
      exact pfl_ctx_finish pf hi c rfl rfl mm dex _ (by rw [market, c.rm]) writes
    · simp only [Leg.add_rawBasis, Market.add_activeLegs, Leg.set_side, Leg.set_entryK] at *
      grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp]
theorem debitLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : PflKernelInv d m p s s' := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slot) _ _ _ _ := Ctx.init
  unfold debitLegRaw at h
  ctx_peel h
  split at h
  all_goals
    ctx_peel h
    have facts := syncLegMargins_preserves_lockedMm pf hi cur _ s' (StackRoom.of_sp_eq hSp ?_) h
    · obtain ⟨mm, dex, market, _, writes⟩ := facts
      exact pfl_ctx_finish pf hi c rfl rfl mm dex _ (by rw [market, c.rm]) writes
    · simp only [Leg.set_rawBasis, Leg.set_side, Market.sub_activeLegs] at *
      grind only [→ storeU8_sp, → storeU64_sp, → subU64At_sp]
/-! ## 5. Stack budget of `syncLegMargins` -/
private theorem active_stack {active : Bool} {rawB oi raw v : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : activeEffQty active rawB oi raw s = .ok v t) : StackStep s t 8 := (activeEffQty_spec room h).2.1
private theorem margin_stack {eff oi raw mark bps floor v : UInt64} {s t : SvmState} (room : StackRoom s 16)
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok v t) : StackStep s t 16 :=
  (computeMarginWithAdlFloor_spec room h).2.1
private theorem syncStack {m p slot cur : Ptr} {s t : SvmState} (room : StackRoom s 40)
    (h : syncLegMargins m p slot cur s = .ok () t) : StackStep s t 40 := by
  unfold syncLegMargins at h
  svm_symexec +split h using [active_stack, margin_stack]
  all_goals exact hstack
theorem syncLegMargins_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') : StackStep s s' 40 := by
  have _ := pf.leg hi
  exact syncStack hSp h
theorem StackStep.of_eq {a s b : SvmState} {k : Nat} (e : a.stackSp = s.stackSp) (h : StackStep a b k) :
    StackStep s b k := by
  unfold StackStep at *
  rwa [← e]
theorem debitLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : StackStep s s' 40 := by
  have _ := pf.leg hi
  unfold debitLegRaw at h
  svm_symexec +split h using [syncStack]
  all_goals exact hstack
theorem creditLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : StackStep s s' 40 := by
  have _ := pf.leg hi
  unfold creditLegRaw at h
  svm_symexec +split h using [syncStack]
  all_goals exact hstack
/-! ## 6. `bilateralReduceCore` -/
theorem legCloseCap_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StepOK s s' 8 := by
  exact (legCloseCap_spec hSp h).2
theorem pflMm_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  have hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p :=
    PortfolioHeader.read_eq_of_memStackOr (legLayout.hdrSpan_valid pf.vp) hW
    fun x hx => hD x (legLayout.hdrSpan_sub_totalSpan hx)
  have hLeg (j : UInt64) (hj : j.toNat < 8) : Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    rw [← legLayout_ptr]
    exact Leg.read_eq_of_memStackOr (legLayout.elemSpan_valid pf.vp hj) hW
      fun _ hx => hD _ (legLayout.elemSpan_sub_totalSpan pf.vp hj hx)
  unfold PflMmExactRead legSumRead sumLockedMm at hx ⊢
  rwa [hHdr, legSum_congr _ fun j hj => congrArg Leg.lockedMm (hLeg j hj)]
theorem pflFoot_disj {d m p q : Ptr} (pfp : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size) :
    ∀ x, inSpan p PflOff.size x → ¬ PflFoot d m q x := fun x hx hF => by
  rcases hF with h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.dp) (inFieldSpans_inSpan pfp.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.mp) (inFieldSpans_inSpan pfp.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint hpq h hx
def BilatInv (d m pL pS : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s pL → PflMmExactRead s' pL) ∧ (PflMmExactRead s pS → PflMmExactRead s' pS) ∧
  Dex.read s' d = Dex.read s d ∧ (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
  mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m)
private theorem store_stack_eq {s t : SvmState} {p o v initialSp : UInt64}
    (run : storeU64 p o v s = .ok () t) (prev : s.stackSp = initialSp) : t.stackSp = initialSp :=
  (storeU64_sp run).trans prev

theorem reduceTail_of_ctx {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {oiL' oiS' rL' rS' adlL' adlS' redL redS cur : UInt64} (s sT s' : SvmState)
    (c : Ctx s sT d m pL (legPtrAt pL slotL) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL slotL)))
    (hSp : StackRoom sT 80) (hA : adlL' ≤ ADL_ONE ∧ adlS' ≤ ADL_ONE)
    (h : (do Market.set_oiLong m oiL'
             Market.set_oiShort m oiS'
             Market.set_rawBasisLong m rL'
             Market.set_rawBasisShort m rS'
             Market.set_adlLong m adlL'
             Market.set_adlShort m adlS'
             debitLegRaw m pL slotL redL cur
             debitLegRaw m pS slotS redS cur) sT = .ok () s') :
    BilatInv d m pL pS s s' := by
  have f := pfL.leg hiL
  ctx_peel h
  have hR6 := StackRoom.of_sp_eq hSp ((storeU64_sp hk).trans (by
    solve_by_elim (maxDepth := 12) only [store_stack_eq, *, rfl]))
  bdn _ s7 hk7
  have d1 := debitLegRaw_preserves_inv pfL hiL _ s7 (hR6.mono (by omega)) hk7
  have d2 := debitLegRaw_preserves_inv pfS hiS s7 s'
    (MathSpecs.StackStep.room_after (need := 40) (k := 40) hR6
      (debitLegRaw_stack pfL hiL _ s7 (hR6.mono (by omega)) hk7)) h
  have hDS := pflFoot_disj pfS (spansDisjoint_symm hLS)
  have hS6 := pflMm_frame pfS (MemStackOr.weaken (fun _ hx => wall_pflFoot pfL hiL hx) c.w) hDS
  refine ⟨fun hx => pflMm_frame pfL d2.2.2.2 (pflFoot_disj pfL hLS) (d1.1 (pflMm_of_ctx pfL hiL c rfl rfl hx)),
    fun hx => d2.1 (pflMm_frame pfS d1.2.2.2 hDS (hS6 hx)), by rw [d2.2.1, d1.2.1, c.rd],
    fun hI => d2.mkt.1 (d1.mkt.1 ?_), ?_⟩
  · rw [c.rm]
    exact ⟨hA.1, hA.2, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
  · rw [d2.mkt.2, d1.mkt.2, c.rm]
    rfl
theorem lcc_guard {d m p lp : Ptr} (f : Frame d m p lp) {s0 sa s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 sa d m p lp D M H L) {n : Nat} (hR : StackRoom sa (n + 8))
    {a b e err : UInt64} {rest : SolanaM Unit}
    (h : (legCloseCap a b e >>= fun x => SolanaM.require (decide (x > 0)) err >>= fun _ => rest) sa = .ok () s') :
    ∃ sb, Ctx s0 sb d m p lp D M H L ∧ StackRoom sb n ∧ rest sb = .ok () s' := by
  obtain ⟨x, s1, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hso := legCloseCap_step (hR.mono (by omega)) hk
  obtain ⟨_, h3⟩ := bind_require_ok h2
  exact ⟨s1, c.stackOnly f hso.2.1, MathSpecs.StackStep.room_after hR hso.1, h3⟩
private theorem lcc_opt {d m p lp : Ptr} (f : Frame d m p lp) {s0 sa s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 sa d m p lp D M H L) {n : Nat} (hR : StackRoom sa (n + 8))
    {cond : Prop} [Decidable cond] {a b e err : UInt64} {rest : SolanaM Unit}
    (h : (if cond then (legCloseCap a b e >>= fun x => SolanaM.require (decide (x > 0)) err >>= fun _ => rest)
          else rest) sa = .ok () s') : ∃ sb, Ctx s0 sb d m p lp D M H L ∧ StackRoom sb n ∧ rest sb = .ok () s' :=
  if hc : cond then lcc_guard f c hR (by simpa [hc] using h) else ⟨sa, c, hR.mono (by omega), by simpa [hc] using h⟩
theorem bilateralReduceCore_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {qty redL redS cur : UInt64} {req : Bool} (s s' : SvmState) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () s') : BilatInv d m pL pS s s' := by
  have f := pfL.leg hiL
  have c : Ctx s s d m pL (legPtrAt pL slotL) _ _ _ _ := Ctx.init
  unfold bilateralReduceCore at h
  ctx_peel h
  bdn _ sB hkB
  obtain ⟨_, hsB⟩ := (Leg.get_rawBasis_ok_iff _ _ _ _).mp hkB
  subst sB
  ctx_peel h
  bdn adl1 _ hk1
  obtain ⟨_, hle1, hso1⟩ := deriveAdlU64_spec (hSp.mono (by omega)) hk1
  have c := c.stackOnly f hso1.2.1
  have hR1 := MathSpecs.StackStep.room_after (need := 104) (k := 8) hSp hso1.1
  bdn adl2 _ hk2
  obtain ⟨_, hle2, hso2⟩ := deriveAdlU64_spec (hR1.mono (by omega)) hk2
  have c := c.stackOnly f hso2.2.1
  have hR2 := MathSpecs.StackStep.room_after (need := 96) (k := 8) hR1 hso2.1
  have hA : adl1 ≤ ADL_ONE ∧ adl2 ≤ ADL_ONE :=
    ⟨UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hle1), UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hle2)⟩
  split at h
  · dsimp only at h
    obtain ⟨sA, c, hR, h⟩ := lcc_opt f c (n := 88) (hR2.mono (by omega)) h
    obtain ⟨sB, c, hR3, h⟩ := lcc_opt f c (n := 80) hR h
    exact reduceTail_of_ctx pfL pfS hLS hiL hiS s sB s' c hR3 hA h
  · exact reduceTail_of_ctx pfL pfS hLS hiL hiS s _ s' c (hR2.mono (by omega)) hA h

/-! ## 7. Two-portfolio compositions -/
theorem BilatInv.of_pair {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {s s1 s' : SvmState}
    (h1 : PflKernelInv d m pL s s1) (h2 : PflKernelInv d m pS s1 s') : BilatInv d m pL pS s s' :=
  ⟨fun hx => pflMm_frame pfL h2.2.2.2 (pflFoot_disj pfL hLS) (h1.1 hx),
   fun hx => h2.1 (pflMm_frame pfS h1.2.2.2 (pflFoot_disj pfS (spansDisjoint_symm hLS)) hx),
   h2.2.1.trans h1.2.1, fun hx => h2.mkt.1 (h1.mkt.1 hx), h2.mkt.2.trans h1.mkt.2⟩
/-- Either a debit or a credit on the left, followed by a credit on the right, preserves both portfolios. -/
theorem rawCreditPair_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (debit : Bool) {tL tS : UInt8} {aL aS cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 80)
    (h : ((if debit then debitLegRaw m pL slotL aL cur else creditLegRaw m pL slotL tL aL cur) >>=
      fun _ => creditLegRaw m pS slotS tS aS cur) s = .ok () s') : BilatInv d m pL pS s s' := by
  obtain ⟨_, mid, leftRun, rightRun⟩ := (bind_ok_iff ..).mp h
  have room := hSp.mono (show 40 ≤ 80 by decide)
  have leftFacts : PflKernelInv d m pL s mid ∧ StackStep s mid 40 := by
    cases debit
    · exact ⟨creditLegRaw_preserves_inv pfL hiL s mid room leftRun, creditLegRaw_stack pfL hiL s mid room leftRun⟩
    · exact ⟨debitLegRaw_preserves_inv pfL hiL s mid room leftRun, debitLegRaw_stack pfL hiL s mid room leftRun⟩
  exact BilatInv.of_pair pfL pfS hLS leftFacts.1
    (creditLegRaw_preserves_inv pfS hiS mid s' (leftFacts.2.room_after hSp) rightRun)

/-! ## 8. Bridge to `TypedChainComposition.PflMmExact` -/
def DataAgrees (s : SvmState) (p : Ptr) (a : ChainAcct) : Prop :=
  ∀ off : Nat, off < PflOff.size.toNat → byteArrayRead a.data off = s.mem (p + UInt64.ofNat off)
theorem portfolio_frame {p : Ptr} (hv : SpanValid p PflOff.size) : portfolioLayout.frame p :=
  portfolioLayout.frame_of_spanValid ((portfolioLayout_totalSize).symm ▸ hv)
theorem chain_leg_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) {j : Nat} (hj : j < 8) :
    TypedChainComposition.legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) := by
  exact (TypedArrayAuto.StructArrayLens.readElem_eq_readBytes_codec (L := legLayout)
    portfolioLayout.elem hv hj (by decide) hMem).symm
theorem chain_hdr_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) : TypedChainComposition.pflOf a = PortfolioHeader.read s p :=
  portfolioLayout.hdr.readBytes_eq (portfolio_frame hv).hdr_spanValid fun k hk =>
    hMem k (Nat.lt_of_lt_of_le hk (by decide))
theorem legSumRead_eq_chainLegSum {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.legSum Leg.lockedMm a = legSumRead s p :=
  congrArg List.sum (List.map_congr_left fun j hj => by
    have hjLt := List.mem_range.mp hj
    rw [chain_leg_eq_read hv hMem hjLt]
    by_cases ha : (Leg.read s (legPtrAt p (UInt64.ofNat j))).active = 0
    · rw [ite_eq_left ha, hClean (UInt64.ofNat j) (Specs.ofNat_lt8 hjLt) ha]
      rfl
    · rw [ite_eq_right ha])
theorem pflMmExact_iff_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.PflMmExact a ↔ PflMmExactRead s p := by
  unfold TypedChainComposition.PflMmExact PflMmExactRead
  rw [legSumRead_eq_chainLegSum hv hMem hClean, chain_hdr_eq_read hv hMem]
theorem dataAgrees_readChainAcctFromSlot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    DataAgrees sPost (AccountView.dataPtr q) (readChainAcctFromSlot sPost key q exec) := fun off hoff =>
  byteArrayRead_readByteArray sPost _ _ off (by omega)
theorem legSumRead_eq_chainLegSum_slot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat)
    (hClean : InactiveLegsClean sPost (AccountView.dataPtr q)) :
    TypedChainComposition.legSum Leg.lockedMm (readChainAcctFromSlot sPost key q exec) =
      legSumRead sPost (AccountView.dataPtr q) ∧
    (TypedChainComposition.PflMmExact (readChainAcctFromSlot sPost key q exec) ↔
      PflMmExactRead sPost (AccountView.dataPtr q)) :=
  ⟨legSumRead_eq_chainLegSum hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean,
   pflMmExact_iff_read hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean⟩
end Percolator.Verify.TypedKernelInvPfl
