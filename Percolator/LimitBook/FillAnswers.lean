import Percolator.LimitBook.FillModel

/-!
# The answers of one request are the promise's `Answers` (`percolator-lean#277`)
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open Percolator.LimitBook.Audit

theorem open_iff (now : UInt64) (r : Order) (o : Offer) : open_ now r o = true ↔
    r.active ≠ 0 ∧ r.market = o.market ∧ r.remaining ≠ 0 ∧ (r.expiry = 0 ∨ now ≤ r.expiry) ∧
    (r.buys ≠ 0) ≠ Audit.takerBuys o ∧
    (r.flags &&& REDUCE_ONLY ≠ 0 → o.mode = 1) ∧
    (r.flags &&& NOT_IN_RAMP ≠ 0 → o.market_ &&& 3 = 0) ∧
    (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ o.mark else o.mark ≤ r.limit)) := by
  have side : ((r.buys != 0) != takerBuysOf o) = true ↔ (r.buys ≠ 0) ≠ Audit.takerBuys o := by
    rw [show Audit.takerBuys o = takerBuysOf o from rfl]
    by_cases buys : r.buys = 0
    · simp [buys]
    · have buys' : (r.buys != 0) = true := bne_iff_ne.mpr buys
      cases takerBuysOf o
      all_goals simp [buys, buys']
  have only : ∀ (flag : UInt8) (b : Bool) (P : Prop), (b = true ↔ P) →
      (((flag == 0) || b) = true ↔ (flag ≠ 0 → P)) := by
    intro flag b P h
    rw [Bool.or_eq_true, beq_iff_eq, h]
    exact ⟨fun c n => c.resolve_left n, fun c => by
      by_cases z : flag = 0
      · exact .inl z
      · exact .inr (c z)⟩
  have post : (r.limit != 0 && (if (r.buys != 0) = true then decide (r.limit ≤ o.mark)
        else decide (o.mark ≤ r.limit))) = true ↔
      r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ o.mark else o.mark ≤ r.limit) := by
    rw [Bool.and_eq_true, bne_iff_ne]
    refine and_congr Iff.rfl ?_
    by_cases buys : r.buys = 0
    · simp [buys]
    · have buys' : (r.buys != 0) = true := bne_iff_ne.mpr buys
      simp [buys, buys']
  unfold open_
  simp only [Bool.and_eq_true, side, only _ _ _ (beq_iff_eq (a := o.mode) (b := 1)),
    only _ _ _ (beq_iff_eq (a := o.market_ &&& 3) (b := 0)), only _ _ _ post, and_assoc]
  simp only [bne_iff_ne, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]

theorem capOf_eq (r : Order) : capOf r = cap r := by
  unfold capOf cap
  by_cases twap : r.kind = TWAP
  · simp only [twap, beq_self_eq_true, ↓reduceIte]
    rfl
  · simp only [twap, beq_eq_false_iff_ne.mpr twap, Bool.false_eq_true, ↓reduceIte]

/-- The check of `fill` is the promise's `Eligible`. -/
theorem gate_iff {now : UInt64} {r : Order} {o : Offer} {v : UInt64} (h : gateE now r o = .ok v)
    (size : 0 < o.maxQty) (p : Nat) : Eligible now r o p ↔ v.toNat = p ∧ v ≠ 0 := by
  have opened := open_iff now r o
  have zero : ∀ x : UInt64, (x = 0) = (x.toNat = 0) := fun x => propext UInt64.toNat_inj.symm
  unfold gateE at h
  cases isOpen : open_ now r o
  · simp only [isOpen, Bool.not_false, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine iff_of_false (fun c => ?_) (fun c => c.2 rfl)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, _⟩ := c
    rw [opened.mpr ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩] at isOpen
    cases isOpen
  simp only [isOpen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := opened.mp isOpen
  have split_ : Eligible now r o p ↔ Audit.Price now r o p ∧ 0 < p ∧ p ≤ MAX_PRICE.toNat ∧
      (¬((o.mode = 1 ∨ o.mode = 4) ∧ o.takerLimit ≠ 0) → (p - o.mark.toNat) + (o.mark.toNat - p) ≤ bps o.mark o.band) ∧
      (o.takerLimit ≠ 0 → if Audit.takerBuys o then p ≤ o.takerLimit.toNat else o.takerLimit.toNat ≤ p) ∧
      (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty) :=
    ⟨fun c => c.2.2.2.2.2.2.2.2, fun c => ⟨c1, c2, c3, c4, c5, c6, c7, c8, c⟩⟩
  rw [split_]
  cases priced : priceE now r o with
  | error e => rw [priced] at h; cases h
  | ok price =>
  rw [priced] at h
  change (if (price == 0 || decide (price > MAX_PRICE)) = true then _ else _) = _ at h
  have inRange : ∀ p, 0 < p → p ≤ MAX_PRICE.toNat → Audit.Price now r o p → price.toNat = p :=
    fun p a b c => (price_iff priced p a b).mp c
  by_cases out : (price == 0 || decide (price > MAX_PRICE)) = true
  · rw [ite_eq_left out] at h
    injection h with h
    subst h
    refine iff_of_false (fun c => ?_) (fun c => c.2 rfl)
    have same := inRange p c.2.1 c.2.2.1 c.1
    rcases Bool.or_eq_true_iff.mp out with z | big
    · rw [beq_iff_eq.mp z, UInt64.toNat_zero] at same
      have := c.2.1
      omega
    · have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true big)
      have := c.2.2.1
      omega
  rw [ite_eq_right out] at h
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at out
  have positive : 0 < price.toNat := by
    have := out.1
    rw [ne_eq, zero] at this
    omega
  have bounded : price.toNat ≤ MAX_PRICE.toNat := by
    have : ¬ MAX_PRICE.toNat < price.toNat := fun c => out.2 (UInt64.lt_iff_toNat_lt.mpr c)
    omega
  have holds : Audit.Price now r o price.toNat := (price_iff priced _ positive bounded).mpr rfl
  -- the three conditions on the price
  have band : (¬((o.mode = 1 ∨ o.mode = 4) ∧ o.takerLimit ≠ 0)) ↔
      (!((o.mode == 1 || o.mode == 4) && o.takerLimit != 0)) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
      bne_iff_ne]
  have away : ∀ w : UInt64, mulDivE o.mark o.band 10000 = .ok w →
      (decide ((if o.mark ≤ price then price - o.mark else o.mark - price) > w) = false ↔
        (price.toNat - o.mark.toNat) + (o.mark.toNat - price.toNat) ≤ bps o.mark o.band) := by
    intro w hw
    have far : (if o.mark ≤ price then price - o.mark else o.mark - price).toNat =
        (price.toNat - o.mark.toNat) + (o.mark.toNat - price.toNat) := by
      split
      · next c =>
        have := UInt64.le_iff_toNat_le.mp c
        rw [UInt64.toNat_sub_of_le _ _ c]
        omega
      · next c =>
        have lt : price.toNat < o.mark.toNat := Nat.not_le.mp (c ∘ UInt64.le_iff_toNat_le.mpr)
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))]
        omega
    rw [decide_eq_false_iff_not, gt_iff_lt, lt_nat, far, mulDivE_ok hw, Nat.not_lt]
  have limit : (o.takerLimit != 0 && !(if takerBuysOf o = true then decide (price ≤ o.takerLimit)
        else decide (o.takerLimit ≤ price))) = false ↔
      (o.takerLimit ≠ 0 → if Audit.takerBuys o then price.toNat ≤ o.takerLimit.toNat
        else o.takerLimit.toNat ≤ price.toNat) := by
    rw [show Audit.takerBuys o = takerBuysOf o from rfl]
    by_cases z : o.takerLimit = 0
    · simp [z]
    have z' : (o.takerLimit != 0) = true := bne_iff_ne.mpr z
    simp only [z', Bool.true_and, Bool.not_eq_false', ne_eq, z, not_false_eq_true, true_implies]
    cases takerBuysOf o
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, le_nat]
  have whole : (((r.flags &&& ALL_OR_NOTHING != 0 || r.kind == TWAP) && decide (o.maxQty < capOf r)) = false ↔
      (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty)) := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      capOf_eq, not_and]
    exact imp_congr Iff.rfl (by rw [lt_nat, le_nat, Nat.not_lt])
  have some_ : ((if o.maxQty ≤ capOf r then o.maxQty else capOf r) == 0) = false := by
    have q : o.maxQty ≠ 0 := by
      intro c
      rw [c] at size
      exact UInt64.lt_irrefl _ size
    have c : capOf r ≠ 0 := by
      unfold capOf
      split
      · next twap =>
        split
        · have trigger : r.trigger ≠ 0 := by
            have p_ := holds
            unfold Audit.Price at p_
            have k := beq_iff_eq.mp twap
            have no1 : r.kind ≠ LIMIT := by rw [k]; decide
            have no2 : ¬(r.kind = STOP ∨ r.kind = TAKE) := by rw [k]; decide
            have no3 : r.kind ≠ TRAILING := by rw [k]; decide
            simp only [ite_eq_right no1, ite_eq_right no2, ite_eq_right no3] at p_
            exact p_.2.1
          exact trigger
        · exact c3
      · exact c3
    rw [beq_eq_false_iff_ne]
    split
    · exact q
    · exact c
  -- what the model returns
  have value : (v = 0 ∧ ¬(Audit.Price now r o price.toNat ∧ 0 < price.toNat ∧ price.toNat ≤ MAX_PRICE.toNat ∧
        (¬((o.mode = 1 ∨ o.mode = 4) ∧ o.takerLimit ≠ 0) →
          (price.toNat - o.mark.toNat) + (o.mark.toNat - price.toNat) ≤ bps o.mark o.band) ∧
        (o.takerLimit ≠ 0 → if Audit.takerBuys o then price.toNat ≤ o.takerLimit.toNat
          else o.takerLimit.toNat ≤ price.toNat) ∧
        (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty))) ∨
      (v = price ∧
        (¬((o.mode = 1 ∨ o.mode = 4) ∧ o.takerLimit ≠ 0) →
          (price.toNat - o.mark.toNat) + (o.mark.toNat - price.toNat) ≤ bps o.mark o.band) ∧
        (o.takerLimit ≠ 0 → if Audit.takerBuys o then price.toNat ≤ o.takerLimit.toNat
          else o.takerLimit.toNat ≤ price.toNat) ∧
        (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty)) := by
    have tail : ∀ (x : Except UInt64 UInt64), x = .ok v →
        x = (if (o.takerLimit != 0 && !(if takerBuysOf o = true then decide (price ≤ o.takerLimit)
              else decide (o.takerLimit ≤ price))) = true then .ok 0
          else if ((r.flags &&& ALL_OR_NOTHING != 0 || r.kind == TWAP) && decide (o.maxQty < capOf r)) = true then .ok 0
          else if ((if o.maxQty ≤ capOf r then o.maxQty else capOf r) == 0) = true then .ok 0
          else .ok price) →
        (v = 0 ∧ ¬((o.takerLimit ≠ 0 → if Audit.takerBuys o then price.toNat ≤ o.takerLimit.toNat
              else o.takerLimit.toNat ≤ price.toNat) ∧
            (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty))) ∨
        (v = price ∧ (o.takerLimit ≠ 0 → if Audit.takerBuys o then price.toNat ≤ o.takerLimit.toNat
              else o.takerLimit.toNat ≤ price.toNat) ∧
            (r.flags &&& ALL_OR_NOTHING ≠ 0 ∨ r.kind = TWAP → cap r ≤ o.maxQty)) := by
      intro x hv hx
      rw [hx] at hv
      cases l : (o.takerLimit != 0 && !(if takerBuysOf o = true then decide (price ≤ o.takerLimit)
          else decide (o.takerLimit ≤ price)))
      · cases w : ((r.flags &&& ALL_OR_NOTHING != 0 || r.kind == TWAP) && decide (o.maxQty < capOf r))
        · simp only [l, w, some_, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hv
          exact .inr ⟨hv.symm, limit.mp l, whole.mp w⟩
        · simp only [l, w, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hv
          refine .inl ⟨hv.symm, fun c => ?_⟩
          rw [whole.mpr c.2] at w
          cases w
      · simp only [l, ↓reduceIte, Except.ok.injEq] at hv
        refine .inl ⟨hv.symm, fun c => ?_⟩
        rw [limit.mpr c.1] at l
        cases l
    by_cases checked : (!((o.mode == 1 || o.mode == 4) && o.takerLimit != 0)) = true
    · rw [ite_eq_left checked] at h
      cases w : mulDivE o.mark o.band 10000 with
      | error e => rw [w] at h; cases h
      | ok widest =>
      rw [w] at h
      simp only [Bind.bind, Except.bind] at h
      by_cases far : (if o.mark ≤ price then price - o.mark else o.mark - price) > widest
      · rw [ite_eq_left far] at h
        change Except.ok 0 = Except.ok v at h
        injection h with h
        refine .inl ⟨h.symm, fun c => ?_⟩
        exact of_decide_eq_false ((away widest w).mpr (c.2.2.2.1 (band.mpr checked))) far
      · rw [ite_eq_right far] at h
        rcases tail _ h rfl with ⟨z, no⟩ | ⟨z, l, a⟩
        · exact .inl ⟨z, fun c => no ⟨c.2.2.2.2.1, c.2.2.2.2.2⟩⟩
        · exact .inr ⟨z, fun _ => (away widest w).mp (decide_eq_false far), l, a⟩
    · rw [ite_eq_right checked] at h
      rcases tail _ h rfl with ⟨z, no⟩ | ⟨z, l, a⟩
      · exact .inl ⟨z, fun c => no ⟨c.2.2.2.2.1, c.2.2.2.2.2⟩⟩
      · exact .inr ⟨z, fun c => absurd (band.mp c) checked, l, a⟩
  rcases value with ⟨z, no⟩ | ⟨z, b, l, a⟩
  · refine iff_of_false (fun c => no ?_) (fun c => c.2 z)
    have same := inRange p c.2.1 c.2.2.1 c.1
    rw [same]
    exact c
  · rw [z]
    constructor
    · intro c
      exact ⟨inRange p c.2.1 c.2.2.1 c.1, out.1⟩
    · intro c
      rw [← c.1]
      exact ⟨holds, positive, bounded, b, l, a⟩

/-- `filledBy` is the promise's `filled`. -/
theorem filled_eq (s : Orders) (i k : UInt64) (_hi : i < 8) (now price : UInt64) (o : Offer)
    (kdef : k = if (s i.toNat).link.toUInt64 < 8 then (s i.toNat).link.toUInt64 else i) :
    let f := filledBy now price (s i.toNat) o (s k.toNat)
      ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i)
    ∀ n : Nat, (if n = i.toNat then f.self else if f.linked = true ∧ n = k.toNat then f.other else s n) =
      filled now s i.toNat f.qty n := by
  intro f n
  obtain ⟨r, rdef⟩ : ∃ r, s i.toNat = r := ⟨_, rfl⟩
  have fdef : f = filledBy now price r o (s k.toNat) (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) := by
    rw [← rdef]
  clear_value f
  subst fdef
  rw [rdef] at kdef
  generalize fdef : filledBy now price r o (s k.toNat) (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) = f
  have linkNat : r.link.toUInt64.toNat = r.link.toNat := UInt8.toNat_toUInt64 _
  have small : (r.link.toUInt64 < 8) = (r.link.toNat < 8) := by rw [lt_nat, linkNat]; rfl
  have qty : f.qty = if o.maxQty ≤ capOf r then o.maxQty else capOf r := by rw [← fdef]; rfl
  generalize qdef : (if o.maxQty ≤ capOf r then o.maxQty else capOf r) = q at qty
  have other_ : r.link.toNat < 8 → r.link.toNat ≠ i.toNat → k = r.link.toUInt64 ∧ k.toNat = r.link.toNat := by
    intro a _
    have : k = r.link.toUInt64 := by rw [kdef, ite_eq_left (small ▸ a)]
    exact ⟨this, this ▸ linkNat⟩
  have sep : (decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) = true ↔
      r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat := by
    rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, small, ne_eq, ← UInt64.toNat_inj, linkNat]
  have linked : f.linked = true ↔ r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
      (s r.link.toNat).market = r.market := by
    rw [← fdef]
    change ((decide (r.link.toUInt64 < 8) && r.link.toUInt64 != i) && (s k.toNat).active != 0 &&
      (s k.toNat).market == r.market) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, sep, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      rw [(other_ a b).2] at c d
      exact ⟨a, b, c, d⟩
    · rintro ⟨a, b, c, d⟩
      rw [(other_ a b).2]
      exact ⟨⟨⟨a, b⟩, c⟩, d⟩
  have least : (if q ≤ (s k.toNat).remaining then q else (s k.toNat).remaining) = min q (s k.toNat).remaining := rfl
  have fires : (r.remaining - q != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)) = true ↔
      r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) := by
    rw [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq,
      or_assoc]
  have flagsSame : (if (r.remaining - q != 0 && (r.kind == STOP || r.kind == TAKE || r.kind == TRAILING)) = true then
        r.flags ||| FIRED else r.flags) =
      (if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then r.flags ||| FIRED
        else r.flags) := by simp only [fires]
  have fillSame : (if (r.kind == TWAP) = true then now else r.lastFill) =
      (if r.kind = TWAP then now else r.lastFill) := by simp only [beq_iff_eq]
  have self_ : f.self = { r with
      active := if r.remaining - q = 0 then 0 else r.active
      flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
        r.flags ||| FIRED else r.flags
      link := if r.remaining - q = 0 ∨ (f.linked = true ∧
        (s k.toNat).remaining - min q (s k.toNat).remaining = 0) then NONE else r.link
      remaining := r.remaining - q
      lastFill := if r.kind = TWAP then now else r.lastFill } := by
    rw [← flagsSame, ← fillSame]
    subst qdef
    simp only [← fdef, filledBy, ← least, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
  have other' : f.other = { s k.toNat with
      active := if (s k.toNat).remaining - min q (s k.toNat).remaining = 0 then 0 else (s k.toNat).active
      link := if (s k.toNat).remaining - min q (s k.toNat).remaining = 0 ∨ r.remaining - q = 0 then NONE
        else (s k.toNat).link
      remaining := (s k.toNat).remaining - min q (s k.toNat).remaining } := by
    subst qdef
    simp only [← fdef, filledBy, ← least, beq_iff_eq, Bool.or_eq_true]
  unfold filled
  dsimp only
  rw [rdef, qty]
  by_cases both : r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧ (s r.link.toNat).active ≠ 0 ∧
      (s r.link.toNat).market = r.market
  · have yes : f.linked = true := linked.mpr both
    have at_ := (other_ both.1 both.2.1).2
    have kept : ∀ x : Order, Audit.set s i.toNat x r.link.toNat = s r.link.toNat := fun x => ite_eq_right both.2.1
    simp only [kept, both, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [self_, other']
    simp only [yes, true_and, at_]
    by_cases empty : (s r.link.toNat).remaining - min q (s r.link.toNat).remaining = 0
    · simp only [empty, ↓reduceIte, true_or, or_true]
      unfold Audit.set
      by_cases ni : n = i.toNat
      · simp only [ni, ↓reduceIte, ne_eq]
      by_cases nj : n = r.link.toNat
      · simp only [nj, both.2.1, ↓reduceIte, both.2.2.2]
      · simp only [ni, nj, ↓reduceIte]
    · simp only [empty, ↓reduceIte, false_or, or_false]
      unfold Audit.set
      by_cases ni : n = i.toNat
      · simp only [ni, both.2.1.symm, ↓reduceIte, ne_eq]
      by_cases nj : n = r.link.toNat
      · simp only [nj, both.2.1, ↓reduceIte, both.2.2.2]
      · simp only [ni, nj, ↓reduceIte]
  · have no : ¬ f.linked = true := fun c => both (linked.mp c)
    have cond : ¬ (r.link.toNat < 8 ∧ r.link.toNat ≠ i.toNat ∧
        (Audit.set s i.toNat { r with
          remaining := r.remaining - q
          flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
            r.flags ||| FIRED else r.flags
          active := if r.remaining - q = 0 then 0 else r.active
          link := if r.remaining - q = 0 then NONE else r.link
          lastFill := if r.kind = TWAP then now else r.lastFill } r.link.toNat).active ≠ 0 ∧
        (Audit.set s i.toNat { r with
          remaining := r.remaining - q
          flags := if r.remaining - q ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then
            r.flags ||| FIRED else r.flags
          active := if r.remaining - q = 0 then 0 else r.active
          link := if r.remaining - q = 0 then NONE else r.link
          lastFill := if r.kind = TWAP then now else r.lastFill } r.link.toNat).market = r.market) := by
      rintro ⟨a, b, c, d⟩
      rw [show ∀ x : Order, Audit.set s i.toNat x r.link.toNat = s r.link.toNat from fun x => ite_eq_right b] at c d
      exact both ⟨a, b, c, d⟩
    rw [ite_eq_right cond, self_]
    simp only [no, Bool.false_eq_true, false_and, or_false, ↓reduceIte]
    unfold Audit.set
    split
    · rfl
    · rfl

theorem find_range {σ : Type} (f : Nat → Except UInt64 (Option σ)) (err : UInt64) (next : σ) :
    ∀ count start, StepLoop.find f err (List.range' start count) = .ok next →
      ∃ i, start ≤ i ∧ i < start + count ∧ f i = .ok (some next) ∧ ∀ k, start ≤ k → k < i → f k = .ok none := by
  intro count
  induction count with
  | zero => intro start h; cases h
  | succ count ih =>
    intro start h
    rw [List.range'_succ, StepLoop.find] at h
    cases here : f start with
    | error e => rw [here] at h; cases h
    | ok found =>
      rw [here] at h
      cases found with
      | some v =>
        injection h with h
        exact ⟨start, Nat.le_refl _, by omega, h ▸ here, fun k a b => absurd b (by omega)⟩
      | none =>
        obtain ⟨i, a, b, c, d⟩ := ih (start + 1) h
        refine ⟨i, by omega, by omega, c, fun k lo hi => ?_⟩
        by_cases first : k = start
        · exact first ▸ here
        · exact d k (by omega) hi

/-- One offer. `s` is the orders as the promise has them so far. -/
theorem answer_sound (now : UInt64) (ix book new : ByteArray) (j : Nat) (small : j < 8) (size : book.size = 896)
    (s : Orders) (agree : ∀ n < 8, (view book).order n = s n) (ran : answer now ix j book = .ok new) :
    ∃ a s', Audit.Answer now s (Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)) a s' ∧ new.size = 896 ∧
      (∀ n < 8, (view new).order n = s' n) ∧
      (∀ n < 8, (view new).quote n = if n = j then a else (view book).quote n) ∧
      byteArrayReadU32 new 0 = byteArrayReadU32 book 0 ∧ (view new).head = (view book).head := by
  unfold answer at ran
  dsimp only at ran
  generalize Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j) = o at ran ⊢
  cases good : isOffer o
  · simp only [good, Bool.not_false, ↓reduceIte] at ran
    cases ran
  simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.range_eq_range'] at ran
  have offer : (o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4) ∧ 0 < o.maxQty ∧ 0 < o.mark := by
    unfold isOffer at good
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, or_assoc] at good
    exact ⟨good.1.1, good.1.2, good.2⟩
  obtain ⟨iN, _, below, tried, earlier⟩ := find_range _ _ _ _ _ ran
  have i8 : iN < 8 := by omega
  -- what each slot answers
  have slot : ∀ m, m < 8 → ∀ next, tryOrder now o (16 + 16 * UInt64.ofNat j) book (UInt64.ofNat m) = .ok next →
      ∃ v, gateE now (s m) o = .ok v ∧ (next = none ↔ v = 0) ∧ ∀ d, next = some d →
        let i := UInt64.ofNat m
        let k := if (s m).link.toUInt64 < 8 then (s m).link.toUInt64 else i
        d = DslLifecycle.applyWordsBytes book
          ((filledBy now v (s m) o (s k.toNat) ((s m).link.toUInt64 < 8 && (s m).link.toUInt64 != i)).words
            (orderAt i) (orderAt k) (16 + 16 * UInt64.ofNat j)) := by
    intro m hm next h
    have mN : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' (by change m < 2 ^ 64; omega)
    have r_ : Order.readBytesAt book (orderAt (UInt64.ofNat m)) = s m := agree m hm
    unfold tryOrder fill at h
    dsimp only at h
    rw [r_] at h
    have kN : (if (s m).link.toUInt64 < 8 then (s m).link.toUInt64 else UInt64.ofNat m).toNat < 8 := by
      split
      · next c => exact UInt64.lt_iff_toNat_lt.mp c
      · rw [mN]; exact hm
    have t_ : Order.readBytesAt book (orderAt (if (s m).link.toUInt64 < 8 then (s m).link.toUInt64
          else UInt64.ofNat m)) =
        s (if (s m).link.toUInt64 < 8 then (s m).link.toUInt64 else UInt64.ofNat m).toNat := by
      refine Eq.trans ?_ (agree _ kN)
      change _ = Order.readBytesAt book (orderAt (UInt64.ofNat _))
      rw [UInt64.ofNat_toNat]
    rw [t_] at h
    cases g : gateE now (s m) o with
    | error e => rw [g] at h; cases h
    | ok v =>
      rw [g] at h
      refine ⟨v, rfl, ?_⟩
      cases z : (v == 0)
      · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, z, Bool.false_eq_true, ↓reduceIte, Option.map_some,
          Except.ok.injEq] at h
        subst h
        refine ⟨iff_of_false (fun c => by cases c) (beq_eq_false_iff_ne.mp z), fun d c => ?_⟩
        injection c with c
        exact c.symm
      · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, z, ↓reduceIte, Option.map_none,
          Except.ok.injEq] at h
        subst h
        exact ⟨iff_of_true rfl (beq_iff_eq.mp z), fun d c => by cases c⟩
  obtain ⟨v, gate, some_, made⟩ := slot iN i8 (some new) tried
  have nonzero : v ≠ 0 := fun c => by cases some_.mpr c
  have made := made new rfl
  dsimp only at made
  have iNat : (UInt64.ofNat iN).toNat = iN := UInt64.toNat_ofNat_of_lt' (by change iN < 2 ^ 64; omega)
  have jNat : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by change j < 2 ^ 64; omega)
  generalize idef : UInt64.ofNat iN = i at made iNat
  subst iNat
  have i_lt : i < 8 := UInt64.lt_iff_toNat_lt.mpr i8
  have j_lt : UInt64.ofNat j < 8 := UInt64.lt_iff_toNat_lt.mpr (by rw [jNat]; exact small)
  generalize kdef : (if (s i.toNat).link.toUInt64 < 8 then (s i.toNat).link.toUInt64 else i) = k at made
  have k_lt : k < 8 := by
    rw [← kdef]
    split
    · assumption
    · exact i_lt
  have kNat : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp k_lt
  have r_ : Order.readBytesAt book (orderAt i) = s i.toNat := by
    refine Eq.trans ?_ (agree _ i8)
    change _ = Order.readBytesAt book (orderAt (UInt64.ofNat _))
    rw [UInt64.ofNat_toNat]
  have t_ : Order.readBytesAt book (orderAt k) = s k.toNat := by
    refine Eq.trans ?_ (agree _ kNat)
    change _ = Order.readBytesAt book (orderAt (UInt64.ofNat _))
    rw [UInt64.ofNat_toNat]
  have apart : (decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) = true → k ≠ i := by
    intro c
    rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
    rw [← kdef, ite_eq_left c.1]
    exact c.2
  have view_ := filled_view book size i k (UInt64.ofNat j) i_lt k_lt j_lt now v o
    (decide ((s i.toNat).link.toUInt64 < 8) && (s i.toNat).link.toUInt64 != i) apart
  rw [r_, t_] at view_
  dsimp only at view_
  rw [← made] at view_
  obtain ⟨marker, head, quotes, orders⟩ := view_
  have same := filled_eq s i k i_lt now v o kdef.symm
  dsimp only at same
  generalize fdef : filledBy now v (s i.toNat) o (s k.toNat)
    ((s i.toNat).link.toUInt64 < 8 && (s i.toNat).link.toUInt64 != i) = f at made quotes orders same
  have price_ : f.price = v := by rw [← fdef]; rfl
  have qty_ : f.qty = min o.maxQty (cap (s i.toNat)) := by
    rw [← fdef, ← capOf_eq]
    rfl
  have eligible : Eligible now (s i.toNat) o v.toNat := (gate_iff gate offer.2.1 _).mpr ⟨rfl, nonzero⟩
  have qtyNonzero : f.qty ≠ 0 := by
    have capNonzero : cap (s i.toNat) ≠ 0 := by
      obtain ⟨_, _, rem, _, _, _, _, _, price, _⟩ := eligible
      unfold cap
      split
      · next twap =>
        have trigger : (s i.toNat).trigger ≠ 0 := by
          unfold Audit.Price at price
          have no1 : (s i.toNat).kind ≠ LIMIT := by rw [twap]; decide
          have no2 : ¬((s i.toNat).kind = STOP ∨ (s i.toNat).kind = TAKE) := by rw [twap]; decide
          have no3 : (s i.toNat).kind ≠ TRAILING := by rw [twap]; decide
          simp only [ite_eq_right no1, ite_eq_right no2, ite_eq_right no3] at price
          exact price.2.1
        change (if (s i.toNat).trigger ≤ (s i.toNat).remaining then (s i.toNat).trigger
          else (s i.toNat).remaining) ≠ 0
        split
        · exact trigger
        · exact rem
      · exact rem
    rw [qty_]
    change (if o.maxQty ≤ cap (s i.toNat) then o.maxQty else cap (s i.toNat)) ≠ 0
    split
    · intro c
      have := offer.2.1
      rw [c] at this
      exact UInt64.lt_irrefl _ this
    · exact capNonzero
  have newSize : new.size = 896 := by rw [made, DslLifecycle.applyWordsBytes_size, size]
  refine ⟨{ price := f.price, qty := f.qty }, filled now s i.toNat f.qty, ?_, newSize, fun n hn => ?_,
    fun n hn => ?_, marker, head⟩
  · refine ⟨offer.1, offer.2.1, offer.2.2, i.toNat, i8, price_.symm ▸ eligible, fun m hm p c => ?_, qty_,
      qtyNonzero, rfl⟩
    have miss := earlier m (Nat.zero_le _) hm
    obtain ⟨w, gate', none_, _⟩ := slot m (by omega) none miss
    exact ((gate_iff gate' offer.2.1 p).mp c).2 (none_.mp rfl)
  · have at_ := orders n hn
    change Order.readBytesAt new (256 + 80 * UInt64.ofNat n) = _
    rw [at_, ← same n]
    split
    · rfl
    split
    · rfl
    exact agree n hn
  · have at_ := quotes n hn
    rw [jNat] at at_
    exact at_

/-- The offers `start`, `start + 1`, ... of one request, one after the other. -/
theorem answers_from (now : UInt64) (ix : ByteArray) : ∀ (count start : Nat) (book new : ByteArray),
    start + count ≤ 8 → book.size = 896 → ∀ s : Orders, (∀ n < 8, (view book).order n = s n) →
    (List.range' start count).foldlM (fun t j => answer now ix j t) book = .ok new →
    ∃ answers s', Audit.Answers now s
        ((List.range' start count).map fun j => Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)) answers s' ∧
      (∀ n < 8, (view new).order n = s' n) ∧
      (∀ j < count, answers[j]? = some ((view new).quote (start + j))) ∧
      (∀ j < 8, j < start ∨ start + count ≤ j → (view new).quote j = (view book).quote j) ∧
      byteArrayReadU32 new 0 = byteArrayReadU32 book 0 ∧ (view new).head = (view book).head ∧ new.size = 896 := by
  intro count
  induction count with
  | zero =>
    intro start book new _ size s agree ran
    injection ran with ran
    subst ran
    exact ⟨[], s, rfl, agree, fun j h => absurd h (by omega), fun _ _ _ => rfl, rfl, rfl, size⟩
  | succ count ih =>
    intro start book new inside size s agree ran
    rw [List.range'_succ, List.foldlM_cons] at ran
    cases one : answer now ix start book with
    | error e => rw [one] at ran; cases ran
    | ok mid =>
    rw [one] at ran
    obtain ⟨a, s1, first, midSize, orders, quotes, marker, head⟩ :=
      answer_sound now ix book mid start (by omega) size s agree one
    obtain ⟨rest, s', more, orders', quotes', kept, marker', head', size'⟩ :=
      ih (start + 1) mid new (by omega) midSize s1 orders ran
    refine ⟨a :: rest, s', ?_, orders', fun j hj => ?_, fun j hj away => ?_, marker'.trans marker,
      head'.trans head, size'⟩
    · rw [List.range'_succ, List.map_cons]
      exact ⟨s1, first, more⟩
    · cases j with
      | zero =>
        have here := kept start (by omega) (.inl (by omega))
        rw [quotes start (by omega), ite_eq_left rfl] at here
        rw [Nat.add_zero, here]
        rfl
      | succ j =>
        rw [List.getElem?_cons_succ, quotes' j (by omega), show start + 1 + j = start + (j + 1) by omega]
    · rw [kept j hj (by omega), quotes j hj, ite_eq_right (by omega)]

end Percolator.LimitBook
