import Percolator.LimitBook.FillStep
import Percolator.LimitBook.FillStore

/-!
# The compiled loop does what `answer` says (`percolator-lean#277`)
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.PassedWalk LeanSVM.Verify.StepHandler Percolator
  LeanSVM.Verify.HandlerContract

theorem ceil_eval (a b : UInt64) (s : SvmState) :
    mulDiv64Ceil a b 10000 s = match stepE a b with
      | .ok v => .ok v s
      | .error e => .err e s := by
  unfold mulDiv64Ceil stepE
  by_cases zero : (a == 0 || b == 0) = true
  · have product : a.toNat * b.toNat = 0 := by
      rcases Bool.or_eq_true_iff.mp zero with h | h
      all_goals simp [beq_iff_eq.mp h]
    simp only [product, Nat.zero_add, Nat.reduceDiv, Nat.reducePow, Nat.zero_lt_succ, ↓reduceIte, zero,
      Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure, SolanaM.pure]
    rfl
  have nonzero : (10000 : UInt64) ≠ 0 := by decide
  have d : (10000 : UInt64).toNat = 10000 := rfl
  simp only [zero, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.require, Pure.pure,
    SolanaM.pure, show ((10000 : UInt64) != 0) = true from rfl, mulDiv64_eval, d, ne_eq, nonzero, not_false_eq_true,
    true_and]
  generalize product : a.toNat * b.toNat = n
  by_cases fits : n / 10000 < 2 ^ 64
  · simp only [fits, ↓reduceIte]
    have q : (UInt64.ofNat (n / 10000)).toNat = n / 10000 := UInt64.toNat_ofNat_of_lt' fits
    have low : (a * b).toNat = n % 2 ^ 64 := by rw [UInt64.toNat_mul, product]
    have exact_ : (if (a ||| b) ≤ 0xFFFFFFFF then ((a * b) % 10000 == 0)
        else (UInt64.ofNat (n / 10000) * 10000 == a * b)) = (n % 10000 == 0) := by
      split
      · next small =>
        have le : ∀ x : UInt64, x ≤ (a ||| b) → x.toNat < 2 ^ 32 := fun x h => by
          have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans h small)
          have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
          omega
        have ha := le a UInt64.left_le_or
        have hb := le b UInt64.right_le_or
        have : n < 2 ^ 64 := by
          rw [← product]
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ha hb) (by decide)
        have value : ((a * b) % 10000).toNat = n % 10000 := by
          rw [UInt64.toNat_mod, low, d, Nat.mod_eq_of_lt this]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← value, ← UInt64.toNat_inj]
        rfl
      · have value : (UInt64.ofNat (n / 10000) * 10000).toNat = (n / 10000 * 10000) % 2 ^ 64 := by
          rw [UInt64.toNat_mul, q, d]
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, value, low]
        omega
    have ceil : (n + 9999) / 10000 = n / 10000 + (if n % 10000 = 0 then 0 else 1) := by
      split
      all_goals omega
    have finish : ∀ z : Bool, z = (n % 10000 == 0) →
        (if z = true then (SolanaM.pure (UInt64.ofNat (n / 10000)) : SolanaM UInt64)
          else checkedAdd64 (UInt64.ofNat (n / 10000)) 1) s =
        match (if (n + 9999) / 10000 < 2 ^ 64 then (Except.ok (UInt64.ofNat ((n + 9999) / 10000)) :
          Except UInt64 UInt64)
          else .error Err.arithmeticOverflow) with
        | .ok v => .ok v s
        | .error e => .err e s := by
      intro z same
      subst same
      by_cases rest : n % 10000 = 0
      · have up : (n + 9999) / 10000 = n / 10000 := by rw [ceil]; simp [rest]
        simp only [rest, beq_self_eq_true, ↓reduceIte, up, fits]
        rfl
      · have up : (n + 9999) / 10000 = n / 10000 + 1 := by rw [ceil]; simp [rest]
        have no : (n % 10000 == 0) = false := beq_false_of_ne rest
        have one : (1 : UInt64).toNat = 1 := rfl
        have add := (Query.Scalar.add (UInt64.ofNat (n / 10000)) 1).valid s
        change checkedAdd64 _ _ s = Query.result s _ at add
        simp only [no, Bool.false_eq_true, ↓reduceIte, add, Query.Scalar.add, q, one, up]
        by_cases small : n / 10000 + 1 < 2 ^ 64
        · simp only [small, ↓reduceIte, Query.result]
          rw [UInt64.ofNat_add]
          rfl
        · simp only [small, ↓reduceIte, Query.result]
    split
    · next small =>
      rw [if_pos small] at exact_
      exact finish _ exact_
    · next large =>
      rw [if_neg large] at exact_
      exact finish _ exact_
  · have : ¬ (n + 9999) / 10000 < 2 ^ 64 := by omega
    simp only [fits, this, ↓reduceIte]

theorem mulDiv_eval (a b : UInt64) (s : SvmState) :
    mulDiv64 a b 10000 s = match mulDivE a b 10000 with
      | .ok v => .ok v s
      | .error e => .err e s := by
  rw [mulDiv64_eval]
  unfold mulDivE
  split
  all_goals rfl

section one
variable {s : SvmState} {d ix : Ptr} {book data : ByteArray}

theorem priceOf_eval (m : Held s d book) (q : Held s ix data) (size : book.size = 896) (now i at_ : UInt64)
    (below : i < 8) (inside : at_.toNat + 48 ≤ data.size) :
    priceOf (d + orderAt i) (ix + at_) now s =
      match priceE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) with
      | .ok v => .ok v s
      | .error e => .err e s := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ k : UInt64, k.toNat < 80 → (orderAt i + k).toNat < book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have o64 : ∀ k : UInt64, k.toNat + 8 ≤ 80 → (orderAt i + k).toNat + 8 ≤ book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have it : ∀ k : UInt64, k.toNat + 8 ≤ 48 → (at_ + k).toNat + 8 ≤ data.size := fun k h => by
    have := q.room
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  unfold priceOf
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, m.load8 (orderAt i) 1 (o8 1 (by decide)),
    m.load8 (orderAt i) 2 (o8 2 (by decide)), m.load8 (orderAt i) 3 (o8 3 (by decide)),
    m.load64 (orderAt i) 16 (o64 16 (by decide)), q.load64 at_ 32 (it 32 (by decide)),
    q.load64 at_ 40 (it 40 (by decide)), m.load64 (orderAt i) 24 (o64 24 (by decide)),
    m.load64 (orderAt i) 48 (o64 48 (by decide))]
  unfold priceE Order.readBytesAt Offer.readBytesAt
  dsimp only
  generalize byteArrayRead book (orderAt i + 1).toNat = kind
  generalize (byteArrayRead book (orderAt i + 2).toNat != 0) = buys
  generalize byteArrayReadU64 book (orderAt i + 16).toNat = limit
  generalize byteArrayReadU64 data (at_ + 32).toNat = mark
  generalize byteArrayReadU64 data (at_ + 40).toNat = band
  generalize byteArrayReadU64 book (orderAt i + 24).toNat = trigger
  generalize byteArrayReadU64 book (orderAt i + 48).toNat = param
  by_cases limitKind : (kind == LIMIT) = true
  · simp only [limitKind, ↓reduceIte]
    by_cases none : (limit == 0) = true
    · simp only [none, ↓reduceIte]
      rfl
    · simp only [none, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, m.load8 (orderAt i) 3 (o8 3 (by decide))]
      split
      all_goals
        cases buys
        all_goals rfl
  simp only [limitKind, Bool.false_eq_true, ↓reduceIte]
  by_cases stopKind : (kind == STOP || kind == TAKE) = true
  · simp only [stopKind, ↓reduceIte]
    generalize (byteArrayRead book (orderAt i + 3).toNat &&& FIRED != 0) = fired
    generalize ((kind == STOP) != buys) = under
    generalize (!(fired || decide (if under = true then mark ≤ trigger else trigger ≤ mark))) = waiting
    cases waiting
    · simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.bind, mulDiv_eval, Bind.bind, Except.bind]
      cases mulDivE mark band 10000 with
      | error e => rfl
      | ok widest =>
        dsimp only
        cases mulDivE mark param 10000 with
        | error e => rfl
        | ok asked => rfl
    · rfl
  simp only [stopKind, Bool.false_eq_true, ↓reduceIte]
  by_cases trailKind : (kind == TRAILING) = true
  · simp only [trailKind, ↓reduceIte]
    split
    · rfl
    · simp only [SolanaM.bind, ceil_eval, Bind.bind, Except.bind]
      cases stepE trigger param with
      | error e => rfl
      | ok step =>
        dsimp only
        generalize (byteArrayRead book (orderAt i + 3).toNat &&& FIRED != 0) = fired
        cases buys
        · simp only [Bool.false_eq_true, ↓reduceIte]
          generalize (decide (step < trigger) && decide (mark ≤ trigger - step)) = met
          cases fired
          all_goals cases met
          all_goals rfl
        · simp only [↓reduceIte]
          generalize (decide (trigger ≤ mark) && decide (step ≤ mark - trigger)) = met
          cases fired
          all_goals cases met
          all_goals rfl
  simp only [trailKind, Bool.false_eq_true, ↓reduceIte]
  by_cases twapKind : (kind == TWAP) = true
  · simp only [twapKind, ↓reduceIte]
    by_cases none : (trigger == 0) = true
    · simp only [none, ↓reduceIte]
      rfl
    · simp only [none, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, m.load64 (orderAt i) 56 (o64 56 (by decide))]
      generalize byteArrayReadU64 book (orderAt i + 56).toNat = last
      generalize (last == 0 || decide (last ≤ now) && decide (param ≤ now - last)) = due
      cases due
      all_goals rfl
  simp only [twapKind, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem tryRec_eval (room : d.toNat + 896 < 2 ^ 64) (m : Held s d book) (q : Held s ix data) (size : book.size = 896)
    (now i at_ quoteAt : UInt64)
    (below : i < 8) (inside : at_.toNat + 48 ≤ data.size) (quoteIn : quoteAt.toNat + 16 ≤ 896) :
    match tryOrder now (Offer.readBytesAt data at_) quoteAt book i with
    | .ok none => tryRec (d) (ix + at_) (d + quoteAt) now i s = .ok false s
    | .ok (some next) => ∃ post, tryRec d (ix + at_) (d + quoteAt) now i s = .ok true post ∧ Stepped d book next s post
    | .error e => tryRec d (ix + at_) (d + quoteAt) now i s = .err e s := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp below
  have o8 : ∀ k : UInt64, k.toNat < 80 → (orderAt i + k).toNat < book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have o64 : ∀ k : UInt64, k.toNat + 8 ≤ 80 → (orderAt i + k).toNat + 8 ≤ book.size := fun k h => by
    rw [order_toNat i k below (by omega), size]
    omega
  have it : ∀ k : UInt64, k.toNat + 8 ≤ 48 → (at_ + k).toNat + 8 ≤ data.size := fun k h => by
    have := q.room
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have it8 : ∀ k : UInt64, k.toNat < 48 → (at_ + k).toNat < data.size := fun k h => by
    have := q.room
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have l0 := m.load8 (orderAt i) 0 (o8 0 (by decide))
  have l1 := m.load8 (orderAt i) 1 (o8 1 (by decide))
  have l2 := m.load8 (orderAt i) 2 (o8 2 (by decide))
  have l3 := m.load8 (orderAt i) 3 (o8 3 (by decide))
  have l8 := m.load64 (orderAt i) 8 (o64 8 (by decide))
  have l16 := m.load64 (orderAt i) 16 (o64 16 (by decide))
  have l32 := m.load64 (orderAt i) 32 (o64 32 (by decide))
  have l40 := m.load64 (orderAt i) 40 (o64 40 (by decide))
  have t0 := q.load8 at_ 0 (it8 0 (by decide))
  have t1 := q.load8 at_ 1 (it8 1 (by decide))
  have t2 := q.load8 at_ 2 (it8 2 (by decide))
  have t8 := q.load64 at_ 8 (it 8 (by decide))
  have t32 := q.load64 at_ 32 (it 32 (by decide))
  have price := priceOf_eval m q size now i at_ below inside
  have mainOr : ∀ (r : Order) (o : Offer), r = Order.readBytesAt book (orderAt i) → o = Offer.readBytesAt data at_ →
      open_ now r o = false → tryOrder now o quoteAt book i = .ok none := by
    intro r o hr ho closed
    unfold tryOrder fill gateE
    subst hr
    simp only [closed, Bool.not_false, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, BEq.rfl,
      Except.map, Option.map_none]
  unfold tryRec
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, l0]
  by_cases c1 : (byteArrayRead book (orderAt i + 0).toNat == 0) = true
  · rw [mainOr _ _ rfl rfl (by
      simp [open_, Order.readBytesAt, Offer.readBytesAt, bne] at c1 ⊢
      simp [c1])]
    simp only [c1, ↓reduceIte, SolanaM.pure]
  simp only [c1, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, l8, t8]
  by_cases c2 : (byteArrayReadU64 book (orderAt i + 8).toNat != byteArrayReadU64 data (at_ + 8).toNat) = true
  · rw [mainOr _ _ rfl rfl (by
      simp [open_, Order.readBytesAt, Offer.readBytesAt, bne] at c2 ⊢
      simp [c2])]
    simp only [c2, ↓reduceIte, SolanaM.pure]
  simp only [c2, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, l32]
  by_cases c3 : (byteArrayReadU64 book (orderAt i + 32).toNat == 0) = true
  · rw [mainOr _ _ rfl rfl (by
      simp [open_, Order.readBytesAt, Offer.readBytesAt, bne] at c3 ⊢
      simp [c3])]
    simp only [c3, ↓reduceIte, SolanaM.pure]
  simp only [c3, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, l40]
  by_cases c4 : (!(byteArrayReadU64 book (orderAt i + 40).toNat == 0 ||
      decide (now ≤ byteArrayReadU64 book (orderAt i + 40).toNat))) = true
  · rw [mainOr _ _ rfl rfl (by
      simp [open_, Order.readBytesAt, Offer.readBytesAt, bne] at c4 ⊢
      intro _ _ _ h
      exact absurd h (not_or.mpr ⟨c4.1, UInt64.not_le.mpr c4.2⟩))]
    simp only [c4, ↓reduceIte, SolanaM.pure]
  simp only [c4, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure,
    show loadU8 (ix + at_) 0 s = .ok (byteArrayRead data (at_ + 0).toNat) s from t0, t1, l2]
  by_cases c5 : ((byteArrayRead book (orderAt i + 2).toNat != 0) ==
      (byteArrayRead data (at_ + 0).toNat != 1 && byteArrayRead data (at_ + 1).toNat != 0 ||
        byteArrayRead data (at_ + 0).toNat == 1 && byteArrayRead data (at_ + 1).toNat == 0)) = true
  · rw [mainOr _ _ rfl rfl (by
      unfold open_ takerBuysOf
      simp only [Order.readBytesAt, Offer.readBytesAt, UInt64.add_zero] at c5 ⊢
      simp only [bne] at c5 ⊢
      simp only [c5, Bool.not_true, Bool.and_false, Bool.false_and])]
    simp only [c5, ↓reduceIte, SolanaM.pure]
  simp only [c5, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, l3]
  by_cases c6 : (byteArrayRead book (orderAt i + 3).toNat &&& REDUCE_ONLY != 0 &&
      byteArrayRead data (at_ + 0).toNat != 1) = true
  · rw [mainOr _ _ rfl rfl (by
      unfold open_
      simp only [Order.readBytesAt, Offer.readBytesAt, UInt64.add_zero] at c6 ⊢
      have h := Bool.and_eq_true_iff.mp c6
      have no : ((byteArrayRead book (orderAt i + 3).toNat &&& REDUCE_ONLY) == 0 ||
          byteArrayRead data at_.toNat == 1) = false := by
        simp only [bne, Bool.not_eq_true'] at h
        rw [h.1, h.2]
        rfl
      simp only [no, Bool.and_false, Bool.false_and])]
    simp only [c6, ↓reduceIte, SolanaM.pure]
  simp only [c6, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, t2]
  by_cases c7 : (byteArrayRead book (orderAt i + 3).toNat &&& NOT_IN_RAMP != 0 &&
      byteArrayRead data (at_ + 2).toNat &&& 3 != 0) = true
  · rw [mainOr _ _ rfl rfl (by
      unfold open_
      simp only [Order.readBytesAt, Offer.readBytesAt, UInt64.add_zero] at c7 ⊢
      have h := Bool.and_eq_true_iff.mp c7
      have no : ((byteArrayRead book (orderAt i + 3).toNat &&& NOT_IN_RAMP) == 0 ||
          (byteArrayRead data (at_ + 2).toNat &&& 3) == 0) = false := by
        simp only [bne, Bool.not_eq_true'] at h
        rw [h.1, h.2]
        rfl
      simp only [no, Bool.and_false, Bool.false_and])]
    simp only [c7, ↓reduceIte, SolanaM.pure]
  simp only [c7, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure, t32, l16]
  by_cases c8 : ((byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY != 0) &&
      (byteArrayReadU64 book (orderAt i + 16).toNat == 0 ||
        !(if (byteArrayRead book (orderAt i + 2).toNat != 0) = true then
            decide (byteArrayReadU64 book (orderAt i + 16).toNat ≤ byteArrayReadU64 data (at_ + 32).toNat)
          else decide (byteArrayReadU64 data (at_ + 32).toNat ≤ byteArrayReadU64 book (orderAt i + 16).toNat)))) = true
  · have closed : ∀ r : Order, ∀ o : Offer, r = Order.readBytesAt book (orderAt i) →
        o = Offer.readBytesAt data at_ → open_ now r o = false := by
      intro r o hr ho
      subst hr ho
      unfold open_
      have h := c8
      simp only [Order.readBytesAt, Offer.readBytesAt, UInt64.add_zero]
      have last : ((byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY) == 0 ||
          byteArrayReadU64 book (orderAt i + 16).toNat != 0 &&
            (if (byteArrayRead book (orderAt i + 2).toNat != 0) = true then
              decide (byteArrayReadU64 book (orderAt i + 16).toNat ≤ byteArrayReadU64 data (at_ + 32).toNat)
            else decide (byteArrayReadU64 data (at_ + 32).toNat ≤ byteArrayReadU64 book (orderAt i + 16).toNat)))
          = false := by
        cases hpo : ((byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY) == 0)
        · cases hlim : (byteArrayReadU64 book (orderAt i + 16).toNat == 0)
          · cases hb : (byteArrayRead book (orderAt i + 2).toNat != 0)
            all_goals simp_all [bne]
          · simp only [bne, hpo, hlim, Bool.not_true, Bool.false_and, Bool.or_false]
        · simp only [bne, hpo, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h
      exact Bool.and_eq_false_imp.mpr fun _ => last
    rw [mainOr _ _ rfl rfl (closed _ _ rfl rfl)]
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp c8
    simp only [h1, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp h2 with z | z
    · simp only [z, ↓reduceIte, SolanaM.pure]
    · cases zero : (byteArrayReadU64 book (orderAt i + 16).toNat == 0)
      · simp only [z, Bool.false_eq_true, ↓reduceIte, SolanaM.pure]
      · simp only [↓reduceIte, SolanaM.pure]
  have po : (byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY != 0) = false ∨
      ((byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY != 0) = true ∧
        (byteArrayReadU64 book (orderAt i + 16).toNat == 0) = false ∧
        (!(if (byteArrayRead book (orderAt i + 2).toNat != 0) = true then
            decide (byteArrayReadU64 book (orderAt i + 16).toNat ≤ byteArrayReadU64 data (at_ + 32).toNat)
          else decide (byteArrayReadU64 data (at_ + 32).toNat ≤ byteArrayReadU64 book (orderAt i + 16).toNat)))
            = false) := by
    cases hp : (byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY != 0)
    · exact .inl rfl
    · refine .inr ⟨rfl, ?_⟩
      rw [hp, Bool.true_and, Bool.or_eq_true, not_or] at c8
      exact ⟨Bool.eq_false_iff.mpr c8.1, Bool.eq_false_iff.mpr c8.2⟩
  have opened : open_ now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) = true := by
    have no : ∀ x y : Bool, ¬(!x && !y) = true → (x || y) = true := by decide
    have h1 : ((Order.readBytesAt book (orderAt i)).active != 0) = true := by
      simpa [bne, Order.readBytesAt] using c1
    have h2 : ((Order.readBytesAt book (orderAt i)).market == (Offer.readBytesAt data at_).market) = true := by
      simpa [bne, Order.readBytesAt, Offer.readBytesAt] using c2
    have h3 : ((Order.readBytesAt book (orderAt i)).remaining != 0) = true := by
      simpa [bne, Order.readBytesAt] using c3
    have h4 : ((Order.readBytesAt book (orderAt i)).expiry == 0 ||
        decide (now ≤ (Order.readBytesAt book (orderAt i)).expiry)) = true := by
      cases h : (byteArrayReadU64 book (orderAt i + 40).toNat == 0 ||
        decide (now ≤ byteArrayReadU64 book (orderAt i + 40).toNat))
      · exact absurd (by rw [h]; rfl) c4
      · exact h
    have h5 : (((Order.readBytesAt book (orderAt i)).buys != 0) != takerBuysOf (Offer.readBytesAt data at_))
        = true := by
      cases h : ((byteArrayRead book (orderAt i + 2).toNat != 0) ==
        (byteArrayRead data (at_ + 0).toNat != 1 && byteArrayRead data (at_ + 1).toNat != 0 ||
          byteArrayRead data (at_ + 0).toNat == 1 && byteArrayRead data (at_ + 1).toNat == 0))
      · simp only [UInt64.add_zero] at h
        change (!_) = true
        simpa [Order.readBytesAt, Offer.readBytesAt, takerBuysOf] using h
      · exact absurd h c5
    have h6 : (((Order.readBytesAt book (orderAt i)).flags &&& REDUCE_ONLY) == 0 ||
        (Offer.readBytesAt data at_).mode == 1) = true := by
      refine no _ _ fun h => c6 ?_
      simpa [bne, Order.readBytesAt, Offer.readBytesAt] using h
    have h7 : (((Order.readBytesAt book (orderAt i)).flags &&& NOT_IN_RAMP) == 0 ||
        ((Offer.readBytesAt data at_).market_ &&& 3) == 0) = true := by
      refine no _ _ fun h => c7 ?_
      simpa [bne, Order.readBytesAt, Offer.readBytesAt] using h
    have h8 : (((Order.readBytesAt book (orderAt i)).flags &&& POST_ONLY) == 0 ||
        ((Order.readBytesAt book (orderAt i)).limit != 0 &&
          (if ((Order.readBytesAt book (orderAt i)).buys != 0) = true then
              decide ((Order.readBytesAt book (orderAt i)).limit ≤ (Offer.readBytesAt data at_).mark)
            else decide ((Offer.readBytesAt data at_).mark ≤ (Order.readBytesAt book (orderAt i)).limit)))) = true := by
      rcases po with h | ⟨_, z, w⟩
      · have : ((byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY) == 0) = true := by
          simpa [bne] using h
        exact Bool.or_eq_true_iff.mpr (.inl this)
      · refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩))
        · change (!(byteArrayReadU64 book (orderAt i + 16).toNat == 0)) = true
          rw [z]
          rfl
        · have := congrArg (!·) w
          simp only [Bool.not_not, Bool.not_false] at this
          exact this
    unfold open_
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    rfl
  have after : ∀ K : SolanaM Bool, (if (byteArrayRead book (orderAt i + 3).toNat &&& POST_ONLY != 0) = true then
        if (byteArrayReadU64 book (orderAt i + 16).toNat == 0) = true then SolanaM.pure false
        else
          if (!(if (byteArrayRead book (orderAt i + 2).toNat != 0) = true then
              decide (byteArrayReadU64 book (orderAt i + 16).toNat ≤ byteArrayReadU64 data (at_ + 32).toNat)
            else decide (byteArrayReadU64 data (at_ + 32).toNat ≤ byteArrayReadU64 book (orderAt i + 16).toNat)))
              = true then SolanaM.pure false
          else K
      else K) = K := by
    intro K
    rcases po with h | ⟨h, z, w⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
    · simp only [h, z, w, Bool.false_eq_true, ↓reduceIte]
  simp only [after]
  simp only [SolanaM.bind, price]
  have gate : gateE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) =
      (priceE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) >>= fun p =>
        if p == 0 || p > MAX_PRICE then Except.ok 0
        else
          (if !(((Offer.readBytesAt data at_).mode == 1 || (Offer.readBytesAt data at_).mode == 4) &&
              (Offer.readBytesAt data at_).takerLimit != 0) then
            mulDivE (Offer.readBytesAt data at_).mark (Offer.readBytesAt data at_).band 10000 >>= fun widest =>
              Except.ok (decide ((if (Offer.readBytesAt data at_).mark <= p then
                p - (Offer.readBytesAt data at_).mark else (Offer.readBytesAt data at_).mark - p) > widest))
          else Except.ok false) >>= fun away =>
            Except.ok (if away then 0
              else if (Offer.readBytesAt data at_).takerLimit != 0 &&
                !(if takerBuysOf (Offer.readBytesAt data at_) then p <= (Offer.readBytesAt data at_).takerLimit
                  else (Offer.readBytesAt data at_).takerLimit <= p) then 0
              else if (((Order.readBytesAt book (orderAt i)).flags &&& ALL_OR_NOTHING) != 0 ||
                  (Order.readBytesAt book (orderAt i)).kind == TWAP) &&
                  (Offer.readBytesAt data at_).maxQty < capOf (Order.readBytesAt book (orderAt i)) then 0
              else if (if (Offer.readBytesAt data at_).maxQty <= capOf (Order.readBytesAt book (orderAt i)) then
                  (Offer.readBytesAt data at_).maxQty else capOf (Order.readBytesAt book (orderAt i))) == 0 then 0
              else p)) := by
    unfold gateE
    rw [opened]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine congrArg _ (funext fun p => ?_)
    split
    · rfl
    split
    · cases mulDivE (Offer.readBytesAt data at_).mark (Offer.readBytesAt data at_).band 10000 with
      | error e => rfl
      | ok widest =>
        simp only [Bind.bind, Except.bind, decide_eq_true_eq]
        repeat' split
        all_goals rfl
    · simp only [Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals rfl
  cases priced : priceE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) with
  | error e =>
    have failed : tryOrder now (Offer.readBytesAt data at_) quoteAt book i = .error e := by
      unfold tryOrder fill
      dsimp only
      rw [gate, priced]
      rfl
    rw [failed]
  | ok p =>
    have t16 := q.load64 at_ 16 (it 16 (by decide))
    have t24 := q.load64 at_ 24 (it 24 (by decide))
    have t40 := q.load64 at_ 40 (it 40 (by decide))
    dsimp only
    have outcome : ∀ g, gateE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) = .ok g →
        tryOrder now (Offer.readBytesAt data at_) quoteAt book i = .ok (if g == 0 then none else
          some (DslLifecycle.applyWordsBytes book ((filledBy now g (Order.readBytesAt book (orderAt i))
            (Offer.readBytesAt data at_) (Order.readBytesAt book (orderAt
              (if (Order.readBytesAt book (orderAt i)).link.toUInt64 < 8 then
                (Order.readBytesAt book (orderAt i)).link.toUInt64 else i)))
            ((Order.readBytesAt book (orderAt i)).link.toUInt64 < 8 &&
              (Order.readBytesAt book (orderAt i)).link.toUInt64 != i)).words (orderAt i)
            (orderAt (if (Order.readBytesAt book (orderAt i)).link.toUInt64 < 8 then
              (Order.readBytesAt book (orderAt i)).link.toUInt64 else i)) quoteAt))) := by
      intro g h
      unfold tryOrder fill
      dsimp only
      rw [h]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases (g == 0)
      all_goals rfl
    have refused : gateE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) = .ok 0 →
        tryOrder now (Offer.readBytesAt data at_) quoteAt book i = .ok none := fun h => outcome 0 h
    have failedBy : ∀ e, gateE now (Order.readBytesAt book (orderAt i)) (Offer.readBytesAt data at_) = .error e →
        tryOrder now (Offer.readBytesAt data at_) quoteAt book i = .error e := by
      intro e h
      unfold tryOrder fill
      dsimp only
      rw [h]
      rfl
    rw [priced] at gate
    change gateE _ _ _ = (if (p == 0 || decide (p > MAX_PRICE)) = true then _ else _) at gate
    by_cases c9 : (p == 0 || decide (p > MAX_PRICE)) = true
    · rw [if_pos c9] at gate
      rw [refused gate]
      simp only [c9, ↓reduceIte, SolanaM.pure]
    rw [if_neg c9] at gate
    simp only [c9, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, t24]
    simp only [Offer.readBytesAt, UInt64.add_zero] at gate
    by_cases wide : (!((byteArrayRead data at_.toNat == 1 || byteArrayRead data at_.toNat == 4) &&
        byteArrayReadU64 data (at_ + 24).toNat != 0)) = true
    case' pos =>
      simp only [wide, ↓reduceIte, Bind.bind, Except.bind] at gate
      simp only [UInt64.add_zero, wide, ↓reduceIte, SolanaM.bind, t40, mulDiv_eval]
      cases band : mulDivE (byteArrayReadU64 data (at_ + 32).toNat) (byteArrayReadU64 data (at_ + 40).toNat) 10000
      case error e =>
        rw [band] at gate
        rw [failedBy e gate]
      case' ok widest =>
        rw [band] at gate
        simp only [Bind.bind, Except.bind] at gate
        dsimp only
        by_cases away : (if byteArrayReadU64 data (at_ + 32).toNat ≤ p then
            p - byteArrayReadU64 data (at_ + 32).toNat else byteArrayReadU64 data (at_ + 32).toNat - p) > widest
        · rw [refused (gate.trans (congrArg Except.ok (if_pos (decide_eq_true away))))]
          simp only [away, ↓reduceIte, SolanaM.pure]
        replace gate := gate.trans (congrArg Except.ok (if_neg fun h => away (of_decide_eq_true h)))
        simp only [away, ↓reduceIte]
    case' neg =>
      simp only [wide, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at gate
      simp only [UInt64.add_zero, wide, Bool.false_eq_true, ↓reduceIte]
    all_goals
      by_cases limited : (byteArrayReadU64 data (at_ + 24).toNat != 0 &&
          !(if (byteArrayRead data at_.toNat != 1 && byteArrayRead data (at_ + 1).toNat != 0 ||
              byteArrayRead data at_.toNat == 1 && byteArrayRead data (at_ + 1).toNat == 0) = true then
              decide (p ≤ byteArrayReadU64 data (at_ + 24).toNat)
            else decide (byteArrayReadU64 data (at_ + 24).toNat ≤ p))) = true
      · have both := Bool.and_eq_true_iff.mp limited
        rw [refused (gate.trans (congrArg Except.ok (if_pos limited)))]
        rw [if_pos both.1, if_pos both.2]
        rfl
      replace gate := gate.trans (congrArg Except.ok (if_neg limited))
      have passes : ∀ next : SolanaM Bool, (if (byteArrayReadU64 data (at_ + 24).toNat != 0) = true then
          if (!(if (byteArrayRead data at_.toNat != 1 && byteArrayRead data (at_ + 1).toNat != 0 ||
              byteArrayRead data at_.toNat == 1 && byteArrayRead data (at_ + 1).toNat == 0) = true then
              decide (p ≤ byteArrayReadU64 data (at_ + 24).toNat)
            else decide (byteArrayReadU64 data (at_ + 24).toNat ≤ p))) = true then
            SolanaM.pure false
          else next
        else next) = next := by
        intro next
        cases nonzero : (byteArrayReadU64 data (at_ + 24).toNat != 0)
        · rfl
        · rw [nonzero, Bool.true_and] at limited
          simp only [limited, Bool.false_eq_true, ↓reduceIte]
      simp only [passes, SolanaM.bind, l1]
      have l24 := m.load64 (orderAt i) 24 (o64 24 (by decide))
      rw [cap_step l24]
      have capIs : (if (byteArrayRead book (orderAt i + 1).toNat == TWAP) = true then
            (if byteArrayReadU64 book (orderAt i + 24).toNat ≤ byteArrayReadU64 book (orderAt i + 32).toNat then
              byteArrayReadU64 book (orderAt i + 24).toNat else byteArrayReadU64 book (orderAt i + 32).toNat)
          else byteArrayReadU64 book (orderAt i + 32).toNat) = capOf (Order.readBytesAt book (orderAt i)) := rfl
      rw [capIs]
      simp only [SolanaM.bind, t16]
      by_cases aon : ((byteArrayRead book (orderAt i + 3).toNat &&& ALL_OR_NOTHING != 0 ||
            byteArrayRead book (orderAt i + 1).toNat == TWAP) &&
          decide (byteArrayReadU64 data (at_ + 16).toNat < capOf (Order.readBytesAt book (orderAt i)))) = true
      · rw [refused (gate.trans (congrArg Except.ok (if_pos aon)))]
        simp only [aon, ↓reduceIte, SolanaM.pure]
      by_cases zero : ((if byteArrayReadU64 data (at_ + 16).toNat ≤ capOf (Order.readBytesAt book (orderAt i)) then
            byteArrayReadU64 data (at_ + 16).toNat else capOf (Order.readBytesAt book (orderAt i))) == 0) = true
      · rw [refused (gate.trans (congrArg Except.ok ((if_neg aon).trans (if_pos zero))))]
        simp only [aon, zero, Bool.false_eq_true, ↓reduceIte, SolanaM.pure]
      have gate' := gate.trans (congrArg Except.ok ((if_neg aon).trans (if_neg zero)))
      have nonzero : (p == 0) = false := by
        cases h : (p == 0)
        · rfl
        · exact absurd (by rw [h]; rfl) c9
      rw [outcome p gate']
      simp only [nonzero, aon, zero, Bool.false_eq_true, ↓reduceIte]
      exact finish room m size now i quoteAt p (Offer.readBytesAt data at_) below quoteIn
        (byteArrayRead book (orderAt i + 1).toNat == TWAP) rfl

end one

end Percolator.LimitBook
