import Percolator.Matchers.Proofs.LimitHistory

/-! # The Limit order book's sentences about one quote -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM.Verify.Handler (ClockNow)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.LimitBook Percolator.LimitBook.Audit

theorem onlySixCalls : Audit.OnlySixCalls := by
  intro op d six ok
  have ran := d.ran ok
  have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) d.c d.metas d.sg d.ix d.pid
      d.committed d.calls := table ▸ ran
  obtain ⟨-, handler, member, -⟩ := RanCalling.row d.fits ran Proofs.unique
  rw [d.opcode.2] at member
  have listed := List.mem_map_of_mem (f := Prod.fst) member
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by simpa [rows] using listed
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd six (by decide)

theorem emptyRefused : Audit.EmptyRefused := by
  intro c c' ms sg ix pid bounds ran
  exact (Ran.row bounds (table ▸ ran) Proofs.unique).1

/-- A market order trades within its slippage of the mark and within the market's band. -/
theorem marketOrderPrice : Audit.MarketOrderPrice := by
  intro now r a p positive eligible none off
  have mark : 0 < a.mark.toNat := UInt64.lt_iff_toNat_lt.mp positive
  have price : Price now.slot r a.mark a.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  -- the raw price is within `slip` of the mark
  have within : ∀ (buys : Bool) (slip : Nat),
      p = marketPrice buys a.mark r.limit slip →
      (p - a.mark.toNat) + (a.mark.toNat - p) ≤ slip := by
    intro buys slip is
    unfold marketPrice at is
    rw [ite_eq_left none] at is
    cases buys
    · simp only [Bool.false_eq_true, ↓reduceIte] at is
      split at is <;> omega
    · simp only [↓reduceIte] at is
      omega
  unfold Price at price
  dsimp only at price
  split at price
  · exact absurd none price.1
  split at price
  · next kind =>
    have close := within _ _ price.2
    refine ⟨Nat.le_trans close (Nat.min_le_right _ _), ?_⟩
    rw [ite_eq_left kind]
    exact Nat.le_trans close (Nat.min_le_left _ _)
  next kinds =>
  have zero : off = 0 := by
    split at price
    · exact Nat.le_zero.mp (within _ 0 price.2.2.2)
    · exact Nat.le_zero.mp (within _ 0 price.2.2.2)
  exact ⟨zero ▸ Nat.zero_le _, by rw [ite_eq_right kinds]; exact zero⟩

/-! ### What a quote cannot change -/

/-- Order by order: the terms stay, the size does not grow, nothing comes alive. -/
def Shrinks (s s' : Orders) : Prop := ∀ n,
  (s' n).kind = (s n).kind ∧ (s' n).buys = (s n).buys ∧ (s' n).market = (s n).market ∧ (s' n).limit = (s n).limit ∧
  (s' n).expiry = (s n).expiry ∧ (s' n).param = (s n).param ∧ (s' n).trigger = (s n).trigger ∧
  (s' n).remaining ≤ (s n).remaining ∧ ((s' n).active ≠ 0 → (s n).active ≠ 0) ∧
  (s' n).flags &&& 0x0F = (s n).flags &&& 0x0F ∧ ((s n).flags &&& FIRED ≠ 0 → (s' n).flags &&& FIRED ≠ 0)

theorem Shrinks.refl (s : Orders) : Shrinks s s := fun _ =>
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, UInt64.le_refl _, id, rfl, id⟩

theorem Shrinks.trans {a b c : Orders} (one : Shrinks a b) (two : Shrinks b c) : Shrinks a c := fun n => by
  obtain ⟨k1, b1, m1, l1, e1, p1, t1, r1, a1, f1, g1⟩ := one n
  obtain ⟨k2, b2, m2, l2, e2, p2, t2, r2, a2, f2, g2⟩ := two n
  exact ⟨k2.trans k1, b2.trans b1, m2.trans m1, l2.trans l1, e2.trans e1, p2.trans p1, t2.trans t1,
    UInt64.le_trans r2 r1, fun h => a1 (a2 h), f2.trans f1, fun h => g2 (g1 h)⟩

theorem sub_le_self (a b : UInt64) (le : b ≤ a) : a - b ≤ a := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ le]
  omega

theorem min_le_right' (q r : UInt64) : min q r ≤ r := by
  show (if q ≤ r then q else r) ≤ r
  split
  · assumption
  · exact UInt64.le_refl _

theorem fired_low (f : UInt8) : (f ||| FIRED) &&& 0x0F = f &&& 0x0F ∧ (f ||| FIRED) &&& FIRED ≠ 0 := by
  have all : ∀ n < 256, (UInt8.ofNat n ||| FIRED) &&& 0x0F = UInt8.ofNat n &&& 0x0F ∧
      (UInt8.ofNat n ||| FIRED) &&& FIRED ≠ 0 := by decide +kernel
  have := all f.toNat f.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-- `Shrinks` for one order. -/
def Smaller (o o' : Order) : Prop :=
  o'.kind = o.kind ∧ o'.buys = o.buys ∧ o'.market = o.market ∧ o'.limit = o.limit ∧
  o'.expiry = o.expiry ∧ o'.param = o.param ∧ o'.trigger = o.trigger ∧
  o'.remaining ≤ o.remaining ∧ (o'.active ≠ 0 → o.active ≠ 0) ∧
  o'.flags &&& 0x0F = o.flags &&& 0x0F ∧ (o.flags &&& FIRED ≠ 0 → o'.flags &&& FIRED ≠ 0)

theorem shrinks_set (s : Orders) (k : Nat) (o : Order) (small : Smaller (s k) o) : Shrinks s (Audit.set s k o) := by
  intro n
  unfold Audit.set
  split
  · next same => subst same; exact small
  · exact Shrinks.refl s n

theorem filled_shrinks (now : UInt64) (s : Orders) (i : Nat) (held q : UInt64) (enough : q ≤ (s i).remaining) :
    Shrinks s (Audit.filled now s i held q) ∧
      ((Audit.filled now s i held q) i).remaining ≤ (s i).remaining - q := by
  have low := fired_low (s i).flags
  unfold Audit.filled
  dsimp only
  have below : (if Completes (s i) held q then 0 else (s i).remaining - q) ≤ (s i).remaining - q := by
    split
    · exact UInt64.zero_le
    · exact UInt64.le_refl _
  generalize (if Completes (s i) held q then 0 else (s i).remaining - q) = rem at below ⊢
  have left : rem ≤ (s i).remaining := UInt64.le_trans below (sub_le_self _ _ enough)
  generalize made : ({ (s i) with
    remaining := rem,
    flags := if rem ≠ 0 ∧ ((s i).kind = STOP ∨ (s i).kind = TAKE ∨ (s i).kind = TRAILING) then
      (s i).flags ||| FIRED else (s i).flags,
    active := if rem = 0 then 0 else (s i).active,
    link := if rem = 0 then NONE else (s i).link,
    lastFill := if (s i).kind = TWAP then now else (s i).lastFill } : Order) = r'
  have self : Smaller (s i) r' := by
    subst made
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, left, fun live => ?_, ?_, fun was => ?_⟩
    · change (if rem = 0 then (0 : UInt8) else (s i).active) ≠ 0 at live
      split at live
      · exact absurd rfl live
      · exact live
    · show (if _ then _ else _) &&& _ = _
      split
      · exact low.1
      · rfl
    · show (if _ then _ else _) &&& _ ≠ _
      split
      · exact low.2
      · exact was
  have remaining : r'.remaining ≤ (s i).remaining - q := by subst made; exact below
  have first : Shrinks s (Audit.set s i r') := shrinks_set s i r' self
  have at_i : (Audit.set s i r') i = r' := ite_eq_left rfl
  split
  · next linked =>
    obtain ⟨-, apart, -, -⟩ := linked
    generalize j_is : (s i).link.toNat = j at apart ⊢
    have other : (Audit.set s i r') j = s j := ite_eq_right apart
    rw [other]
    have less : (s j).remaining - min q (s j).remaining ≤ (s j).remaining :=
      sub_le_self _ _ (min_le_right' _ _)
    split
    · have second : Shrinks (Audit.set s i r') (Audit.set (Audit.set s i r') j
          { (s j) with remaining := 0, active := 0, link := NONE }) := by
        refine shrinks_set _ _ _ ?_
        rw [other]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, UInt64.zero_le, fun live => absurd rfl live, rfl, id⟩
      refine ⟨first.trans (second.trans (shrinks_set _ _ _ ?_)), ?_⟩
      · have kept : (Audit.set (Audit.set s i r') j
            { (s j) with remaining := 0, active := 0, link := NONE }) i = r' :=
          (ite_eq_right (Ne.symm apart)).trans at_i
        rw [kept]
        subst made
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, UInt64.le_refl _, id, rfl, id⟩
      · simp only [Audit.set, ↓reduceIte]
        exact below
    · refine ⟨first.trans (shrinks_set _ _ _ ?_), ?_⟩
      · rw [other]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, less, id, rfl, id⟩
      · show ((Audit.set (Audit.set s i r') j _) i).remaining ≤ _
        unfold Audit.set
        rw [ite_eq_right (Ne.symm apart), ite_eq_left rfl]
        exact remaining
  · exact ⟨first, by rw [at_i]; exact remaining⟩

/-! ### Each quote comes from one order -/

/-- What order `r` allows of the quote `q`. -/
def Within (r : Order) (q : LimitBook.Quote) : Prop :=
  r.active ≠ 0 ∧ 0 < q.qty ∧ (r.limit ≠ 0 → if r.buys ≠ 0 then q.price ≤ r.limit else r.limit ≤ q.price)

theorem price_within (now : UInt64) (r : Order) (mark band : UInt64) (p : Nat) (positive : 0 < p)
    (price : Price now r mark band p)
    (limited : r.limit ≠ 0) : if r.buys ≠ 0 then p ≤ r.limit.toNat else r.limit.toNat ≤ p := by
  have market : ∀ slip, p = marketPrice (decide (r.buys ≠ 0)) mark r.limit slip →
      if r.buys ≠ 0 then p ≤ r.limit.toNat else r.limit.toNat ≤ p := by
    intro slip is
    unfold marketPrice at is
    dsimp only at is
    rw [ite_eq_right limited] at is
    by_cases buys : r.buys ≠ 0
    · rw [ite_eq_left buys]
      simp only [buys, decide_true, ↓reduceIte, ne_eq, not_false_eq_true] at is
      repeat' split at is
      all_goals omega
    · rw [ite_eq_right buys]
      simp only [buys, decide_false, Bool.false_eq_true, ↓reduceIte] at is
      repeat' split at is
      all_goals omega
  unfold Price at price
  dsimp only at price
  have low : ∀ a b : UInt64, (min a b).toNat ≤ b.toNat := fun a b =>
    UInt64.le_iff_toNat_le.mp (min_le_right' a b)
  have high : ∀ a b : UInt64, b.toNat ≤ (max a b).toNat := fun a b => by
    change b.toNat ≤ (if a ≤ b then b else a).toNat
    split
    · exact Nat.le_refl _
    · next h => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h))
  split at price
  · obtain ⟨-, is⟩ := price
    subst is
    repeat' split
    all_goals
      first
        | exact low _ _
        | exact high _ _
        | exact Nat.le_refl _
        | contradiction
  split at price
  · exact market _ price.2
  split at price
  · exact market _ price.2.2.2
  · exact market _ price.2.2.2

/-- One row takes from one order, within its terms. -/
theorem answer_takes (now : ClockNow) (s s' : Orders) (a : MatcherRow) (q : LimitBook.Quote)
    (one : Answer now s a q s') :
    ∃ i < 8, CanAnswer now (s i) a q.price.toNat ∧ Within (s i) q ∧ Shrinks s s' ∧
      q.qty.toNat + (s' i).remaining.toNat ≤ (s i).remaining.toNat ∧
      s' = Audit.filled now.slot s i a.makerContracts q.qty := by
  obtain ⟨-, -, -, i, small, eligible, -, qty, nonzero, after⟩ := one
  have capped : mostFor (s i) a ≤ (s i).remaining := by
    have whole : cap (s i) ≤ (s i).remaining := by
      unfold cap
      split
      · exact min_le_right' _ _
      · exact UInt64.le_refl _
    unfold mostFor
    split
    · refine UInt64.le_trans ?_ whole
      show (if cap (s i) ≤ a.makerContracts then cap (s i) else a.makerContracts) ≤ cap (s i)
      split
      · exact UInt64.le_refl _
      · next more => exact UInt64.le_of_lt (UInt64.not_le.mp more)
    · exact whole
  have enough : q.qty ≤ (s i).remaining := by
    rw [qty]
    refine UInt64.le_trans ?_ capped
    exact min_le_right' _ _
  obtain ⟨shrinks, left⟩ := filled_shrinks now.slot s i a.makerContracts q.qty enough
  have positive : 0 < q.price.toNat := eligible.2.2.2.2.2.2.2.2.2.1
  refine ⟨i, small, eligible, ⟨eligible.1, ?_, fun limited => ?_⟩, after ▸ shrinks, ?_, after⟩
  · exact UInt64.pos_iff_ne_zero.mpr nonzero
  · have := price_within now.slot (s i) a.mark a.bandBps _ positive eligible.2.2.2.2.2.2.2.2.1 limited
    split
    · next buys =>
      rw [ite_eq_left buys] at this
      exact UInt64.le_iff_toNat_le.mpr this
    · next buys =>
      rw [ite_eq_right buys] at this
      exact UInt64.le_iff_toNat_le.mpr this
  · rw [after]
    have left := UInt64.le_iff_toNat_le.mp left
    rw [UInt64.toNat_sub_of_le _ _ enough] at left
    have := UInt64.le_iff_toNat_le.mp enough
    omega

/-- What is taken from order `i`, if the quote at position `j` comes from order `slots[j]`. -/
def takenFrom (answers : List LimitBook.Quote) (slots : List Nat) (i : Nat) : Nat :=
  (((answers.zip slots).filter (·.2 = i)).map (·.1.qty.toNat)).sum

theorem answers_take (now : ClockNow) : ∀ (rows : List MatcherRow) (answers : List LimitBook.Quote) (s s' : Orders),
    Answers now s rows answers s' → ∃ slots : List Nat, slots.length = answers.length ∧
      (∀ x ∈ answers.zip slots, x.2 < 8 ∧ InTime now.unixTime (s x.2) ∧ Within (s x.2) x.1) ∧ Shrinks s s' ∧
      ∀ i, takenFrom answers slots i + (s' i).remaining.toNat ≤ (s i).remaining.toNat
  | [], [], s, s', same => by
    subst same
    exact ⟨[], rfl, (fun _ m => nomatch m), Shrinks.refl _, fun i => by simp [takenFrom]⟩
  | _ :: os, a :: as, s, s', ⟨mid, one, more⟩ => by
    obtain ⟨i, small, can, within, first, took, -⟩ := answer_takes now s mid _ a one
    obtain ⟨slots, length, each, rest, sums⟩ := answers_take now os as mid s' more
    refine ⟨i :: slots, congrArg (· + 1) length, fun x member => ?_, first.trans rest, fun k => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact ⟨small, can.2.2.2.1, within⟩
      obtain ⟨lt, inTime, live, positive, price⟩ := each x member
      obtain ⟨-, buys, -, limit, expiry, -, -, -, alive, -, -⟩ := first x.2
      refine ⟨lt, by unfold InTime at inTime ⊢; rwa [expiry] at inTime, alive live, positive, fun limited => ?_⟩
      rw [← buys, ← limit]
      exact price (limit.symm ▸ limited)
    · have tail := sums k
      unfold takenFrom at tail ⊢
      rw [List.zip_cons_cons, List.filter_cons]
      by_cases same : i = k
      · subst same
        simp only [decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := UInt64.le_iff_toNat_le.mp (first k).2.2.2.2.2.2.2.1
        omega
  | [], _ :: _, _, _, no => no.elim
  | _ :: _, [], _, _, no => no.elim

theorem answers_length (now : ClockNow) : ∀ (rows : List MatcherRow) (answers : List LimitBook.Quote) (s s' : Orders),
    Answers now s rows answers s' → answers.length = rows.length
  | [], [], _, _, _ => rfl
  | _ :: os, _ :: as, _, _, ⟨mid, _, more⟩ => congrArg (· + 1) (answers_length now os as mid _ more)
  | [], _ :: _, _, _, no => no.elim
  | _ :: _, [], _, _, no => no.elim

theorem limitAndSize : Audit.LimitAndSize := by
  intro d ok
  obtain ⟨-, ⟨answers, s', promised, -, -, orders, quotes, -⟩, -⟩ := quote_both d ok
  obtain ⟨slots, length, each, -, sums⟩ := answers_take _ _ _ _ _ promised
  have many : answers.length = d.count := by
    rw [answers_length _ _ _ _ _ promised]
    simp [Audit.Quoting.rows]
  have listed : answers = (List.range d.count).map (view d.book.new.data).quote := by
    refine List.ext_getElem? fun j => ?_
    by_cases small : j < d.count
    · rw [quotes j small, List.getElem?_map, List.getElem?_range small]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  have picked : slots = (List.range d.count).map fun j => slots.getD j 0 := by
    refine List.ext_getElem (by simp [length, many]) fun j lt _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  have pairs : answers.zip slots =
      (List.range d.count).map fun j => ((view d.book.new.data).quote j, slots.getD j 0) := by
    conv => lhs; rw [listed, picked]
    rw [List.zip_map']
  have of_row : ∀ j < d.count, ((view d.book.new.data).quote j, slots.getD j 0) ∈ answers.zip slots :=
    fun j small => pairs ▸ List.mem_map.mpr ⟨j, List.mem_range.mpr small, rfl⟩
  refine ⟨fun j => slots.getD j 0, fun j small => ?_, fun i small => ?_⟩
  · exact ⟨(each _ (of_row j small)).1, (each _ (of_row j small)).2.2⟩
  · have := sums i
    unfold takenFrom at this
    rw [pairs, List.filter_map, List.map_map] at this
    rw [orders i small]
    exact this

/-! ### Orders past their time -/

/-- A fill writes the order it takes and that order's linked partner, and no link is ever made. -/
theorem filled_links (now : UInt64) (s : Orders) (i : Nat) (held q : UInt64) :
    (∀ k, k ≠ i → k ≠ (s i).link.toNat → Audit.filled now s i held q k = s k) ∧
    ∀ k, (Audit.filled now s i held q k).link = (s k).link ∨ (Audit.filled now s i held q k).link = NONE := by
  have kept : ∀ (c : Prop) [Decidable c] (x : UInt8), (if c then NONE else x) = x ∨ (if c then NONE else x) = NONE := by
    intro c _ x
    split
    · exact .inr rfl
    · exact .inl rfl
  unfold Audit.filled
  dsimp only
  generalize (if Completes (s i) held q then 0 else (s i).remaining - q) = rem
  constructor
  · intro k hi hj
    repeat' split
    all_goals simp [Audit.set, hi, hj]
  · intro k
    repeat' split
    all_goals
      simp only [Audit.set]
      repeat' split
      all_goals try subst_vars
      all_goals try dsimp only
      all_goals first
        | exact .inr rfl
        | exact .inl rfl
        | exact kept _ _
        | (exfalso; simp_all)

/-- What the quote leaves of an order past its time. -/
def PastKept (time : UInt64) (s s' : Orders) : Prop :=
  ∀ k < 8, ¬InTime time (s k) → s' k = s k ∨
    ∃ i < 8, InTime time (s i) ∧ (s i).link.toNat = k ∧ (s' i).remaining < (s i).remaining

theorem answers_in_time (now : ClockNow) : ∀ (rows : List MatcherRow) (answers : List LimitBook.Quote) (s s' : Orders),
    Answers now s rows answers s' → Audit.FilledInTime now s rows answers s' ∧ PastKept now.unixTime s s'
  | [], [], s, s', same => by
    subst same
    exact ⟨rfl, fun _ _ _ => .inl rfl⟩
  | _ :: os, a :: as, s, s', ⟨mid, one, more⟩ => by
    obtain ⟨filledRest, kept⟩ := answers_in_time now os as mid s' more
    obtain ⟨i, small, can, within, shrinks, took, after⟩ := answer_takes now s mid _ a one
    obtain ⟨-, -, -, later, -⟩ := answers_take now os as mid s' more
    have inTime : InTime now.unixTime (s i) := can.2.2.2.1
    have some_ : a.qty ≠ 0 := UInt64.pos_iff_ne_zero.mp within.2.1
    have timely : ∀ n, InTime now.unixTime (mid n) ↔ InTime now.unixTime (s n) := fun n => by
      obtain ⟨-, -, -, -, expiry, -⟩ := shrinks n
      unfold InTime
      rw [expiry]
    refine ⟨⟨i, small, inTime, can.2.2.2.2.2.2.2.2.1, some_, after ▸ filledRest⟩, fun k lt past => ?_⟩
    obtain ⟨others, links⟩ := filled_links now.slot s i _ a.qty
    rw [← after] at others links
    have took_ : (mid i).remaining.toNat < (s i).remaining.toNat := by
      have : 0 < a.qty.toNat := UInt64.lt_iff_toNat_lt.mp within.2.1
      omega
    rcases kept k lt (fun t => past ((timely k).mp t)) with same | ⟨j, few, jTime, names, less⟩
    · by_cases untouched : mid k = s k
      · exact .inl (same.trans untouched)
      have partner : k = (s i).link.toNat :=
        Classical.byContradiction fun no => untouched (others k (fun e => past (e ▸ inTime)) no)
      have rest := UInt64.le_iff_toNat_le.mp (later i).2.2.2.2.2.2.2.1
      exact .inr ⟨i, small, inTime, partner.symm, UInt64.lt_iff_toNat_lt.mpr (by omega)⟩
    · refine .inr ⟨j, few, (timely j).mp jTime, ?_, ?_⟩
      · rcases links j with same | none_
        · rw [← same]; exact names
        · rw [none_] at names
          exact absurd (names ▸ lt) (by decide)
      · have one := UInt64.lt_iff_toNat_lt.mp less
        have two := UInt64.le_iff_toNat_le.mp (shrinks j).2.2.2.2.2.2.2.1
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  | [], _ :: _, _, _, no => no.elim
  | _ :: _, [], _, _, no => no.elim

theorem neverAfterItsTime : Audit.NeverAfterItsTime := by
  intro d ok
  obtain ⟨-, ⟨answers, s', promised, -, -, orders, quotes, -⟩, -⟩ := quote_both d ok
  have many : answers.length = d.count := by
    rw [answers_length _ _ _ _ _ promised]
    simp [Audit.Quoting.rows]
  have listed : answers = (List.range d.count).map (view d.book.new.data).quote := by
    refine List.ext_getElem? fun j => ?_
    by_cases small : j < d.count
    · rw [quotes j small, List.getElem?_map, List.getElem?_range small]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  obtain ⟨fills, kept⟩ := answers_in_time _ _ _ _ _ promised
  refine ⟨⟨s', listed ▸ fills, orders⟩, fun k small past => ?_⟩
  rcases kept k small past with same | ⟨i, few, inTime, names, less⟩
  · exact .inl ((orders k small).trans same)
  · exact .inr ⟨i, few, inTime, names, by rw [orders i few]; exact less⟩

/-- The quantity and price that one row gets are ones Percolator accepts. -/
theorem answers_good (now : ClockNow) : ∀ (rows : List MatcherRow) (quotes : List LimitBook.Quote) (s s' : Orders),
    Answers now s rows quotes s' → ∀ (j : Nat) (a : MatcherRow) (q : LimitBook.Quote), rows[j]? = some a →
      quotes[j]? = some q → 0 < q.price ∧ q.price ≤ MAX_PRICE ∧ 0 < q.qty ∧ q.qty ≤ a.qty
  | [], [], _, _, _, _, _, _, row, _ => nomatch row
  | _ :: rows, _ :: quotes, s, s', ⟨mid, one, more⟩, j, a', q', row, quoted => by
    cases j with
    | zero =>
      cases Option.some.inj row
      cases Option.some.inj quoted
      obtain ⟨-, -, -, i, -, eligible, -, qty, nonzero, -⟩ := one
      obtain ⟨-, -, -, -, -, -, -, -, -, positive, within, -⟩ := eligible
      refine ⟨UInt64.lt_iff_toNat_lt.mpr positive, UInt64.le_iff_toNat_le.mpr within,
        UInt64.pos_iff_ne_zero.mpr nonzero, ?_⟩
      rw [qty]
      show (if _ ≤ _ then _ else _) ≤ _
      split
      · exact UInt64.le_refl _
      · next more => exact UInt64.le_of_lt (UInt64.not_le.mp more)
    | succ j => exact answers_good now rows quotes mid s' more j a' q' row quoted
  | [], _ :: _, _, _, no, _, _, _, _, _ => no.elim
  | _ :: _, [], _, _, no, _, _, _, _, _ => no.elim

theorem quoteGoodAnswer : Audit.QuoteGoodAnswer := by
  intro d ok
  obtain ⟨allowed, ⟨quotes, s', promised, marker, head, -, told, -⟩, ⟨-, -, size⟩, -⟩ := quote_both d ok
  obtain ⟨-, -, -, few, -, -, isBook, -⟩ := allowed
  have long : d.book.new.data.size = 896 := by
    rw [size]; exact isBook.2.2.1
  have status := congrArg Head.status head
  have number := congrArg Head.seq head
  change byteArrayReadU32 d.book.new.data 4 = 0 at status
  change byteArrayReadU64 d.book.new.data 8 = d.number at number
  refine ⟨?_, marker, status, number, fun j small => ?_⟩
  · rw [long]; decide
  have lt : j < 8 := Nat.lt_of_lt_of_le small few
  have row : d.rows[j]? = Option.some (MatcherRequest.row d.ix j) := by
    unfold Audit.Quoting.rows
    rw [List.getElem?_map, List.getElem?_range small]
    rfl
  have at_ : ∀ j < 8, (16 + 16 * UInt64.ofNat j : UInt64).toNat = 16 + 16 * j ∧
      (16 + 16 * UInt64.ofNat j + 8 : UInt64).toNat = 24 + 16 * j := by decide
  have price : ((view d.book.new.data).quote j).price =
      byteArrayReadU64 d.book.new.data (MatcherAnswerAt.price j) :=
    congrArg (byteArrayReadU64 d.book.new.data) (at_ j lt).1
  have qty : ((view d.book.new.data).quote j).qty = byteArrayReadU64 d.book.new.data (MatcherAnswerAt.qty j) :=
    congrArg (byteArrayReadU64 d.book.new.data) (at_ j lt).2
  have good := answers_good _ _ _ _ _ promised j _ _ row (told j small)
  rw [price, qty] at good
  exact good

end Percolator.LimitBook.Proofs
