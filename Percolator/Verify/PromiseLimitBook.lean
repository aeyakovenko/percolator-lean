import Percolator.Matchers.Proofs.LimitPromises

/-!
# The Limit book: what one row of a successful quote did

For the older named promises (`AbstractCompanionSuite`, `TypedEwmaAndOcoSpecs`). `Answered` picks, inside a
successful quote, the row `j`, the orders as they were when it was answered and the order that answered it.
-/
set_option autoImplicit false

namespace Percolator.Verify.PromiseLimitBook
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.LimitBook.Proofs (onlyIf effects)

/-- Row `j` of the quote `d` was answered by order `i`: `before` are the orders after the rows before it, and the
answer is what the book says after the quote. -/
def Answered (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow) : Prop :=
  let q := (view d.book.new.data).quote j
  (∃ quotes, Answers d.c.slot (view d.book.old.data).order (d.rows.take j) quotes before) ∧
  d.rows[j]? = some a ∧ i < 8 ∧ CanAnswer d.c.slot (before i) a q.price.toNat ∧
  (∀ k < 8, ∀ p, CanAnswer d.c.slot (before k) a p →
    ¬ Better a.takerBuys p q.price.toNat ∧ (p = q.price.toNat → i ≤ k)) ∧
  q.qty = min a.qty (mostFor (before i) a) ∧ q.qty ≠ 0 ∧
  ∃ rest after, Answers d.c.slot (filled d.c.slot before i q.qty) (d.rows.drop (j + 1)) rest after ∧
    ∀ k < 8, (view d.book.new.data).order k = after k

theorem answers_split (now : UInt64) (rows : List MatcherRow) :
    ∀ (s s' : Orders) (quotes : List LimitBook.Quote) (j : Nat) (a : MatcherRow), Answers now s rows quotes s' →
      rows[j]? = some a → ∃ before mid q, Answers now s (rows.take j) (quotes.take j) before ∧
        quotes[j]? = some q ∧ Answer now before a q mid ∧
        Answers now mid (rows.drop (j + 1)) (quotes.drop (j + 1)) s' := by
  induction rows with
  | nil => intro _ _ _ j _ _ found; simp at found
  | cons first others ih =>
    intro s s' quotes j a run found
    cases quotes with
    | nil => exact absurd run (by simp [Answers])
    | cons q more =>
      simp only [Answers] at run
      obtain ⟨mid, one, rest⟩ := run
      cases j with
      | zero =>
        cases Option.some.inj found
        exact ⟨s, mid, q, by simp [Answers], rfl, one, rest⟩
      | succ n =>
        obtain ⟨before, mid', q', start, at_, answer, after⟩ := ih mid s' more n a rest found
        exact ⟨before, mid', q', ⟨mid, one, start⟩, at_, answer, after⟩

/-- Every row of a successful quote was answered. -/
theorem answered (d : Quoting) (ok : d.ok) (j : Nat) (small : j < d.count) :
    ∃ before i a, Answered d j before i a := by
  obtain ⟨effect, -, -⟩ := effects.2.2.1 d ok
  unfold Quoting.Effect at effect
  obtain ⟨quotes, after, run, -, -, orders, told, -⟩ := effect
  have found : d.rows[j]? = some (MatcherRequest.row d.ix j) := by
    unfold Quoting.rows
    rw [List.getElem?_map, List.getElem?_range small]
    rfl
  obtain ⟨before, mid, q, start, at_, answer, rest⟩ := answers_split d.c.slot d.rows _ _ _ j _ run found
  obtain ⟨-, -, -, i, isSmall, eligible, best, size, some_, next⟩ := answer
  have isQuote : (view d.book.new.data).quote j = q := by
    have := told j small
    rw [at_] at this
    exact (Option.some.inj this).symm
  subst isQuote next
  exact ⟨before, i, _, ⟨_, start⟩, found, isSmall, eligible, best, size, some_, _, after, rest, orders⟩

theorem filled_inactive (now : UInt64) (s : Orders) (i k : Nat) (q : UInt64) (empty : (s k).active = 0) :
    (filled now s i q k).active = 0 := by
  unfold filled
  dsimp only
  repeat' split
  all_goals
    simp only [Audit.set]
    repeat' split
    all_goals
      subst_vars
      simp_all

theorem set_other (s : Orders) (m k : Nat) (o : Order) (other : k ≠ m) : Audit.set s m o k = s k :=
  ite_eq_right other

theorem filled_unchanged (now : UInt64) (s : Orders) (i k : Nat) (q : UInt64) (empty : (s k).active = 0)
    (other : k ≠ i) : filled now s i q k = s k := by
  unfold filled
  dsimp only
  simp only [apply_ite (fun orders : Orders => orders k), set_other _ _ _ _ other]
  by_cases same : k = (s i).link.toNat
  · refine ite_eq_right fun partner => partner.2.2.1 ?_
    rw [← same, set_other _ _ _ _ other]
    exact empty
  · simp only [set_other _ _ _ _ same, set_other _ _ _ _ other, ite_self]

theorem answers_unchanged (now : UInt64) (k : Nat) (rows : List MatcherRow) :
    ∀ (s s' : Orders) (quotes : List LimitBook.Quote), Answers now s rows quotes s' → (s k).active = 0 →
      s' k = s k := by
  induction rows with
  | nil =>
    intro s s' quotes run _
    cases quotes with
    | nil => simp only [Answers] at run; rw [run]
    | cons => exact absurd run (by simp [Answers])
  | cons row others ih =>
    intro s s' quotes run empty
    cases quotes with
    | nil => exact absurd run (by simp [Answers])
    | cons q more =>
      simp only [Answers] at run
      obtain ⟨mid, ⟨-, -, -, i, -, eligible, -, -, -, next⟩, rest⟩ := run
      have other : k ≠ i := fun same => eligible.1 (same ▸ empty)
      have still : mid k = s k := next ▸ filled_unchanged now s i k q.qty empty other
      rw [ih mid s' more rest (still ▸ empty), still]

theorem answers_inactive (now : UInt64) (k : Nat) (rows : List MatcherRow) :
    ∀ (s s' : Orders) (quotes : List LimitBook.Quote), Answers now s rows quotes s' → (s k).active = 0 →
      (s' k).active = 0 := by
  induction rows with
  | nil =>
    intro s s' quotes run empty
    cases quotes with
    | nil => simp only [Answers] at run; rw [run]; exact empty
    | cons => exact absurd run (by simp [Answers])
  | cons row others ih =>
    intro s s' quotes run empty
    cases quotes with
    | nil => exact absurd run (by simp [Answers])
    | cons q more =>
      simp only [Answers] at run
      obtain ⟨mid, ⟨-, -, -, i, -, -, -, -, -, next⟩, rest⟩ := run
      exact ih mid s' more rest (next ▸ filled_inactive now s i k q.qty empty)

/-- An untriggered stop or take-profit order answers an offer only at a mark on its side of the trigger. -/
theorem eligible_stop (now : UInt64) (r : Order) (a : MatcherRow) (p : Nat)
    (eligible : CanAnswer now r a p) (untriggered : r.flags &&& FIRED = 0) :
    (r.kind = STOP → (r.buys ≠ 0 → r.trigger ≤ a.mark) ∧ (¬r.buys ≠ 0 → a.mark ≤ r.trigger)) ∧
    (r.kind = TAKE → (r.buys ≠ 0 → a.mark ≤ r.trigger) ∧ (¬r.buys ≠ 0 → r.trigger ≤ a.mark)) := by
  have price : Price now r a.mark a.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  constructor
  all_goals
    intro kind
    have notLimit : r.kind ≠ LIMIT := by rw [kind]; decide
    have market : r.kind = STOP ∨ r.kind = TAKE := by rw [kind]; decide
    unfold Price at price
    dsimp only at price
    rw [ite_eq_right notLimit, ite_eq_left market] at price
    have fired := price.1
    unfold Triggered at fired
    rcases fired with old | now
    · exact absurd untriggered old
    rw [kind] at now
    simp only [show (TAKE : UInt8) ≠ STOP by decide, ite_false, ite_true] at now
    refine ⟨fun buys => ?_, fun sells => ?_⟩
    · rwa [ite_eq_left buys] at now
    · rwa [ite_eq_right sells] at now

/-- An untriggered trailing order answers an offer only after the mark moved back by its share of the watermark. -/
theorem eligible_trailing (now : UInt64) (r : Order) (a : MatcherRow) (p : Nat)
    (eligible : CanAnswer now r a p) (untriggered : r.flags &&& FIRED = 0) (kind : r.kind = TRAILING) :
    let step := (r.trigger.toNat * r.param.toNat + 9999) / 10000
    (r.buys ≠ 0 → r.trigger.toNat + step ≤ a.mark.toNat) ∧
      (¬r.buys ≠ 0 → step < r.trigger.toNat ∧ a.mark.toNat ≤ r.trigger.toNat - step) := by
  have price : Price now r a.mark a.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  have notLimit : r.kind ≠ LIMIT := by rw [kind]; decide
  have notMarket : ¬(r.kind = STOP ∨ r.kind = TAKE) := by rw [kind]; decide
  unfold Price at price
  dsimp only at price
  rw [ite_eq_right notLimit, ite_eq_right notMarket, ite_eq_left kind] at price
  have fired := price.2.2.1
  unfold Triggered at fired
  rcases fired with old | now
  · exact absurd untriggered old
  rw [kind] at now
  simp only [show (TRAILING : UInt8) ≠ STOP by decide, show (TRAILING : UInt8) ≠ TAKE by decide, ite_false] at now
  refine ⟨fun buys => ?_, fun sells => ?_⟩
  · rwa [ite_eq_left buys] at now
  · rwa [ite_eq_right sells] at now


/-- What `filled` does to a live partner. A partner that is used up is
deactivated and both links are cleared. -/
theorem filled_partner (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) :
    let j := (s i).link.toNat
    j < 8 → j ≠ i → (s j).active ≠ 0 → (s j).market = (s i).market →
    (filled now s i q j).remaining = (s j).remaining - min q (s j).remaining ∧
    ((s j).remaining - min q (s j).remaining = 0 →
      (filled now s i q j).active = 0 ∧ (filled now s i q j).link = NONE ∧ (filled now s i q i).link = NONE) := by
  intro j small other live market
  have atJ : ∀ o : Order, Audit.set s i o (s i).link.toNat = s (s i).link.toNat := fun o => by
    unfold Audit.set; exact ite_eq_right other
  unfold filled
  dsimp only
  simp only [atJ]
  rw [ite_eq_left (show (s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
    (s (s i).link.toNat).market = (s i).market from ⟨small, other, live, market⟩)]
  have hj : j = (s i).link.toNat := rfl
  have self : i ≠ (s i).link.toNat := Ne.symm other
  have other' : (s i).link.toNat ≠ i := other
  rw [hj]
  split
  · next gone =>
    refine ⟨?_, fun _ => ⟨?_, ?_, ?_⟩⟩
    all_goals simp [Audit.set, other', gone]
  · next rest =>
    refine ⟨?_, fun gone => absurd gone rest⟩
    simp [Audit.set]

/-- A fill takes the same amount off the live linked order of the same market; a partner that is used up is
deactivated and both links are cleared. -/
theorem limitMatcher_oco_fill_decrement (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow)
    (_ : Answered d j before i a) :
    let k := (before i).link.toNat
    let q := ((view d.book.new.data).quote j).qty
    let next := filled d.c.slot before i q
    k < 8 → k ≠ i → (before k).active ≠ 0 → (before k).market = (before i).market →
      (next k).remaining = (before k).remaining - min q (before k).remaining ∧
      ((before k).remaining - min q (before k).remaining = 0 →
        (next k).active = 0 ∧ (next k).link = NONE ∧ (next i).link = NONE) :=
  fun inBook other live market => filled_partner d.c.slot before i _ inBook other live market

/-- A linked order that the fill covers (its size is at most the amount filled) is not live after the fill.

A LARGER partner stays live with what is left, without a link: the fill takes only the amount filled off it. -/
theorem oco_fill_covering_cancels_partner (d : Quoting) (j : Nat) (before : Orders) (i : Nat) (a : MatcherRow)
    (is : Answered d j before i a) :
    let k := (before i).link.toNat
    k < 8 → k ≠ i → (before k).active ≠ 0 → (before k).market = (before i).market →
      (before k).remaining ≤ ((view d.book.new.data).quote j).qty → ((view d.book.new.data).order k).active = 0 := by
  intro k inBook other live market covered
  obtain ⟨-, -, -, -, -, -, -, rest, after, run, orders⟩ := is
  have used : (before k).remaining - min ((view d.book.new.data).quote j).qty (before k).remaining = 0 := by
    have : min ((view d.book.new.data).quote j).qty (before k).remaining = (before k).remaining := by
      show (if _ ≤ _ then _ else _) = _
      split
      · next le => exact UInt64.le_antisymm le covered
      · rfl
    rw [this, UInt64.sub_self]
  have gone := ((filled_partner d.c.slot before i _ inBook other live market).2 used).1
  rw [orders _ inBook]
  exact answers_inactive d.c.slot _ _ _ _ _ run gone

end Percolator.Verify.PromiseLimitBook

-- `answered`: the lists and the orders it names are fixed by `Answers`, which the check cannot follow: it is a
-- recursion over the rows (lean-svm#223).
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLimitBook."
  (reviewed := [`Percolator.Verify.PromiseLimitBook.answered])
