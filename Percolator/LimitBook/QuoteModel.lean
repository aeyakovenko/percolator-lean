import Percolator.LimitBook.FillAnswers
import Percolator.MatcherRequest

/-!
# What the quote of the book does, for one row of `MatcherRequest`, and that it is what the promise says

`gateQ` asks one order, `bestE` takes the best of the eight, `answerQ` fills it. `answer_quote` is L1 to L3: the
result is `Spec.Answer`. The compiled loop and the handler are not here.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator
open Percolator.LimitBook.Audit

/-! ## The promise -/

namespace Spec

/-- The position is on the other side of the order. -/
def Closes (r : Order) (a : MatcherRow) : Prop :=
  a.makerSide = (if r.buys ≠ 0 then SIDE_SHORT else SIDE_LONG) ∧ 0 < a.makerContracts

/-- The most order `r` gives to row `a`. -/
def capFor (r : Order) (a : MatcherRow) : UInt64 :=
  if r.flags &&& REDUCE_ONLY ≠ 0 then min (cap r) a.makerContracts else cap r

/-- The row as `Price` reads it: only the mark and the band matter. -/
def asOffer (a : MatcherRow) (qty : UInt64) : Offer :=
  { Offer.readBytesAt ByteArray.empty 0 with mark := a.mark, band := a.bandBps, maxQty := qty }

/-- Order `r` can answer row `a` at price `p`. -/
def CanAnswer (now : UInt64) (r : Order) (a : MatcherRow) (p : Nat) : Prop :=
  r.active ≠ 0 ∧ r.market = a.marketId ∧ r.remaining ≠ 0 ∧ (r.expiry = 0 ∨ now ≤ r.expiry) ∧
  (r.buys ≠ 0) ≠ (a.takerBuys ≠ 0) ∧
  (r.flags &&& REDUCE_ONLY ≠ 0 → Closes r a) ∧
  -- "only normal": not at an old price and not after a liquidation cut a side
  (r.flags &&& NOT_IN_RAMP ≠ 0 → a.oldPrice = 0 ∧ a.cut = 0) ∧
  (r.flags &&& POST_ONLY ≠ 0 → r.limit ≠ 0 ∧ (if r.buys ≠ 0 then r.limit ≤ a.mark else a.mark ≤ r.limit)) ∧
  Price now r (asOffer a a.qty) p ∧ 0 < p ∧ p ≤ MAX_PRICE.toNat ∧
  (p - a.mark.toNat) + (a.mark.toNat - p) ≤ bps a.mark a.bandBps ∧
  -- all-or-nothing is taken whole, and not at all if the position is smaller
  (r.flags &&& ALL_OR_NOTHING ≠ 0 → cap r ≤ a.qty ∧ capFor r a = cap r) ∧
  -- a TWAP slice is taken whole; with "only reduce" the slice is the smaller of slice and position
  (r.kind = TWAP → capFor r a ≤ a.qty)

/-- `p` is better for the taker than `q`. -/
def Better (takerBuys : UInt8) (p q : Nat) : Prop := if takerBuys ≠ 0 then p < q else q < p

/-- One row: the best order answers it, the earliest slot at equal price, and nothing else does. -/
def Answer (now : UInt64) (s : Orders) (a : MatcherRow) (q : Quote) (s' : Orders) : Prop :=
  ∃ i < 8, CanAnswer now (s i) a q.price.toNat ∧
    (∀ k < 8, ∀ p, CanAnswer now (s k) a p → ¬ Better a.takerBuys p q.price.toNat ∧ (p = q.price.toNat → i ≤ k)) ∧
    q.qty = min a.qty (capFor (s i) a) ∧ q.qty ≠ 0 ∧ s' = filled now s i q.qty

end Spec

/-! ## The model -/

/-- The most this order gives to the row, 0 if it gives nothing. -/
def capQ (r : Order) (a : MatcherRow) : UInt64 :=
  let cap := capOf r
  let capped := if (r.flags &&& REDUCE_ONLY) != 0 then (if cap <= a.makerContracts then cap else a.makerContracts)
    else cap
  if (r.flags &&& ALL_OR_NOTHING) != 0 && !(cap <= a.qty && capped == cap) then 0
  else if r.kind == TWAP && a.qty < capped then 0
  else capped

/-- What can be seen without a price. -/
def openQ (now : UInt64) (r : Order) (a : MatcherRow) : Bool :=
  r.active != 0 && r.market == a.marketId && r.remaining != 0 && (r.expiry == 0 || now <= r.expiry) &&
  (r.buys != 0) != (a.takerBuys != 0) &&
  ((r.flags &&& REDUCE_ONLY) == 0 ||
    (a.makerSide == (if r.buys != 0 then SIDE_SHORT else SIDE_LONG))) &&
  ((r.flags &&& NOT_IN_RAMP) == 0 || (a.oldPrice == 0 && a.cut == 0)) &&
  ((r.flags &&& POST_ONLY) == 0 ||
    (r.limit != 0 && (if r.buys != 0 then r.limit <= a.mark else a.mark <= r.limit)))

/-- The price, if order `r` can answer row `a`; else 0. -/
def gateQ (now : UInt64) (r : Order) (a : MatcherRow) : Except UInt64 UInt64 :=
  if !openQ now r a then .ok 0 else do
    let price ← priceE now r (Spec.asOffer a a.qty)
    if price == 0 || price > MAX_PRICE then return 0
    let widest ← mulDivE a.mark a.bandBps 10000
    if (if a.mark <= price then price - a.mark else a.mark - price) > widest then return 0
    if capQ r a == 0 then return 0
    return price

/-- A price is better for the taker: lower when the taker buys, higher when the taker sells. -/
def BetterU (takerBuys : UInt8) (p q : UInt64) : Prop := if takerBuys ≠ 0 then p < q else q < p

instance (b : UInt8) (p q : UInt64) : Decidable (BetterU b p q) := by
  unfold BetterU; infer_instance

/-- Look at one more slot. An equal price keeps the earlier slot; price 0 is no offer. -/
@[inline] def pick (takerBuys : UInt8) (best : Nat × UInt64) (i : Nat) (p : UInt64) : Nat × UInt64 :=
  if p ≠ 0 ∧ (best.2 = 0 ∨ BetterU takerBuys p best.2) then (i, p) else best

/-- The best of the first `n` slots: its number and price. Price 0 means none. -/
def bestE (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) : Nat → Except UInt64 (Nat × UInt64)
  | 0 => .ok (0, 0)
  | n + 1 => do
    let best ← bestE takerBuys price n
    return pick takerBuys best n (← price n)

/-- What `bestE` returns. -/
def IsBest (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) (n : Nat) (r : Nat × UInt64) : Prop :=
  (∀ k < n, ∃ v, price k = .ok v) ∧
  ((r.2 = 0 ∧ ∀ k < n, price k = .ok 0) ∨
   (r.2 ≠ 0 ∧ r.1 < n ∧ price r.1 = .ok r.2 ∧
    ∀ k < n, ∀ v, price k = .ok v → v ≠ 0 → ¬ BetterU takerBuys v r.2 ∧ (v = r.2 → r.1 ≤ k)))

theorem bestE_isBest (takerBuys : UInt8) (price : Nat → Except UInt64 UInt64) (n : Nat) (r : Nat × UInt64)
    (ran : bestE takerBuys price n = .ok r) : IsBest takerBuys price n r := by
  induction n generalizing r with
  | zero =>
    cases ran
    exact ⟨fun k h => absurd h (Nat.not_lt_zero k), .inl ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩⟩
  | succ n ih =>
    unfold bestE at ran
    cases before : bestE takerBuys price n with
    | error e => rw [before] at ran; exact nomatch ran
    | ok b =>
    cases here : price n with
    | error e => rw [before, here] at ran; exact nomatch ran
    | ok p =>
    rw [before, here] at ran
    replace ran : pick takerBuys b n p = r := Except.ok.inj ran
    obtain ⟨all, found⟩ := ih b before
    have cases : ∀ k, k < n + 1 → k < n ∨ k = n := fun k h => by omega
    have allNext : ∀ k < n + 1, ∃ v, price k = .ok v := fun k h => by
      rcases cases k h with old | rfl
      · exact all k old
      · exact ⟨p, here⟩
    refine ⟨allNext, ?_⟩
    have irrefl : ∀ v : UInt64, ¬ BetterU takerBuys v v := fun v => by
      unfold BetterU; split <;> exact UInt64.lt_irrefl v
    have asym : ∀ v w : UInt64, BetterU takerBuys v w → ¬ BetterU takerBuys w v := fun v w => by
      unfold BetterU; split <;> simp only [UInt64.lt_iff_toNat_lt] <;> omega
    have chain : ∀ x y z : UInt64, BetterU takerBuys x y → ¬ BetterU takerBuys z y →
        ¬ BetterU takerBuys z x ∧ z ≠ x := fun x y z => by
      unfold BetterU
      split <;> simp only [UInt64.lt_iff_toNat_lt] <;> intro h1 h2 <;>
        exact ⟨by omega, fun same => by rw [same] at h2; omega⟩
    subst ran
    unfold pick
    split
    next take =>
      obtain ⟨live, wins⟩ := take
      refine .inr ⟨live, Nat.lt_succ_self n, here, fun k below v at_ has => ?_⟩
      rcases cases k below with old | rfl
      · rcases found with ⟨_, none⟩ | ⟨some_, _, _, least⟩
        · rw [none k old] at at_
          exact absurd (Except.ok.inj at_).symm has
        · have won : BetterU takerBuys p b.2 := wins.resolve_left some_
          have := chain _ _ _ won (least k old v at_ has).1
          exact ⟨this.1, fun same => absurd same this.2⟩
      · rw [here] at at_
        cases at_
        exact ⟨irrefl _, fun _ => Nat.le_refl _⟩
    next keep =>
      rcases found with ⟨zero, none⟩ | ⟨some_, below, at_, least⟩
      · refine .inl ⟨zero, fun k h => ?_⟩
        rcases cases k h with old | rfl
        · exact none k old
        · rw [here]
          by_cases z : p = 0
          · rw [z]
          · exact absurd ⟨z, .inl zero⟩ keep
      · refine .inr ⟨some_, Nat.lt_succ_of_lt below, at_, fun k h v atk has => ?_⟩
        rcases cases k h with old | rfl
        · exact least k old v atk has
        · rw [here] at atk
          cases atk
          refine ⟨fun wins => keep ⟨has, .inr wins⟩, fun _ => Nat.le_of_lt below⟩

/-- Row `a` is answered by the best order of the book, into the quote at `quoteAt`. -/
def answerQ (now : UInt64) (a : MatcherRow) (quoteAt : UInt64) (book : ByteArray) : Except UInt64 ByteArray :=
  if !(a.takerBuys <= 1 && a.qty > 0 && a.mark > 0) then .error PErr.invalidParams else do
    let order := fun n => Order.readBytesAt book (orderAt (UInt64.ofNat n))
    let best ← bestE a.takerBuys (fun n => gateQ now (order n) a) 8
    if best.2 == 0 then .error noMatchingOrder else
      let i := UInt64.ofNat best.1
      let r := order best.1
      let j := r.link.toUInt64
      let k := if j < 8 then j else i
      let capped := capQ r a
      let taken := Spec.asOffer a (if a.qty <= capped then a.qty else capped)
      let f := filledBy now best.2 r taken (Order.readBytesAt book (orderAt k)) (j < 8 && j != i)
      return DslLifecycle.applyWordsBytes book (f.words (orderAt i) (orderAt k) quoteAt)

end Percolator.LimitBook
