import Percolator.Matchers.Audit.LimitBook

/-!
The protected Limit statements as they were before 48694c17, proved from the sentences `OnlyIf` and `Effects` of the
quote (Core's request v8), which replaced `FillOrders`: an "offer" is a row of the request, and `CanAnswer` replaces
`Eligible`. A memory read of the old statement is the same field of the attempt's data (by reading); `parseStrictN`
succeeding is "exactly N accounts, no two the same".

The rows of percolator-lean#420 proved here (old name: theorem):
- limitMatcher_place_requires_owner_signer: place_requires_owner_signer (the old sentence)
- limitMatcher_match_checks_lpPfl_and_caller: match_checks_lpPfl_and_caller (the old sentence over today's
  `FromPercolator`: the portfolio record is today's, and `CallerIs` asks 1 byte of instruction data where it asked 20)
- limitMatcher_trigger_price_sound: answered_row (`Price` of the answering order)
- limitMatcher_stop_trigger_direction: answered_row
- tryFillOrderSlot_untriggered_stop_requires_trigger: answered_row
- limitMatcher_crankTrailing_requires_active: crankTrailing_requires_active

Not carried: `paused = 0` (the field is gone); in the trigger price, the facts about the helper's stack and memory and
`bps = 0` leaving the state alone; "a dead slot's fill returns `false`" is "the order is unchanged and answers no
row"; calls with extra accounts are refused now. The deployed-code half of
`certified_limitMatcher_cancel_clears_slot` is about the artifact, not a consequence of these sentences.
-/
set_option autoImplicit false
namespace LimitProtected
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

variable (oi : OnlyIf) (ef : Effects)

/-- `limitMatcher_place_requires_owner_signer`. -/
theorem place_requires_owner_signer (oi : OnlyIf) (d : Place) (ok : d.ok) :
    ByOwner d.pid d.book d.owner ∧ (byteArrayRead d.ix 1).toUInt64 < 8 := by
  obtain ⟨_, _, _, by_, slot, _⟩ := oi.2.1 d ok
  refine ⟨by_, UInt64.lt_iff_toNat_lt.mpr ?_⟩
  rw [UInt8.toNat_toUInt64]
  exact slot

/-- `limitMatcher_match_checks_lpPfl_and_caller`: a book, and `FromPercolator`, both as the page has them. -/
theorem match_checks_lpPfl_and_caller (oi : OnlyIf) (d : Quoting) (ok : d.ok) :
    IsBook d.book.old d.pid ∧ d.FromPercolator := by
  obtain ⟨_, _, _, _, _, _, book, from_, _⟩ := oi.2.2.1 d ok
  exact ⟨book, from_⟩

/-- A fill of slot `i` leaves a dead order as it is: it cuts only `i` and a live partner. -/
theorem filled_dead (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) (k : Nat) (other : k ≠ i)
    (dead : (s k).active = 0) : Audit.filled now s i q k = s k := by
  have here : ∀ (t : Orders) (r : Order), Audit.set t i r k = t k := fun _ _ => ite_eq_right other
  have partner : ∀ (t : Orders) (j : Nat) (r : Order), t k = s k → (t j).active ≠ 0 →
      Audit.set t j r k = s k := by
    intro t j r same live
    have far : k ≠ j := fun is => live (is ▸ same ▸ dead)
    exact (ite_eq_right far).trans same
  have both : ∀ (c : Prop) [Decidable c] (t e : Orders), (c → t k = s k) → (¬c → e k = s k) →
      (if c then t else e) k = s k := by
    intro c _ t e yes no
    split
    · exact yes ‹_›
    · exact no ‹_›
  unfold Audit.filled
  dsimp only
  refine both _ _ _ (fun cut => both _ _ _ (fun _ => ?_) (fun _ => ?_)) (fun _ => here _ _)
  · exact (here _ _).trans (partner _ _ _ (here _ _) cut.2.2.1)
  · exact partner _ _ _ (here _ _) cut.2.2.1

/-- What each offer of a successful fill was answered by, out of `Effects` and the definition of `Answers`. -/
theorem answers_each (now : UInt64) (k : Nat) :
    ∀ (s s' : Orders) (os : List MatcherRow) (as : List Quote), Answers now s os as s' →
      (s k).active = 0 → s' k = s k ∧ ∀ o ∈ os, ∀ p, ¬ CanAnswer now (s k) o p := by
  intro s s' os as run dead
  refine ⟨?_, fun o _ p eligible => eligible.1 dead⟩
  induction os generalizing s as with
  | nil =>
    cases as with
    | nil => exact congrFun run k
    | cons => exact absurd run (by simp [Answers])
  | cons o os ih =>
    cases as with
    | nil => exact absurd run (by simp [Answers])
    | cons a as =>
      obtain ⟨mid, ⟨_, _, _, i, _, eligible, _, _, _, after⟩, rest⟩ := run
      have other : k ≠ i := fun same => eligible.1 (same ▸ dead)
      have still : mid k = s k := by
        rw [after]
        exact filled_dead now s i a.qty k other dead
      rw [ih mid as rest (still ▸ dead), still]

/-- MatcherRow `j` of a run was answered from the state that the offers before it left. -/
theorem answer_at (now : UInt64) :
    ∀ (os : List MatcherRow) (s s' : Orders) (as : List Quote), Answers now s os as s' → ∀ (j : Nat) (o : MatcherRow),
      os[j]? = some o → ∃ (a : Quote) (before after : Orders), as[j]? = some a ∧
        Answers now s (os.take j) (as.take j) before ∧ Answer now before o a after := by
  intro os
  induction os with
  | nil => exact fun _ _ _ _ j o h => by simp at h
  | cons x os ih =>
    intro s s' as run j o is
    cases as with
    | nil => exact absurd run (by simp [Answers])
    | cons a as =>
      obtain ⟨mid, one, rest⟩ := run
      cases j with
      | zero =>
        obtain rfl : x = o := by simpa using is
        exact ⟨a, s, mid, rfl, rfl, one⟩
      | succ j =>
        obtain ⟨b, before, after, at_, start, answer⟩ := ih mid s' as rest j o (by simpa using is)
        exact ⟨b, before, after, by simpa using at_, ⟨mid, one, start⟩, answer⟩

/-- `limitMatcher_trigger_price_sound`, the price. The other conjuncts spoke of the deleted helper's stack. -/
theorem trigger_price_sound (buy : Bool) (mark limit bps : UInt64) (maxDelta : Nat) :
    let slip := min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta
    let raw := if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    let expected :=
      if limit = 0 then raw
      else if buy then if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
      else if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
    Audit.marketPrice buy mark limit (min (Audit.bps mark bps) maxDelta) = expected := by
  intro slip raw expected
  have same : (if buy then mark.toNat + slip else if slip < mark.toNat then mark.toNat - slip else 1) = raw := by
    show _ = if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    cases buy
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    · rfl
  have slipIs : min (Audit.bps mark bps) maxDelta = slip := rfl
  rw [slipIs]
  unfold Audit.marketPrice
  dsimp only
  rw [same]
  simp only [UInt64.le_iff_toNat_le]
  rfl

/-- The old price formula, said of a fill: the price quoted to an offer that a STOP or TAKE order answered, with the
order's `param` as the slippage and the market's band as its bound. -/
theorem stop_take_price (now : UInt64) (r : Order) (o : MatcherRow) (p : Nat) (eligible : CanAnswer now r o p)
    (kind : r.kind = STOP ∨ r.kind = TAKE) :
    let slip := min (o.mark.toNat * r.param.toNat / BPS_DEN.toNat) (Audit.bps o.mark o.bandBps)
    let raw := if decide (r.buys ≠ 0) then o.mark.toNat + slip else max 1 (o.mark.toNat - slip)
    p = if r.limit = 0 then raw
      else if decide (r.buys ≠ 0) then
        if raw ≤ r.limit.toNat then raw else if o.mark.toNat ≤ r.limit.toNat then r.limit.toNat else 0
      else if r.limit.toNat ≤ raw then raw else if r.limit.toNat ≤ o.mark.toNat then r.limit.toNat else 0 := by
  have price : Price now r o.mark o.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  unfold Price at price
  dsimp only at price
  have notLimit : r.kind ≠ LIMIT := by rcases kind with k | k <;> rw [k] <;> decide
  rw [ite_eq_right notLimit, ite_eq_left kind] at price
  have formula := trigger_price_sound (decide (r.buys ≠ 0)) o.mark r.limit r.param (Audit.bps o.mark o.bandBps)
  have same : marketPrice (decide (r.buys ≠ 0)) o.mark r.limit (min (Audit.bps o.mark r.param)
      (Audit.bps o.mark o.bandBps)) = marketPrice (r.buys ≠ 0) o.mark r.limit
      (min (Audit.bps o.mark r.param) (Audit.bps o.mark o.bandBps)) := rfl
  exact price.2.trans (same.symm.trans formula)

/-- A trailing or TWAP order trades at the mark within its limit: no slippage. -/
theorem trailing_twap_price (now : UInt64) (r : Order) (o : MatcherRow) (p : Nat) (eligible : CanAnswer now r o p)
    (kind : r.kind = TRAILING ∨ r.kind = TWAP) :
    let raw := if decide (r.buys ≠ 0) then o.mark.toNat else max 1 o.mark.toNat
    p = if r.limit = 0 then raw
      else if decide (r.buys ≠ 0) then
        if raw ≤ r.limit.toNat then raw else if o.mark.toNat ≤ r.limit.toNat then r.limit.toNat else 0
      else if r.limit.toNat ≤ raw then raw else if r.limit.toNat ≤ o.mark.toNat then r.limit.toNat else 0 := by
  have price : Price now r o.mark o.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  unfold Price at price
  dsimp only at price
  have is : p = marketPrice (r.buys ≠ 0) o.mark r.limit 0 := by
    rcases kind with k | k
    · rw [ite_eq_right (show r.kind ≠ LIMIT by rw [k]; decide),
        ite_eq_right (show ¬ (r.kind = STOP ∨ r.kind = TAKE) by rw [k]; decide), ite_eq_left k] at price
      exact price.2.2.2
    · rw [ite_eq_right (show r.kind ≠ LIMIT by rw [k]; decide),
        ite_eq_right (show ¬ (r.kind = STOP ∨ r.kind = TAKE) by rw [k]; decide),
        ite_eq_right (show r.kind ≠ TRAILING by rw [k]; decide)] at price
      exact price.2.2.2
  have formula := trigger_price_sound (decide (r.buys ≠ 0)) o.mark r.limit 0 0
  simp only [Nat.min_zero, Nat.sub_zero, Nat.add_zero] at formula
  exact is.trans formula

/-- `limitMatcher_stop_trigger_direction`, `..._trailing_...` and
`tryFillOrderSlot_untriggered_stop_requires_trigger`, for any order that is eligible for an offer. With
`answered_each` this is every offer of a successful fill. -/
theorem untriggered_requires_trigger (now : UInt64) (r : Order) (o : MatcherRow) (p : Nat) (eligible : CanAnswer now r o p)
    (unfired : r.flags &&& FIRED = 0) :
    let buy := r.buys ≠ 0
    (r.kind = STOP → (buy → r.trigger ≤ o.mark) ∧ (¬ buy → o.mark ≤ r.trigger)) ∧
    (r.kind = TAKE → (buy → o.mark ≤ r.trigger) ∧ (¬ buy → r.trigger ≤ o.mark)) ∧
    (r.kind = TRAILING → ∃ delta : UInt64,
      delta.toNat = (r.trigger.toNat * r.param.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
      (buy → r.trigger + delta ≤ o.mark) ∧ (¬ buy → delta < r.trigger ∧ o.mark ≤ r.trigger - delta)) := by
  intro buy
  have price : Price now r o.mark o.bandBps p := eligible.2.2.2.2.2.2.2.2.1
  unfold Price at price
  dsimp only at price
  have triggered : Triggered r o.mark →
      if r.kind = STOP then (if r.buys ≠ 0 then r.trigger ≤ o.mark else o.mark ≤ r.trigger)
      else if r.kind = TAKE then (if r.buys ≠ 0 then o.mark ≤ r.trigger else r.trigger ≤ o.mark)
      else
        if r.buys ≠ 0 then r.trigger.toNat + (r.trigger.toNat * r.param.toNat + 9999) / 10000 ≤ o.mark.toNat
        else (r.trigger.toNat * r.param.toNat + 9999) / 10000 < r.trigger.toNat ∧
          o.mark.toNat ≤ r.trigger.toNat - (r.trigger.toNat * r.param.toNat + 9999) / 10000 := by
    intro t
    exact t.resolve_left (fun h => h unfired)
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [k] at price
    simp only [show (STOP = LIMIT) = False from by decide, ↓reduceIte, true_or] at price
    have t := triggered price.1
    rw [ite_eq_left k] at t
    exact ⟨fun b => by rwa [ite_eq_left (show r.buys ≠ 0 from b)] at t,
      fun b => by rwa [ite_eq_right (show ¬ r.buys ≠ 0 from b)] at t⟩
  · rw [k] at price
    simp only [show (TAKE = LIMIT) = False from by decide, ↓reduceIte, or_true] at price
    have t := triggered price.1
    rw [ite_eq_right (show ¬ r.kind = STOP by rw [k]; decide), ite_eq_left k] at t
    exact ⟨fun b => by rwa [ite_eq_left (show r.buys ≠ 0 from b)] at t,
      fun b => by rwa [ite_eq_right (show ¬ r.buys ≠ 0 from b)] at t⟩
  · rw [k] at price
    simp only [show (TRAILING = LIMIT) = False from by decide,
      show (TRAILING = STOP ∨ TRAILING = TAKE) = False from by decide, ↓reduceIte] at price
    have t := triggered price.2.2.1
    rw [ite_eq_right (show ¬ r.kind = STOP by rw [k]; decide),
      ite_eq_right (show ¬ r.kind = TAKE by rw [k]; decide)] at t
    have step : (r.trigger.toNat * r.param.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat =
        (r.trigger.toNat * r.param.toNat + 9999) / 10000 := by
      show (r.trigger.toNat * r.param.toNat + 10000 - 1) / 10000 = _
      rfl
    rw [step]
    generalize (r.trigger.toNat * r.param.toNat + 9999) / 10000 = d at t ⊢
    have m := o.mark.toNat_lt
    have g := r.trigger.toNat_lt
    have small : d < 2 ^ 64 := by
      split at t <;> omega
    have back : (UInt64.ofNat d).toNat = d := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    refine ⟨UInt64.ofNat d, back, fun b => ?_, fun b => ?_⟩
    · rw [ite_eq_left (show r.buys ≠ 0 from b)] at t
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, back, Nat.mod_eq_of_lt (by omega)]
      exact t
    · rw [ite_eq_right (show ¬ r.buys ≠ 0 from b)] at t
      refine ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [back]; exact t.1), UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [back]; omega)), back]
      exact t.2

/-- `limitMatcher_trigger_price_sound`, `limitMatcher_stop_trigger_direction` and
`tryFillOrderSlot_untriggered_stop_requires_trigger`, for a successful quote: row `j` was answered, from the orders as
they stood after the earlier rows, by an order whose `Price` this is, and which, if not yet triggered, had reached its
trigger. -/
theorem answered_row (ef : Effects) (d : Quoting) (ok : d.ok) (j : Nat) (a : MatcherRow) (row : d.rows[j]? = some a) :
    ∃ before quotes quote i, Answers d.c.slot (view d.book.old.data).order (d.rows.take j) quotes before ∧
      (view d.book.new.data).quote j = quote ∧ i < 8 ∧ CanAnswer d.c.slot (before i) a quote.price.toNat ∧
      quote.qty ≠ 0 ∧ Price d.c.slot (before i) a.mark a.bandBps quote.price.toNat ∧
      ((before i).flags &&& FIRED = 0 →
        let r := before i
        let buy := r.buys ≠ 0
        (r.kind = STOP → (buy → r.trigger ≤ a.mark) ∧ (¬ buy → a.mark ≤ r.trigger)) ∧
        (r.kind = TAKE → (buy → a.mark ≤ r.trigger) ∧ (¬ buy → r.trigger ≤ a.mark)) ∧
        (r.kind = TRAILING → ∃ delta : UInt64,
          delta.toNat = (r.trigger.toNat * r.param.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
          (buy → r.trigger + delta ≤ a.mark) ∧ (¬ buy → delta < r.trigger ∧ a.mark ≤ r.trigger - delta))) := by
  obtain ⟨⟨quotes, s', run, -, -, -, recorded, -⟩, -, -⟩ := ef.2.2.1 d ok
  obtain ⟨q, before, after, at_, earlier, answered⟩ := answer_at _ _ _ _ _ run j a row
  have inside : j < d.count := by
    have := (List.getElem?_eq_some_iff.mp row).1
    simpa [Quoting.rows] using this
  have same : (view d.book.new.data).quote j = q :=
    Option.some.inj ((recorded j inside).symm.trans at_)
  obtain ⟨-, -, -, i, small, can, -, -, some_, -⟩ := answered
  exact ⟨before, _, q, i, earlier, same, small, can, some_, can.2.2.2.2.2.2.2.2.1,
    fun unfired => untriggered_requires_trigger _ _ _ _ can unfired⟩

/-- `limitMatcher_cancelAll_requires_owner_signer`. -/
theorem cancelAll_requires_owner_signer (oi : OnlyIf) (d : CancelAll) (ok : d.ok) :
    d.metas.length = 2 ∧ d.Distinct ∧ d.owner.signed ∧ d.book.old.owner = d.pid ∧
    byteArrayReadU32 d.book.old.data 0 = Head.marker ∧ d.owner.key = (view d.book.old.data).head.owner := by
  obtain ⟨len, dist, sg, _, ⟨_, own, _, m⟩, key⟩ := oi.2.2.2.2.1 d ok
  exact ⟨len, dist, sg, own, m, key.symm⟩

/-- `limitMatcher_crankTrailing_requires_active`. -/
theorem crankTrailing_requires_active (oi : OnlyIf) (d : Crank) (ok : d.ok) :
    d.metas.length = 2 ∧ d.Distinct ∧ d.mkt.status = STATUS_ACTIVE := by
  have al := oi.2.2.2.2.2 d ok
  exact ⟨al.1, al.2.1, al.2.2.2.2.2.2.2.1⟩

/-- Eight zero bytes make a zero word, and only they do. -/
theorem bytes_of_word (data : ByteArray) (off : Nat) (zero : byteArrayReadU64 data off = 0) :
    ∀ k < 8, byteArrayRead data (off + k) = 0 := by
  have low : byteArrayReadU32 data off = 0 := by
    rw [byteArrayReadU32_eq_u64_toUInt32, zero]; rfl
  have high : byteArrayReadU32 data (off + 4) = 0 := by
    have h : byteArrayReadU64 data off >>> 32 = (byteArrayReadU32 data (off + 4)).toUInt64 := by
      unfold byteArrayReadU64
      apply UInt64.toBitVec_inj.mp
      ext i hi
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getElem_setWidth]
      by_cases low32 : i < 32
      · simp [show 32 + i < 64 by omega, show i < 64 by omega, show ¬ 32 + i < 32 by omega]
      · simp [BitVec.getLsbD_of_ge _ i (show 32 ≤ i by omega)]
    rw [zero] at h
    apply UInt32.toNat_inj.mp
    have := congrArg UInt64.toNat h
    simpa using this.symm
  have four : ∀ at_, byteArrayReadU32 data at_ = 0 → ∀ k < 4, byteArrayRead data (at_ + k) = 0 := by
    intro at_ z k small
    unfold byteArrayReadU32 at z
    have each : ∀ b0 b1 b2 b3 : UInt8,
        b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24) = 0 →
        b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
      intro b0 b1 b2 b3 h
      have bit := fun i => congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals apply UInt8.toBitVec_inj.mp
      all_goals ext i hi
      · have := bit i
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at this ⊢
        rcases i with _|_|_|_|_|_|_|_|i <;> simp at this ⊢ <;> first | exact this | omega
      · have := bit (i + 8)
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at this ⊢
        rcases i with _|_|_|_|_|_|_|_|i <;> simp at this ⊢ <;> first | exact this.1 | exact this | omega
      · have := bit (i + 16)
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at this ⊢
        rcases i with _|_|_|_|_|_|_|_|i <;> simp at this ⊢ <;> first | exact this.1 | exact this | omega
      · have := bit (i + 24)
        simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth] at this ⊢
        rcases i with _|_|_|_|_|_|_|_|i <;> simp at this ⊢ <;> first | exact this | omega
    obtain ⟨a, b, c, e⟩ := each _ _ _ _ z
    rcases k with _|_|_|_|k
    · exact a
    · exact b
    · exact c
    · exact e
    · omega
  intro k small
  by_cases first : k < 4
  · exact four off low k first
  · have := four (off + 4) high (k - 4) (by omega)
    rwa [show off + 4 + (k - 4) = off + k by omega] at this

/-- `limitMatcher_oco_cancel_clears_slot`, and with it the conclusion of `certified_limitMatcher_cancel_clears_slot`
for a successful cancel call: every byte of the slot is zero. -/
theorem cancel_clears_slot (oi : OnlyIf) (ef : Effects) (d : Cancel) (ok : d.ok) :
    d.metas.length = 2 ∧ d.Distinct ∧ d.owner.signed ∧ d.owner.key = (view d.book.old.data).head.owner ∧
    d.slot = (byteArrayRead d.ix 1).toNat ∧ d.slot < 8 ∧
    (∀ x < 80, byteArrayRead d.book.new.data (256 + 80 * d.slot + x) = 0) ∧
    ((view d.book.new.data).order d.slot).active = 0 ∧ ((view d.book.new.data).order d.slot).remaining = 0 := by
  obtain ⟨len, dist, _, ⟨sg, _, _, key⟩, small⟩ := oi.2.2.2.1 d ok
  have effect : d.Effect := (ef.2.2.2.1 d ok).1
  have gone : (view d.book.new.data).order d.slot = empty := by
    rw [effect.2.2.2 _ small]
    unfold removed Audit.set
    exact ite_eq_left rfl
  have base : ((256 : UInt64) + 80 * UInt64.ofNat d.slot).toNat = 256 + 80 * d.slot := by
    have : (UInt64.ofNat d.slot).toNat = d.slot := by rw [UInt64.toNat_ofNat']; omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, this]
    simp only [UInt64.reduceToNat]
    omega
  refine ⟨len, dist, sg, key.symm, rfl, small, fun x inside => ?_, by rw [gone]; rfl, by rw [gone]; rfl⟩
  change Order.readBytesAt d.book.new.data (256 + 80 * UInt64.ofNat d.slot) = empty at gone
  have b0 := congrArg Order.active gone
  have b1 := congrArg Order.kind gone
  have b2 := congrArg Order.buys gone
  have b3 := congrArg Order.flags gone
  have b4 := congrArg Order.link gone
  have b5 := congrArg Order.reserved1 gone
  have b6 := congrArg Order.reserved2 gone
  have b7 := congrArg Order.reserved3 gone
  have w1 := congrArg Order.market gone
  have w2 := congrArg Order.limit gone
  have w3 := congrArg Order.trigger gone
  have w4 := congrArg Order.remaining gone
  have w5 := congrArg Order.expiry gone
  have w6 := congrArg Order.param gone
  have w7 := congrArg Order.lastFill gone
  have w8 := congrArg Order.unused1 gone
  have w9 := congrArg Order.unused2 gone
  have addr : ∀ k : UInt64, k.toNat < 80 →
      (256 + 80 * UInt64.ofNat d.slot + k).toNat = 256 + 80 * d.slot + k.toNat := by
    intro k low
    rw [UInt64.toNat_add, base]
    omega
  simp (disch := decide) only [Order.readBytesAt, addr, base, UInt64.reduceToNat] at b0 b1 b2 b3 b4 b5 b6 b7 w1 w2 w3 w4 w5 w6 w7 w8 w9
  have word : ∀ w, 8 ≤ w → w + 8 ≤ 80 → byteArrayReadU64 d.book.new.data (256 + 80 * d.slot + w) = 0 → w ≤ x →
      x < w + 8 → byteArrayRead d.book.new.data (256 + 80 * d.slot + x) = 0 := by
    intro w _ _ z lo hi
    have := bytes_of_word _ _ z (x - w) (by omega)
    rwa [show 256 + 80 * d.slot + w + (x - w) = 256 + 80 * d.slot + x by omega] at this
  by_cases head : x < 8
  · rcases x with _|_|_|_|_|_|_|_|x
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
    · exact b7
    · omega
  by_cases c1 : x < 16
  · exact word 8 (by omega) (by omega) w1 (by omega) c1
  by_cases c2 : x < 24
  · exact word 16 (by omega) (by omega) w2 (by omega) c2
  by_cases c3 : x < 32
  · exact word 24 (by omega) (by omega) w3 (by omega) c3
  by_cases c4 : x < 40
  · exact word 32 (by omega) (by omega) w4 (by omega) c4
  by_cases c5 : x < 48
  · exact word 40 (by omega) (by omega) w5 (by omega) c5
  by_cases c6 : x < 56
  · exact word 48 (by omega) (by omega) w6 (by omega) c6
  by_cases c7 : x < 64
  · exact word 56 (by omega) (by omega) w7 (by omega) c7
  by_cases c8 : x < 72
  · exact word 64 (by omega) (by omega) w8 (by omega) c8
  exact word 72 (by omega) (by omega) w9 (by omega) (by omega)

/-- MatcherRow `j` of a successful fill: the orders before and after it, and the order that answered it. -/
theorem answer_of (ef : Effects) (d : Quoting) (ok : d.ok) (j : Nat) (inCount : j < d.count) (o : MatcherRow)
    (offer : d.rows[j]? = some o) :
    ∃ (before after : Orders) (i : Nat), i < 8 ∧
      Answers d.c.slot (view d.book.old.data).order (d.rows.take j)
        (((List.range j).map fun k => (view d.book.new.data).quote k)) before ∧
      Answer d.c.slot before o ((view d.book.new.data).quote j) after ∧
      CanAnswer d.c.slot (before i) o ((view d.book.new.data).quote j).price.toNat ∧
      after = Audit.filled d.c.slot before i ((view d.book.new.data).quote j).qty := by
  obtain ⟨answers, s', run, _, _, _, quotes, _⟩ := (ef.2.2.1 d ok).1
  obtain ⟨a, before, after, at_, start, answer⟩ := answer_at d.c.slot _ _ _ _ run j o offer
  have is : a = (view d.book.new.data).quote j := by
    rw [quotes j inCount] at at_
    exact (Option.some.inj at_).symm
  have earlier : answers.take j = (List.range j).map fun k => (view d.book.new.data).quote k := by
    apply List.ext_getElem?
    intro k
    by_cases small : k < j
    · rw [List.getElem?_take_of_lt small, quotes k (by omega)]
      simp [small]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [earlier] at start
  rw [is] at answer
  have whole := answer
  obtain ⟨_, _, _, i, small, eligible, _, _, _, is'⟩ := answer
  exact ⟨before, after, i, small, start, whole, eligible, is'⟩

/-- `limitMatcher_oco_fill_cancels_sibling`: a slot that is dead when an offer comes (from the start, or killed by an
earlier offer of the same call, as the other half of a linked pair is) does not answer it and is left as it is. -/
theorem dead_order_untouched (ef : Effects) (d : Quoting) (ok : d.ok) (j : Nat) (inCount : j < d.count) (o : MatcherRow)
    (offer : d.rows[j]? = some o) :
    ∃ (before after : Orders) (i : Nat), i < 8 ∧
      Answers d.c.slot (view d.book.old.data).order (d.rows.take j)
        (((List.range j).map fun k => (view d.book.new.data).quote k)) before ∧
      CanAnswer d.c.slot (before i) o ((view d.book.new.data).quote j).price.toNat ∧
      after = Audit.filled d.c.slot before i ((view d.book.new.data).quote j).qty ∧
      ∀ k, (before k).active = 0 → i ≠ k ∧ after k = before k := by
  obtain ⟨before, after, i, small, start, _, eligible, is⟩ := answer_of ef d ok j inCount o offer
  refine ⟨before, after, i, small, start, eligible, is, fun k dead => ?_⟩
  have other : i ≠ k := fun same => eligible.1 (same ▸ dead)
  exact ⟨other, by rw [is]; exact filled_dead d.c.slot before i _ k other.symm dead⟩

/-- A slot that is dead when the call starts is the same after it. -/
theorem dead_from_start (ef : Effects) (d : Quoting) (ok : d.ok) (k : Nat) (inBook : k < 8)
    (dead : ((view d.book.old.data).order k).active = 0) :
    (view d.book.new.data).order k = (view d.book.old.data).order k := by
  obtain ⟨_, s', run, _, _, orders, _⟩ := (ef.2.2.1 d ok).1
  exact (orders k inBook).trans (answers_each d.c.slot k _ _ _ _ run dead).1

/-- `limitMatcher_stop_trigger_direction`, `..._trailing_...` and
`tryFillOrderSlot_untriggered_stop_requires_trigger`, said of a fill: whatever answered offer `j` without having been
triggered before met its trigger at that offer's mark. -/
theorem fill_untriggered_requires_trigger (ef : Effects) (d : Quoting) (ok : d.ok) (j : Nat) (inCount : j < d.count)
    (o : MatcherRow) (offer : d.rows[j]? = some o) :
    ∃ (before : Orders) (i : Nat), i < 8 ∧
      Answers d.c.slot (view d.book.old.data).order (d.rows.take j)
        (((List.range j).map fun k => (view d.book.new.data).quote k)) before ∧
      CanAnswer d.c.slot (before i) o ((view d.book.new.data).quote j).price.toNat ∧
      ((before i).flags &&& FIRED = 0 →
        let r := before i
        let buy := r.buys ≠ 0
        (r.kind = STOP → (buy → r.trigger ≤ o.mark) ∧ (¬ buy → o.mark ≤ r.trigger)) ∧
        (r.kind = TAKE → (buy → o.mark ≤ r.trigger) ∧ (¬ buy → r.trigger ≤ o.mark)) ∧
        (r.kind = TRAILING → ∃ delta : UInt64,
          delta.toNat = (r.trigger.toNat * r.param.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
          (buy → r.trigger + delta ≤ o.mark) ∧ (¬ buy → delta < r.trigger ∧ o.mark ≤ r.trigger - delta))) := by
  obtain ⟨before, after, i, small, start, _, eligible, _⟩ := answer_of ef d ok j inCount o offer
  exact ⟨before, i, small, start, eligible,
    fun unfired => untriggered_requires_trigger d.c.slot (before i) o _ eligible unfired⟩

/-- `limitMatcher_trigger_price_sound`, said of a fill: the price quoted to offer `j` by a STOP or TAKE order is the old
formula with the order's `param` as slippage and the market's band as its bound; by a TRAILING or TWAP order, the
formula without slippage. -/
theorem fill_price (ef : Effects) (d : Quoting) (ok : d.ok) (j : Nat) (inCount : j < d.count) (o : MatcherRow)
    (offer : d.rows[j]? = some o) :
    ∃ (before : Orders) (i : Nat), i < 8 ∧
      Answers d.c.slot (view d.book.old.data).order (d.rows.take j)
        (((List.range j).map fun k => (view d.book.new.data).quote k)) before ∧
      let r := before i
      let p := ((view d.book.new.data).quote j).price.toNat
      let formula := fun (raw : Nat) =>
        if r.limit = 0 then raw
        else if decide (r.buys ≠ 0) then
          if raw ≤ r.limit.toNat then raw else if o.mark.toNat ≤ r.limit.toNat then r.limit.toNat else 0
        else if r.limit.toNat ≤ raw then raw else if r.limit.toNat ≤ o.mark.toNat then r.limit.toNat else 0
      ((r.kind = STOP ∨ r.kind = TAKE) →
        let slip := min (o.mark.toNat * r.param.toNat / BPS_DEN.toNat) (Audit.bps o.mark o.bandBps)
        p = formula (if decide (r.buys ≠ 0) then o.mark.toNat + slip else max 1 (o.mark.toNat - slip))) ∧
      ((r.kind = TRAILING ∨ r.kind = TWAP) →
        p = formula (if decide (r.buys ≠ 0) then o.mark.toNat else max 1 o.mark.toNat)) := by
  obtain ⟨before, after, i, small, start, _, eligible, _⟩ := answer_of ef d ok j inCount o offer
  exact ⟨before, i, small, start, fun k => stop_take_price d.c.slot (before i) o _ eligible k,
    fun k => trailing_twap_price d.c.slot (before i) o _ eligible k⟩

#print axioms place_requires_owner_signer
#print axioms match_checks_lpPfl_and_caller
#print axioms answered_row
#print axioms answer_of
#print axioms dead_from_start
#print axioms fill_untriggered_requires_trigger
#print axioms fill_price
#print axioms trigger_price_sound
#print axioms stop_take_price
#print axioms trailing_twap_price
#print axioms untriggered_requires_trigger
#print axioms cancelAll_requires_owner_signer
#print axioms crankTrailing_requires_active
#print axioms cancel_clears_slot
#print axioms dead_order_untouched

end LimitProtected
