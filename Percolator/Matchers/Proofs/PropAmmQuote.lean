import Percolator.Matchers.Proofs.PropAmmQuoteLoop

/-! # Proofs of the PropAMM's promises: the quote -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch LeanSVM.Verify.StepHandler Percolator Percolator.PropAmm
  Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss)
open Percolator.Declared
open LeanSVM.Verify.Handler (ClockNow getClockNow)
open Percolator.Oracle (Now freshAt)
open Percolator.Oracles.Audit.AdapterRead (Young)

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem quoteEntry_eq : quoteEntry =
    Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_row : ((2 : UInt8), CheckedDispatch.exactly 3
    (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts)) ∈ rows := by
  rw [← quoteEntry_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem quote_exactly : Audit.Quote.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table quote_row h unique)

/-! ### `quoteE` says what the promise says -/

def countOf (d : Audit.Quote) : UInt64 := (byteArrayRead d.ix 1).toUInt64

theorem countOf_toNat (d : Audit.Quote) : (countOf d).toNat = d.count := UInt8.toNat_toUInt64 _

theorem value_eq (d : Audit.Quote) (pick : UInt8 → Bool) :
    PropAmm.value d.ix d.settings.maxFillQty pick d.count = d.value pick := by
  unfold Audit.Quote.value
  generalize d.count = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PropAmm.value, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

/-- Price and quantity of an accepted ask, in the words of the promise. -/
theorem answerE_ok (takerBuys : UInt8) (mark band qty impact : UInt64) (half : Nat) (real : UInt64) (age rate : Nat)
    (r : UInt64 × UInt64) :
    let delta := mark.toNat * (100 * (half + qty.toNat * impact.toNat / POS_SCALE.toNat) + rate * age) / 1000000
    let price := if takerBuys ≠ 0 then max mark.toNat real.toNat + delta else min mark.toNat real.toNat - delta
    answerE takerBuys mark band qty impact half real age rate = .ok r ↔
      (0 < price ∧ price ≤ MAX_PRICE.toNat ∧
          (price - mark.toNat) + (mark.toNat - price) ≤ mark.toNat * band.toNat / BPS_DEN.toNat) ∧
        r = (UInt64.ofNat price, qty) := by
  intro delta price
  have most : MAX_PRICE.toNat = 1000000000000 := rfl
  have priceIs : price = if takerBuys ≠ 0 then max mark.toNat real.toNat + delta
      else min mark.toNat real.toNat - delta := rfl
  unfold answerE
  dsimp only
  change (if ¬ delta < 2 ^ 64 then _ else _) = _ ↔ _
  by_cases fits : delta < 2 ^ 64
  case neg =>
    rw [ite_eq_left fits]
    refine ⟨(fun h => nomatch h), fun ⟨⟨positive, within, _⟩, _⟩ => ?_⟩
    have := mark.toNat_lt
    rw [priceIs] at positive within
    split at positive <;> split at within <;> first | omega | contradiction
  rw [ite_eq_right (not_not_intro fits)]
  by_cases room : takerBuys ≠ 0 ∧ ¬ max mark.toNat real.toNat + delta < 2 ^ 64
  · rw [ite_eq_left room]
    refine ⟨(fun h => nomatch h), fun ⟨⟨_, within, _⟩, _⟩ => ?_⟩
    rw [priceIs, ite_eq_left room.1] at within
    have := room.2
    omega
  rw [ite_eq_right room]
  change (if ¬ (0 < price ∧ price ≤ MAX_PRICE.toNat) then _ else _) = _ ↔ _
  by_cases positive : 0 < price ∧ price ≤ MAX_PRICE.toNat
  case neg =>
    rw [ite_eq_left positive]
    exact ⟨(fun h => nomatch h), fun h => absurd ⟨h.1.1, h.1.2.1⟩ positive⟩
  rw [ite_eq_right (not_not_intro positive)]
  by_cases inside : (price - mark.toNat) + (mark.toNat - price) ≤ mark.toNat * band.toNat / BPS_DEN.toNat
  case neg =>
    rw [ite_eq_left inside]
    exact ⟨(fun h => nomatch h), fun h => absurd h.1.2.2 inside⟩
  rw [ite_eq_right (not_not_intro inside)]
  exact ⟨fun h => ⟨⟨positive.1, positive.2, inside⟩, (Except.ok.inj h).symm⟩, fun h => by rw [h.2]⟩

/-- What of the context a step needs, besides the ask. -/
def Ready (d : Audit.Quote) : Prop :=
  d.settings.allowedCount.toNat ≤ 8 ∧ d.settings.halfSpreadBps ≤ BPS_DEN ∧
    ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE

/-- A market has one noted price. -/
theorem noted_unique {data : ByteArray} {now : Now} {market price price' : UInt64} {old old' : Nat}
    (a : Noted data now market price old) (b : Noted data now market price' old') : price = price' ∧ old = old' := by
  obtain ⟨i, at_, priced, -, -, aged⟩ := a
  obtain ⟨j, at', priced', -, -, aged'⟩ := b
  obtain rfl : i = j := Option.some.inj (at_.symm.trans at')
  exact ⟨priced.symm.trans priced', aged.trans aged'.symm⟩

/-- The ask is answered by this quote. -/
def Gets (d : Audit.Quote) (a : MatcherRow) (r : UInt64 × UInt64) : Prop :=
  a.oldPrice = 0 ∧ a.takerBuys ≤ 1 ∧ 0 < a.qty ∧ 0 < a.mark ∧ a.mark ≤ MAX_PRICE ∧ a.bandBps ≤ BPS_DEN ∧
  ∃ real old, Noted d.context.old.data d.now a.marketId real old ∧ Audit.Quote.Fits a (d.price a real old) ∧
    r = (UInt64.ofNat (d.price a real old), d.filled a)

theorem quoteE_ok (d : Audit.Quote) (j : Nat) (r : UInt64 × UInt64)
    (never : NeverOverflows d.settings.halfSpreadBps d.settings.impactBps d.settings.maxFillQty d.settings.maxAge
      d.settings.staleCentiBps) :
    quoteE d.ix d.context.old.data d.now (countOf d) j = .ok r ↔ Ready d ∧ Gets d (d.ask j) r := by
  have itemIs : itemAt d.ix j = d.ask j := rfl
  have marksIs : (∀ i < (countOf d).toNat, (itemAt d.ix i).mark ≤ MAX_PRICE) ↔
      ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE := by
    rw [countOf_toNat]
    exact Iff.rfl
  have allowedIs : (byteArrayRead d.context.old.data 201).toNat = d.settings.allowedCount.toNat := rfl
  have spreadIs : byteArrayReadU64 d.context.old.data 176 = d.settings.halfSpreadBps := rfl
  have impactIs : byteArrayReadU64 d.context.old.data 184 = d.settings.impactBps := rfl
  have fillIs : byteArrayReadU64 d.context.old.data 192 = d.settings.maxFillQty := rfl
  have ageIs : byteArrayReadU64 d.context.old.data 272 = d.settings.maxAge := rfl
  have rateIs : byteArrayReadU64 d.context.old.data 288 = d.settings.staleCentiBps := rfl
  have spread : d.settings.halfSpreadBps.toNat ≤ 10000 ↔ d.settings.halfSpreadBps ≤ BPS_DEN := by
    change d.settings.halfSpreadBps.toNat ≤ BPS_DEN.toNat ↔ _
    exact UInt64.le_iff_toNat_le.symm
  have halfIs : halfAfter d.settings.halfSpreadBps.toNat
      (PropAmm.value d.ix d.settings.maxFillQty (· == (d.ask j).takerBuys) (countOf d).toNat)
      (PropAmm.value d.ix d.settings.maxFillQty (fun b => !(b == (d.ask j).takerBuys)) (countOf d).toNat) =
        d.half (d.ask j) := by
    rw [countOf_toNat, value_eq, value_eq]
    rfl
  have filledIs : capped (d.ask j).qty d.settings.maxFillQty = d.filled (d.ask j) := rfl
  have placeIs : placeOf d.context.old.data (d.ask j).marketId = place d.context.old.data (d.ask j).marketId := rfl
  have fill : d.settings.maxFillQty.toNat * d.settings.impactBps.toNat / POS_SCALE.toNat < 2 ^ 64 ∧
      100 * (d.settings.halfSpreadBps.toNat +
        d.settings.maxFillQty.toNat * d.settings.impactBps.toNat / POS_SCALE.toNat) +
        d.settings.staleCentiBps.toNat * d.settings.maxAge.toNat < 2 ^ 64 := by
    unfold NeverOverflows at never
    omega
  unfold quoteE Ready Gets
  dsimp only
  rw [itemIs, allowedIs, spreadIs, impactIs, fillIs, ageIs, rateIs, placeIs]
  by_cases old : (d.ask j).oldPrice = 0
  case neg =>
    rw [ite_eq_left (show (d.ask j).oldPrice ≠ 0 from old)]
    exact ⟨(fun h => nomatch h), fun ⟨_, a⟩ => absurd a.1 old⟩
  rw [ite_eq_right (not_not_intro old)]
  by_cases params : (d.ask j).takerBuys ≤ 1 ∧ 0 < (d.ask j).qty ∧ 0 < (d.ask j).mark ∧
      (d.ask j).mark ≤ MAX_PRICE ∧ (d.ask j).bandBps ≤ BPS_DEN
  case neg =>
    rw [ite_eq_left params]
    exact ⟨(fun h => nomatch h), fun ⟨_, a⟩ => absurd ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩ params⟩
  rw [ite_eq_right (not_not_intro params)]
  by_cases allowed : d.settings.allowedCount.toNat ≤ 8
  case neg =>
    rw [ite_eq_left allowed]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.1 allowed⟩
  rw [ite_eq_right (not_not_intro allowed)]
  cases listed : place d.context.old.data (d.ask j).marketId with
  | none =>
    refine ⟨(fun h => nomatch h), fun ⟨_, _, _, _, _, _, _, _, _, ⟨i, at_, _⟩, _⟩ => ?_⟩
    rw [listed] at at_
    exact nomatch at_
  | some i =>
    dsimp only
    by_cases spreadNat : d.settings.halfSpreadBps.toNat ≤ 10000
    case neg =>
      rw [ite_eq_left spreadNat]
      exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd (spread.mpr a.2.1) spreadNat⟩
    rw [ite_eq_right (not_not_intro spreadNat), ite_eq_right (not_not_intro fill.1),
      ite_eq_right (not_not_intro fill.2)]
    have realIs : byteArrayReadU64 d.context.old.data (584 + 8 * i) = notedPrice d.context.old.data i := rfl
    have timeIs : byteArrayReadU64 d.context.old.data (648 + 8 * i) = notedTime d.context.old.data i := rfl
    have clockIs : byteArrayReadU64 d.context.old.data (712 + 8 * i) = notedClock d.context.old.data i := rfl
    rw [realIs, timeIs, clockIs]
    -- what `Noted` says at this place
    have noted : ∀ real old, Noted d.context.old.data d.now (d.ask j).marketId real old ↔
        notedPrice d.context.old.data i = real ∧ real ≠ 0 ∧
          Young (notedClock d.context.old.data i != 0) d.now d.settings.maxAge (notedTime d.context.old.data i) ∧
          old = age (notedClock d.context.old.data i != 0) d.now (notedTime d.context.old.data i) := by
      intro real old
      refine ⟨fun ⟨k, at_, rest⟩ => ?_, fun h => ⟨i, listed, h⟩⟩
      obtain rfl : i = k := Option.some.inj (listed.symm.trans at_)
      exact rest
    by_cases zero : notedPrice d.context.old.data i = 0
    · rw [ite_eq_left zero]
      refine ⟨(fun h => nomatch h), fun ⟨_, _, _, _, _, _, _, real, old, n, _⟩ => ?_⟩
      obtain ⟨is, live, _⟩ := (noted real old).mp n
      exact absurd (is.symm.trans zero) live
    rw [ite_eq_right zero]
    have young := Percolator.Oracles.Proofs.AdapterRead.young (notedClock d.context.old.data i != 0) d.now
      d.settings.maxAge (notedTime d.context.old.data i)
    cases fresh : freshAt (notedClock d.context.old.data i != 0) d.now (notedTime d.context.old.data i)
      d.settings.maxAge
    · rw [ite_eq_left rfl]
      refine ⟨(fun h => nomatch h), fun ⟨_, _, _, _, _, _, _, real, old, n, _⟩ => ?_⟩
      have := young.mpr ((noted real old).mp n).2.2.1
      rw [fresh] at this
      exact nomatch this
    rw [ite_eq_right (by decide)]
    have isYoung := young.mp fresh
    by_cases marks : ∀ k < d.count, (d.ask k).mark ≤ MAX_PRICE
    case neg =>
      rw [ite_eq_left (fun h => marks (marksIs.mp h))]
      exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.2.2 marks⟩
    rw [ite_eq_right (not_not_intro (marksIs.mpr marks)), halfIs, filledIs]
    refine (answerE_ok _ _ _ _ _ _ _ _ _ _).trans ?_
    change (Audit.Quote.Fits (d.ask j) (d.price (d.ask j) (notedPrice d.context.old.data i)
          (age (notedClock d.context.old.data i != 0) d.now (notedTime d.context.old.data i))) ∧
        r = (UInt64.ofNat (d.price (d.ask j) (notedPrice d.context.old.data i)
          (age (notedClock d.context.old.data i != 0) d.now (notedTime d.context.old.data i))),
          d.filled (d.ask j))) ↔ _
    constructor
    · intro ⟨fits, is⟩
      exact ⟨⟨allowed, spread.mp spreadNat, marks⟩, old, params.1, params.2.1, params.2.2.1, params.2.2.2.1,
        params.2.2.2.2, _, _, (noted _ _).mpr ⟨rfl, zero, isYoung, rfl⟩, fits, is⟩
    · intro ⟨_, _, _, _, _, _, _, real, old, n, fits, is⟩
      obtain ⟨rfl, -, -, rfl⟩ := (noted real old).mp n
      exact ⟨fits, is⟩

/-- A step that succeeds says that no setting can overflow. -/
theorem overflows_not (d : Audit.Quote) (j : Nat) (r : UInt64 × UInt64)
    (step : quoteE d.ix d.context.old.data d.now (countOf d) j = .ok r) :
    NeverOverflows d.settings.halfSpreadBps d.settings.impactBps d.settings.maxFillQty d.settings.maxAge
      d.settings.staleCentiBps := by
  refine Classical.not_not.mp fun no => ?_
  unfold NeverOverflows at no
  have spreadIs : byteArrayReadU64 d.context.old.data 176 = d.settings.halfSpreadBps := rfl
  have impactIs : byteArrayReadU64 d.context.old.data 184 = d.settings.impactBps := rfl
  have fillIs : byteArrayReadU64 d.context.old.data 192 = d.settings.maxFillQty := rfl
  have ageIs : byteArrayReadU64 d.context.old.data 272 = d.settings.maxAge := rfl
  have rateIs : byteArrayReadU64 d.context.old.data 288 = d.settings.staleCentiBps := rfl
  unfold quoteE at step
  dsimp only at step
  rw [spreadIs, impactIs, fillIs, ageIs, rateIs] at step
  repeat' split at step
  all_goals first | exact nomatch step | contradiction

/-! ### The call -/

theorem quote_specs (d : Audit.Quote) (at_ : Now) :
    (∀ p ∈ (quoteHandler at_).specs, p.2.Sat d.inputs p.1) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
  have one : (Context.accountOf contextSize { writable := true }).Sat d.inputs (0 : Fin 3) ↔
      metaIsWritable d.metas (d.key 0) = true ∧ IsContext (d.c.acctOrEmpty (d.key 0)) d.pid := by
    refine (d.sat_record 0 (Context.accountOf contextSize { writable := true }) rfl rfl rfl rfl
      (UInt64.le_refl _)).trans ⟨fun h => ⟨h.1 rfl, h.2.2⟩, fun h => ⟨fun _ => h.1, fun s => ?_, h.2⟩⟩
    cases s
  -- nothing is asked of the other two accounts
  have none_ : ∀ i : Fin 3, ({} : AccountSpec (Fin 3)).Sat d.inputs i := fun _ => by
    exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, trivial, fun h => absurd h (by decide),
      fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun h => Bool.noConfusion h, fun _ h => (nomatch h)⟩
  change _ ↔ _
  simp only [quoteHandler, contextSpec, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, one, none_]


/-- The context with the request's number in its header. -/
def started (d : Audit.Quote) : ByteArray :=
  applyWordsBytes d.context.old.data (Context.set [.header 0, .seq d.number]).words

theorem started_facts (d : Audit.Quote) (record : IsContext d.context.old d.pid) :
    (started d).size = 776 ∧ byteArrayReadU32 (started d) 0 = Context.marker ∧ (view (started d)).status = 0 ∧
      (view (started d)).seq = d.number ∧
      ∀ off, 16 ≤ off → byteArrayReadU64 (started d) off = byteArrayReadU64 d.context.old.data off ∧
        byteArrayRead (started d) off = byteArrayRead d.context.old.data off := by
  have size : d.context.old.data.size = 776 := record.2.2.1
  have tagged : byteArrayReadU32 d.context.old.data 0 = Context.marker := record.2.2.2
  have whole : view (started d) = { view d.context.old.data with status := 0, seq := d.number } := by
    unfold view started
    exact (Context.readBytes_set d.context.old.data _ (by rw [size]; decide)).trans rfl
  have miss : ∀ j n : Nat, 16 ≤ j → Miss (Context.set [.header 0, .seq d.number]).words j n := by
    intro j n far w m
    simp [Context.set, Context.Put.writes, LeanSVM.Writes.put] at m
    rcases m with rfl | rfl | nothing
    · exact Or.inl (by show 0 + 8 ≤ j; omega)
    · exact Or.inl (by show 8 + 8 ≤ j; omega)
    · exact nomatch nothing
  refine ⟨(DslLifecycle.applyWordsBytes_size ..).trans size,
    Context.set_marker _ [.header 0, .seq d.number] (by rw [size]; decide) tagged, ?_, ?_, fun off far => ?_⟩
  · rw [whole]
  · rw [whole]
  · exact ⟨TypedRecord.read64_miss _ _ _ (miss _ _ far), TypedRecord.read8_miss _ _ _ (miss _ _ far)⟩

theorem quoteE_started (d : Audit.Quote) (record : IsContext d.context.old d.pid) (now : Now) (j : Nat) :
    quoteE d.ix (started d) now (countOf d) j = quoteE d.ix d.context.old.data now (countOf d) j := by
  obtain ⟨-, -, -, -, same⟩ := started_facts d record
  exact quoteE_same _ _ _ _ _ _ (same 201 (by decide)).2 (fun k h => (same _ (by omega)).1)

/-- What the loop does from the chain before the call. -/
def Loops (d : Audit.Quote) (last : ByteArray) : Prop :=
  (quoteLoop (0 : Fin 3) Quoting.count Quoting.now).result (quotingOf d.ix d.now) d.ix
    (StepHandler.startTable (fun slot => quoteHandler ⟨slot, d.c.unixTimestamp⟩)
      (quoteLoop (0 : Fin 3) Quoting.count Quoting.now) d.inputs (quotingOf d.ix d.now) d.c.slot
      (quotingOf d.ix d.now)) = .ok last

theorem loops_iff (d : Audit.Quote) (record : IsContext d.context.old d.pid) (few : d.count ≤ 8) (last : ByteArray) :
    Loops d last ↔ ∃ r : Nat → UInt64 × UInt64,
      (∀ j < d.count, quoteE d.ix d.context.old.data d.now (countOf d) j = .ok (r j)) ∧
        last = apply (started d) r d.count := by
  unfold Loops StepHandler.Loop.result
  change (List.range (countOf d).toNat).foldlM (fun t j => (quoteE d.ix t d.now (countOf d) j).map fun q =>
    applyWordsBytes t (quoteWords (.ofNat j) q)) (started d) = .ok last ↔ _
  rw [countOf_toNat, fold_iff d.ix (started d) d.now (countOf d) d.count few]
  simp only [quoteE_started d record]

theorem quote_both (d : Audit.Quote) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  obtain ⟨three, ran⟩ := ran_timed d _ table quote_row ok (by decide) unique
  have long : 64 ≤ d.ix.size :=
    long_of_ran (quoteSteps d.c.unixTimestamp) (quote_safe _) (quote_bounded _) d.fits ran (by decide)
  have met := met_of_ran d (quoteSteps d.c.unixTimestamp) (quote_safe _) (quote_bounded _) three ran (by decide)
  have distinct := met.distinct
  have steps := StepHandler.ran (fun slot => quoteHandler ⟨slot, d.c.unixTimestamp⟩)
    (quoteLoop 0 Quoting.count Quoting.now) (fun _ => quote_safe _) (fun _ => quote_bounded _)
    (refines 0 Quoting.count Quoting.now) (quote_checked _)
  obtain ⟨_, a, new, last, specs, read, computed, folded, silent, changed⟩ :=
    steps d.c d.committed d.metas d.sg d.ix d.pid PErr.aliasedAccounts d.calls d.fits ran
  obtain ⟨writes, record⟩ := (quote_specs d d.now).mp specs
  obtain ⟨running, counted, ⟨low, filling⟩, rfl⟩ := (quote_read d.now _ a).mp read
  have same : new = quotingOf d.ix d.now := by
    have : (Pure.pure (quotingOf d.ix d.now) : Scalar Quoting).eval = .ok new := computed
    exact (Except.ok.inj this).symm
  subst same
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  obtain ⟨some_, most, inside⟩ := (count_ok d.ix d.now ixSmall).mp counted
  change Loops d last at folded
  obtain ⟨r, each, rfl⟩ := (loops_iff d record most last).mp folded
  have positive : 0 < d.count := some_
  -- a step that succeeds says that no setting can overflow
  have never : NeverOverflows d.settings.halfSpreadBps d.settings.impactBps d.settings.maxFillQty d.settings.maxAge
      d.settings.staleCentiBps := overflows_not d 0 _ (each 0 positive)
  have all : ∀ j < d.count, Ready d ∧ Gets d (d.ask j) (r j) := fun j hj => (quoteE_ok d j _ never).mp (each j hj)
  obtain ⟨⟨allowed, spread, -⟩, -⟩ := all 0 positive
  have answerable : ∀ j < d.count, d.Answerable (d.ask j) := by
    intro j hj
    obtain ⟨-, a, b, c, e, f, g, real, old, noted, fits, -⟩ := all j hj
    exact ⟨a, b, c, e, f, g, real, old, noted, fits⟩
  have live := record.1
  have eight : d.count ≤ 8 := most
  have committed : d.committed.acctOrEmpty (d.key 0) =
      { d.c.acctOrEmpty (d.key 0) with data := apply (started d) r d.count } := changed.1
  have after : d.after.acctOrEmpty (d.key 0) =
      { d.c.acctOrEmpty (d.key 0) with data := apply (started d) r d.count } :=
    (d.after_acct ok (.inl (by rw [committed]; exact live))).trans committed
  have dataNew : d.context.new.data = apply (started d) r d.count := congrArg ChainAcct.data after
  obtain ⟨size, marker, status, seq, kept⟩ := started_facts d record
  obtain ⟨stored, rest⟩ := apply_reads (started d) size r d.count most
  have allowedAll : d.Allowed := ⟨three, distinct, long, writes, record, running, some_, most, inside, filling,
    allowed, spread, never, answerable⟩
  refine ⟨allowedAll, ?_, ?_, ?_, silent⟩
  · unfold Audit.Quote.Effect
    dsimp only
    rw [dataNew]
    refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj more => ?_, fun i hi => ?_⟩
    · exact ((rest 0 4 (.inl (by omega))).2.1 rfl).trans marker
    · exact ((rest 4 4 (.inl (by omega))).2.1 rfl).trans status
    · exact ((rest 8 8 (.inl (by omega))).2.2 rfl).trans seq
    · obtain ⟨-, -, -, -, -, -, -, real, old, noted, fits, is⟩ := all j hj
      obtain ⟨price, qty⟩ := stored j hj
      rw [price, qty, is]
      have small : d.price (d.ask j) real old < 2 ^ 64 := Nat.lt_of_le_of_lt fits.2.1 (by decide)
      exact ⟨⟨real, old, noted, UInt64.toNat_ofNat_of_lt' small⟩, rfl⟩
    · unfold quotePrice quoteQty
      rw [(rest _ 8 (.inr (by omega))).2.2 rfl, (rest _ 8 (.inr (by omega))).2.2 rfl]
      exact ⟨(kept _ (by omega)).1, (kept _ (by omega)).1⟩
    · rw [(rest _ 8 (.inr (by omega))).2.2 rfl]
      exact (kept _ (by omega)).1
  · refine ⟨live, ?_, ?_⟩
    · change d.after.acctOrEmpty (d.key 0) = { d.c.acctOrEmpty (d.key 0) with data := d.context.new.data }
      rw [dataNew]; exact after
    · change d.context.new.data.size = d.context.old.data.size
      rw [dataNew, apply_size, size]
      exact record.2.2.1.symm
  · exact fun k away => changed.2.1 k fun is => away (is ▸ List.mem_singleton.mpr rfl)

theorem quote_works (d : Audit.Quote) (al : d.Allowed) : d.ok := by
  obtain ⟨count, distinct, long, writes, record, running, some_, most, inside, filling, allowed, spread, never,
    each⟩ := al
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have ready : Ready d := ⟨allowed, spread, fun i hi => (each i hi).2.2.2.2.1⟩
  have unique_ : ((d.metas.take 3).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  have specs := (quote_specs d d.now).mpr ⟨writes, record⟩
  have read : (quoteHandler d.now).read.eval d.inputs = .ok (quotingOf d.ix d.now) :=
    (quote_read d.now d.inputs (quotingOf d.ix d.now)).mpr
      ⟨running, (count_ok d.ix d.now ixSmall).mpr ⟨some_, most, inside⟩, ⟨spread, filling⟩, rfl⟩
  have step : ∀ j < d.count, ∃ q, quoteE d.ix d.context.old.data d.now (countOf d) j = .ok q := by
    intro j hj
    obtain ⟨a, b, c, e, f, g, real, old, noted, fits⟩ := each j hj
    exact ⟨_, (quoteE_ok d j _ never).mpr ⟨ready, a, b, c, e, f, g, real, old, noted, fits, rfl⟩⟩
  have result : Loops d (apply (started d)
      (fun j => (quoteE d.ix d.context.old.data d.now (countOf d) j).toOption.getD (0, 0)) d.count) := by
    refine (loops_iff d record most _).mpr ⟨_, fun j hj => ?_, rfl⟩
    obtain ⟨q, is⟩ := step j hj
    rw [is]
    rfl
  obtain ⟨post, run, -, -, accepted⟩ := StepHandler.works_run (fun slot => quoteHandler ⟨slot, d.c.unixTimestamp⟩)
    (quoteLoop (0 : Fin 3) Quoting.count Quoting.now) (fun _ => quote_safe _) (fun _ => quote_bounded _)
    (refines (0 : Fin 3) Quoting.count Quoting.now) (quote_checked _) d.c d.metas d.sg d.ix d.pid PErr.aliasedAccounts
    d.cpi d.linked d.returns d.fits d.enough unique_ long (quotingOf d.ix d.now) (quotingOf d.ix d.now) _ specs
    (fun p listed => nomatch listed) read rfl result
  refine ⟨post, ?_, accepted⟩
  have routed : entry ACC_MEM_LO d.start = CheckedDispatch.exactly 3
      (Handler.entryTimed (fun now => quoteSteps now.unixTime now.slot) getClockNow PErr.aliasedAccounts)
      Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact quote_row) unique)
  have one : d.metas.length = 3 := count
  rw [routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact (Handler.entryTimed_start (fun now => quoteSteps now.unixTime now.slot) PErr.aliasedAccounts d.cpi d.linked
    d.returns d.fits d.enough unique_).trans run

theorem quoteExactlyWhenAllowed : Audit.QuoteExactlyWhenAllowed :=
  ⟨quote_exactly, fun d => ⟨fun ok => (quote_both d ok).1, quote_works d⟩⟩

theorem quoteEffect : Audit.QuoteEffect := fun d ok => (quote_both d ok).2

theorem quoteGood : Audit.QuoteGood := by
  intro d ok j hj
  obtain ⟨al, effect, -⟩ := quote_both d ok
  obtain ⟨-, -, -, -, -, -, -, -, -, filling, -, -, -, answers⟩ := al
  obtain ⟨-, -, -, quotes, -⟩ := effect
  obtain ⟨⟨real, old, noted, price⟩, qty⟩ := quotes j hj
  obtain ⟨-, -, some_, marked, under, band, real', old', noted', fits⟩ := answers j hj
  obtain ⟨rfl, rfl⟩ := noted_unique noted' noted
  have bounds : ((d.ask j).takerBuys ≠ 0 → (d.ask j).mark.toNat ≤ d.price (d.ask j) real' old' ∧
        real'.toNat ≤ d.price (d.ask j) real' old') ∧
      ((d.ask j).takerBuys = 0 → d.price (d.ask j) real' old' ≤ (d.ask j).mark.toNat ∧
        d.price (d.ask j) real' old' ≤ real'.toNat) := by
    unfold Audit.Quote.price
    split
    · next buys => exact ⟨fun _ => by omega, fun h => absurd h buys⟩
    · next sells => exact ⟨fun h => absurd h sells, fun _ => by omega⟩
  have filled : 0 < d.filled (d.ask j) ∧ d.filled (d.ask j) ≤ (d.ask j).qty := by
    have q := UInt64.lt_iff_toNat_lt.mp some_
    have f := UInt64.lt_iff_toNat_lt.mp filling
    have is : d.filled (d.ask j) = if (d.ask j).qty ≤ d.settings.maxFillQty then (d.ask j).qty
        else d.settings.maxFillQty := rfl
    rw [is]
    split
    · exact ⟨some_, UInt64.le_refl _⟩
    · next gt =>
      refine ⟨filling, UInt64.le_iff_toNat_le.mpr ?_⟩
      have : ¬ (d.ask j).qty.toNat ≤ d.settings.maxFillQty.toNat := fun h => gt (UInt64.le_iff_toNat_le.mpr h)
      omega
  dsimp only
  rw [qty]
  refine ⟨real', old', noted, fun h => ?_, fun h => ?_, by rw [price]; exact fits, filled.1, filled.2⟩
  · have := bounds.1 h
    exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [price]; exact this.1),
      UInt64.le_iff_toNat_le.mpr (by rw [price]; exact this.2)⟩
  · have := bounds.2 h
    exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [price]; exact this.1),
      UInt64.le_iff_toNat_le.mpr (by rw [price]; exact this.2)⟩

theorem quoteGoodAnswer : Audit.QuoteGoodAnswer := by
  intro d ok
  obtain ⟨al, effect, data, -, -⟩ := quote_both d ok
  obtain ⟨marker, status, seq, quotes, -⟩ := effect
  have size : d.context.new.data.size = 776 := by
    obtain ⟨-, -, same⟩ := data
    change d.context.new.data.size = d.context.old.data.size at same
    rw [same]
    exact al.2.2.2.2.1.2.2.1
  refine ⟨by rw [size]; decide, marker, status, seq, fun j hj => ?_⟩
  obtain ⟨real, age, noted, -, -, fits, some_, asked⟩ := quoteGood d ok j hj
  exact ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [UInt64.toNat_zero]; exact fits.1),
    UInt64.le_iff_toNat_le.mpr fits.2.1, some_, asked⟩

theorem olderIsNeverCheaper : Audit.OlderIsNeverCheaper := by
  intro d a young old le
  unfold Audit.Quote.distance
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _))

/-! ### A quote that works -/

/-- A context of `ownerKey`: spread 10 bps, no impact, fill limit 100, market 7 on the list, age limit 60, and a price
of 1000000 noted in slot 10. -/
def quoteContext : ChainAcct :=
  ⟨contextKey, progKey, 1, ⟨⟨u32ToLeBytes Context.marker ++ List.replicate 140 0 ++ pubkeyToBytes ownerKey ++
    u64ToLeBytes 10 ++ u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ [0, 1, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 7 ++
    List.replicate 56 0 ++ u64ToLeBytes 60 ++ List.replicate 304 0 ++ u64ToLeBytes 1000000 ++ List.replicate 56 0 ++
    u64ToLeBytes 10 ++ List.replicate 120 0⟩⟩, false⟩

/-- The request number 5: the taker buys 50 of market 7 at the mark 1000000, band 500 bps. -/
def quoteIx : ByteArray :=
  ⟨⟨[2, 1, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 5 ++ [1, 0, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 7 ++ u64ToLeBytes 50 ++
    u64ToLeBytes 1000000 ++ u64ToLeBytes 500 ++ u64ToLeBytes 0⟩⟩

def quoting : Audit.Quote where
  c := WitnessAuto.mkChain 10 [quoteContext, ownerAcct]
  pid := progKey
  sg := []
  ix := quoteIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩, ⟨⟨9, 9, 9, 9⟩, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 3
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 3 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (by
      revert m
      decide +kernel : ((WitnessAuto.mkChain 10 [quoteContext, ownerAcct]).acctOrEmpty m.key).data.size ≤ 10_000)
      (by decide)
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

theorem quoting_allowed : quoting.Allowed := by
  unfold Audit.Quote.Allowed Attempt.Distinct IsContext IsRecord NeverOverflows
  refine ⟨rfl, ?c1, ?c2, ?c3, ⟨?r1, ?r2, ?r3, ?r4⟩, ?c4, ?c5, ?c6, ?c7, ?c8, ?c9, ?c10, ?c11, fun j small => ?c12⟩
  case c1 => decide +kernel
  case c2 => decide +kernel
  case c3 => rfl
  case r1 => decide +kernel
  case r2 => decide +kernel
  case r3 => decide +kernel
  case r4 => decide +kernel
  case c4 => decide +kernel
  case c5 => decide +kernel
  case c6 => decide +kernel
  case c7 => decide +kernel
  case c8 => decide +kernel
  case c9 => decide +kernel
  case c10 => decide +kernel
  case c11 => decide +kernel
  case c12 =>
    have one : quoting.count = 1 := by decide +kernel
    obtain rfl : j = 0 := by omega
    unfold Audit.Quote.Answerable Noted Young
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, 1000000, 0, ⟨0, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
      by decide +kernel⟩, ?_⟩
    · have slots : (notedClock quoting.context.old.data 0 != 0) = false := by decide +kernel
      rw [slots]
      exact ⟨by decide +kernel, by decide +kernel⟩
    · unfold Audit.Quote.Fits
      exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem someQuoteSucceeds : Audit.SomeQuoteSucceeds := ⟨quoting, quote_works quoting quoting_allowed⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
