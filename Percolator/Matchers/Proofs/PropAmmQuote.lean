import Percolator.Matchers.Proofs.PropAmmQuoteLoop

/-! # Proofs of the PropAMM's promises: the quote -/
set_option autoImplicit false

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBranch LeanSVM.Verify.StepHandler Percolator Percolator.PropAmm
  Percolator.PropAmm.Audit
open LeanSVM.Verify.DslLifecycle (applyWordsBytes)
open LeanSVM.Verify.TypedRecord (Miss)
open Percolator.LimitBook.Proofs (long_of_ok bind_bounded)

namespace Percolator.PropAmm.Proofs
open Percolator.PropAmm.Steps

theorem quoteEntry_eq : quoteEntry = Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem quote_row : ((2 : UInt8), CheckedDispatch.exactly 3
    (Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts)) ∈ rows := by
  rw [← quoteEntry_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem quote_exactly : Audit.Quote.ExactlyThisManyAccounts :=
  Attempt.exactlyOf (fun d h => d.row table quote_row h unique)

/-! ### `quoteE` says what the promise says -/

def countOf (d : Audit.Quote) : UInt64 := (quotingOf d.ix).count

theorem countOf_toNat (d : Audit.Quote) : (countOf d).toNat = d.count := count_toNat _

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

theorem listed_iff (d : Audit.Quote) (market : UInt64) :
    isListed d.context.old.data market = true ↔ d.Listed market := by
  unfold isListed Audit.Quote.Listed
  rw [List.any_eq_true]
  have same : d.settings.allowedCount.toNat = (byteArrayRead d.context.old.data 201).toNat := rfl
  simp only [List.mem_range, beq_iff_eq, same]

/-- What of the context a step needs, besides the ask. -/
def Ready (d : Audit.Quote) : Prop :=
  d.settings.allowedCount.toNat ≤ 8 ∧ d.settings.halfSpreadBps ≤ BPS_DEN ∧
    ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE

/-- With settings that fit, half-spread and impact never overflow. -/
theorem sum_small (d : Audit.Quote) (a : MatcherRow)
    (fit : d.settings.maxFillQty.toNat * d.settings.impactBps.toNat + d.settings.halfSpreadBps.toNat < 2 ^ 64) :
    d.half a + d.impact a < 2 ^ 64 := by
  have half : d.half a ≤ d.settings.halfSpreadBps.toNat := by
    unfold Audit.Quote.half
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.sub_le _ _
  have filled : (d.filled a).toNat ≤ d.settings.maxFillQty.toNat := by
    refine UInt64.le_iff_toNat_le.mp ?_
    change Min.min a.qty d.settings.maxFillQty ≤ _
    rw [UInt64.min_def]
    split
    · assumption
    · exact UInt64.le_refl _
  have impact : d.impact a ≤ d.settings.maxFillQty.toNat * d.settings.impactBps.toNat :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_right _ filled)
  omega

theorem quoteE_ok (d : Audit.Quote) (j : Nat) (r : UInt64 × UInt64)
    (fit : d.settings.maxFillQty.toNat * d.settings.impactBps.toNat + d.settings.halfSpreadBps.toNat < 2 ^ 64) :
    quoteE d.ix d.context.old.data (countOf d) j = .ok r ↔
      Ready d ∧ d.Answerable (d.ask j) ∧ r = (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j)) := by
  have itemIs : itemAt d.ix j = d.ask j := rfl
  have marksIs : (∀ i < (countOf d).toNat, (itemAt d.ix i).mark ≤ MAX_PRICE) ↔
      ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE := by
    rw [countOf_toNat]
    exact Iff.rfl
  have allowedIs : (byteArrayRead d.context.old.data 201).toNat = d.settings.allowedCount.toNat := rfl
  have spreadIs : byteArrayReadU64 d.context.old.data 176 = d.settings.halfSpreadBps := rfl
  have impactIs : byteArrayReadU64 d.context.old.data 184 = d.settings.impactBps := rfl
  have fillIs : byteArrayReadU64 d.context.old.data 192 = d.settings.maxFillQty := rfl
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
  unfold quoteE
  dsimp only
  rw [itemIs]
  rw [allowedIs, spreadIs, impactIs, fillIs, halfIs, filledIs]
  unfold answerE Audit.Quote.Answerable Ready
  have moveIs : (d.filled (d.ask j)).toNat * d.settings.impactBps.toNat / POS_SCALE.toNat = d.impact (d.ask j) := rfl
  dsimp only
  rw [moveIs]
  have priceIs : (if (d.ask j).takerBuys ≠ 0 then (d.ask j).mark.toNat +
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).bandBps.toNat / BPS_DEN.toNat
      else max 1 ((d.ask j).mark.toNat -
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).bandBps.toNat / BPS_DEN.toNat)) =
      d.price (d.ask j) := rfl
  rw [priceIs]
  -- the distance never passes the mark
  have near : (d.ask j).bandBps ≤ BPS_DEN → (d.ask j).mark ≤ MAX_PRICE →
      (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).bandBps.toNat / BPS_DEN.toNat <
        2 ^ 64 ∧
      (d.ask j).mark.toNat +
        (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).bandBps.toNat / BPS_DEN.toNat <
          2 ^ 64 := by
    intro band mark
    have b : (d.ask j).bandBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp band
    have m : (d.ask j).mark.toNat ≤ 1000000000000 := UInt64.le_iff_toNat_le.mp mark
    have le : (d.ask j).mark.toNat * min (d.half (d.ask j) + d.impact (d.ask j)) (d.ask j).bandBps.toNat /
        BPS_DEN.toNat ≤ (d.ask j).mark.toNat := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm BPS_DEN.toNat]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_right _ _) b)
    omega
  have zero : (d.ask j).oldPrice ≠ 0 ↔ ¬ (d.ask j).oldPrice = 0 := Iff.rfl
  by_cases old : (d.ask j).oldPrice = 0
  case neg =>
    rw [ite_eq_left (zero.mpr old)]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd a.1 old⟩
  rw [ite_eq_right (not_not_intro old)]
  by_cases params : (d.ask j).takerBuys ≤ 1 ∧ 0 < (d.ask j).qty ∧ 0 < (d.ask j).mark ∧
      (d.ask j).mark ≤ MAX_PRICE ∧ (d.ask j).bandBps ≤ BPS_DEN
  case neg =>
    rw [ite_eq_left params]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩ params⟩
  rw [ite_eq_right (not_not_intro params)]
  by_cases allowed : d.settings.allowedCount.toNat ≤ 8
  case neg =>
    rw [ite_eq_left allowed]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.1 allowed⟩
  rw [ite_eq_right (not_not_intro allowed)]
  cases listed : isListed d.context.old.data (d.ask j).marketId
  · rw [ite_eq_left rfl]
    refine ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => ?_⟩
    have := (listed_iff d _).mpr a.2.2.2.2.2.2.1
    rw [listed] at this
    exact nomatch this
  rw [ite_eq_right (by decide)]
  by_cases spreadNat : d.settings.halfSpreadBps.toNat ≤ 10000
  case neg =>
    rw [ite_eq_left spreadNat]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd (spread.mpr a.2.1) spreadNat⟩
  rw [ite_eq_right (not_not_intro spreadNat)]
  have spreadOk := spread.mp spreadNat
  by_cases marks : ∀ i < d.count, (d.ask i).mark ≤ MAX_PRICE
  case neg =>
    rw [ite_eq_left (fun h => marks (marksIs.mp h))]
    exact ⟨(fun h => nomatch h), fun ⟨a, _⟩ => absurd a.2.2 marks⟩
  rw [ite_eq_right (not_not_intro (marksIs.mpr marks))]
  have close := near params.2.2.2.2 params.2.2.2.1
  have sum := sum_small d (d.ask j) fit
  rw [ite_eq_right (not_not_intro sum), ite_eq_right (not_not_intro close.1),
    ite_eq_right (fun h => h.2 close.2)]
  by_cases within : d.price (d.ask j) ≤ MAX_PRICE.toNat
  case neg =>
    rw [ite_eq_left within]
    exact ⟨(fun h => nomatch h), fun ⟨_, a, _⟩ => absurd a.2.2.2.2.2.2.2 within⟩
  rw [ite_eq_right (not_not_intro within)]
  refine ⟨fun h => ⟨⟨allowed, spreadOk, marks⟩, ⟨old, params.1, params.2.1, params.2.2.1, params.2.2.2.1,
    params.2.2.2.2, (listed_iff d _).mp listed, within⟩, (Except.ok.inj h).symm⟩,
    fun ⟨_, _, e⟩ => by rw [e]⟩

/-! ### The call -/

theorem quote_specs (d : Audit.Quote) :
    (∀ p ∈ quoteHandler.specs, p.2.Sat d.inputs p.1) ↔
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
    (started d).size = 272 ∧ byteArrayReadU32 (started d) 0 = Context.marker ∧ (view (started d)).status = 0 ∧
      (view (started d)).seq = d.number ∧
      ∀ off, 16 ≤ off → byteArrayReadU64 (started d) off = byteArrayReadU64 d.context.old.data off ∧
        byteArrayRead (started d) off = byteArrayRead d.context.old.data off := by
  have size : d.context.old.data.size = 272 := record.2.2.1
  have tagged : byteArrayReadU32 d.context.old.data 0 = Context.marker := record.2.2.2
  have whole : view (started d) = { view d.context.old.data with status := 0, seq := d.number } := by
    unfold view started
    exact (Context.readBytes_set d.context.old.data _ (by omega)).trans rfl
  have miss : ∀ j n : Nat, 16 ≤ j → Miss (Context.set [.header 0, .seq d.number]).words j n := by
    intro j n far w m
    simp [Context.set, Context.Put.writes, LeanSVM.Writes.put] at m
    rcases m with rfl | rfl | nothing
    · exact Or.inl (by show 0 + 8 ≤ j; omega)
    · exact Or.inl (by show 8 + 8 ≤ j; omega)
    · exact nomatch nothing
  refine ⟨(DslLifecycle.applyWordsBytes_size ..).trans size,
    Context.set_marker _ [.header 0, .seq d.number] (by omega) tagged, ?_, ?_, fun off far => ?_⟩
  · rw [whole]
  · rw [whole]
  · exact ⟨TypedRecord.read64_miss _ _ _ (miss _ _ far), TypedRecord.read8_miss _ _ _ (miss _ _ far)⟩

theorem quoteE_started (d : Audit.Quote) (record : IsContext d.context.old d.pid) (j : Nat) :
    quoteE d.ix (started d) (countOf d) j = quoteE d.ix d.context.old.data (countOf d) j := by
  obtain ⟨-, -, -, -, same⟩ := started_facts d record
  exact quoteE_same _ _ _ _ _ (same 201 (by decide)).2 (fun k => (same _ (by omega)).1) (same 176 (by decide)).1
    (same 184 (by decide)).1 (same 192 (by decide)).1

/-- What the loop does from the chain before the call. -/
def Loops (d : Audit.Quote) (last : ByteArray) : Prop :=
  (quoteLoop (0 : Fin 3) Quoting.count).result (quotingOf d.ix) d.ix
    (StepHandler.startTable (fun _ => quoteHandler) (quoteLoop (0 : Fin 3) Quoting.count) d.inputs (quotingOf d.ix)
      d.c.slot (quotingOf d.ix)) = .ok last

theorem loops_iff (d : Audit.Quote) (record : IsContext d.context.old d.pid) (few : d.count ≤ 8) (last : ByteArray) :
    Loops d last ↔ ∃ r : Nat → UInt64 × UInt64,
      (∀ j < d.count, quoteE d.ix d.context.old.data (countOf d) j = .ok (r j)) ∧
        last = apply (started d) r d.count := by
  unfold Loops StepHandler.Loop.result
  change (List.range (countOf d).toNat).foldlM (fun t j => (quoteE d.ix t (countOf d) j).map fun q =>
    applyWordsBytes t (quoteWords (.ofNat j) q)) (started d) = .ok last ↔ _
  rw [countOf_toNat, fold_iff d.ix (started d) (countOf d) d.count few]
  simp only [quoteE_started d record]

theorem quote_both (d : Audit.Quote) (ok : d.ok) :
    d.Allowed ∧ d.Effect ∧ d.context.OnlyDataChanges ∧ d.OnlyChanges [d.context.key] ∧ d.calls = [] := by
  have ran := d.row table quote_row ok unique
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (by decide)
  have long : 64 ≤ d.ix.size :=
    long_of_ok d quoteSteps table quote_row quote_safe quote_bounded ok (by decide) unique
  obtain ⟨count, distinct, -⟩ := d.met quoteSteps table quote_row quote_safe quote_bounded ok (by decide) unique
  have steps := StepHandler.ran (fun _ => quoteHandler) (quoteLoop 0 Quoting.count) (fun _ => quote_safe)
    (fun _ => quote_bounded) (refines 0 Quoting.count) quote_checked
  obtain ⟨_, a, new, last, specs, read, computed, folded, silent, changed⟩ :=
    steps d.c d.committed d.metas d.sg d.ix d.pid PErr.aliasedAccounts d.calls d.fits ran
  obtain ⟨writes, record⟩ := (quote_specs d).mp specs
  obtain ⟨running, counted, ⟨low, filling⟩, fits, rfl⟩ := (quote_read _ a).mp read
  have same : new = quotingOf d.ix := by
    have : (Pure.pure (quotingOf d.ix) : Scalar Quoting).eval = .ok new := computed
    exact (Except.ok.inj this).symm
  subst same
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  obtain ⟨some_, most, inside⟩ := (count_ok d.ix ixSmall).mp counted
  change Loops d last at folded
  obtain ⟨r, each, rfl⟩ := (loops_iff d record most last).mp folded
  have fit := (quoteFits_iff _ _ _ low).mp fits
  have all : ∀ j < d.count, Ready d ∧ d.Answerable (d.ask j) ∧
      r j = (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j)) := fun j hj => (quoteE_ok d j _ fit).mp (each j hj)
  obtain ⟨⟨allowed, spread, -⟩, -, -⟩ := all 0 (show 0 < (byteArrayRead d.ix 1).toNat by omega)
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
  have allowedAll : d.Allowed := ⟨count, distinct, long, writes, record, running, some_, most, inside, filling,
    allowed, spread, fit, fun j hj => (all j hj).2.1⟩
  refine ⟨allowedAll, ?_, ?_, ?_, silent⟩
  · unfold Audit.Quote.Effect
    dsimp only
    rw [dataNew]
    have header : view (apply (started d) r d.count) = view (apply (started d) r d.count) := rfl
    refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj more => ?_, fun i hi => ?_⟩
    · exact ((rest 0 4 (.inl (by omega))).2.1 rfl).trans marker
    · exact ((rest 4 4 (.inl (by omega))).2.1 rfl).trans status
    · exact ((rest 8 8 (.inl (by omega))).2.2 rfl).trans seq
    · have answer := (all j hj).2
      obtain ⟨price, qty⟩ := stored j hj
      rw [price, qty, answer.2]
      have small : d.price (d.ask j) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt answer.1.2.2.2.2.2.2.2 (by decide)
      exact ⟨UInt64.toNat_ofNat_of_lt' small, rfl⟩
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
  obtain ⟨count, distinct, long, writes, record, running, some_, most, inside, filling, allowed, spread, fit,
    each⟩ := al
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have ready : Ready d := ⟨allowed, spread, fun i hi => (each i hi).2.2.2.2.1⟩
  have unique_ : ((d.metas.take 3).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  have specs := (quote_specs d).mpr ⟨writes, record⟩
  have read : quoteHandler.read.eval d.inputs = .ok (quotingOf d.ix) :=
    (quote_read d.inputs (quotingOf d.ix)).mpr
      ⟨running, (count_ok d.ix ixSmall).mpr ⟨some_, most, inside⟩, ⟨spread, filling⟩,
        (quoteFits_iff _ _ _ spread).mpr fit, rfl⟩
  have result : Loops d (apply (started d)
      (fun j => (UInt64.ofNat (d.price (d.ask j)), d.filled (d.ask j))) d.count) :=
    (loops_iff d record most _).mpr
      ⟨_, fun j hj => (quoteE_ok d j _ fit).mpr ⟨ready, each j hj, rfl⟩, rfl⟩
  obtain ⟨post, run, -⟩ := StepHandler.works_run (fun _ => quoteHandler) (quoteLoop (0 : Fin 3) Quoting.count)
    (fun _ => quote_safe) (fun _ => quote_bounded) (refines (0 : Fin 3) Quoting.count) quote_checked d.c d.metas d.sg
    d.ix d.pid PErr.aliasedAccounts d.cpi d.linked d.returns d.fits d.enough unique_ long (quotingOf d.ix)
    (quotingOf d.ix) _ specs (fun p listed => nomatch listed) read rfl result
  refine ⟨post, ?_⟩
  have routed : entry ACC_MEM_LO d.start = CheckedDispatch.exactly 3
      (Handler.entry quoteSteps getClockSlot PErr.aliasedAccounts) Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact quote_row) unique)
  have one : d.metas.length = 3 := count
  rw [routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

theorem quoteExactlyWhenAllowed : Audit.QuoteExactlyWhenAllowed :=
  ⟨quote_exactly, fun d => ⟨fun ok => (quote_both d ok).1, quote_works d⟩⟩

theorem quoteEffect : Audit.QuoteEffect := fun d ok => (quote_both d ok).2

theorem quoteGood : Audit.QuoteGood := by
  intro d ok j hj
  obtain ⟨al, effect, -⟩ := quote_both d ok
  have answer := al.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj
  have filling := al.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, quotes, -⟩ := effect
  obtain ⟨price, qty⟩ := quotes j hj
  obtain ⟨-, -, some_, marked, under, band, -, within⟩ := answer
  have m : 0 < (d.ask j).mark.toNat := UInt64.lt_iff_toNat_lt.mp marked
  have near : d.distance (d.ask j) ≤ (d.ask j).mark.toNat := by
    have b : (d.ask j).bandBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp band
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm BPS_DEN.toNat]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.min_le_right _ _) b)
  have bounds : 0 < d.price (d.ask j) ∧ ((d.ask j).takerBuys ≠ 0 → (d.ask j).mark.toNat ≤ d.price (d.ask j)) ∧
      ((d.ask j).takerBuys = 0 → d.price (d.ask j) ≤ (d.ask j).mark.toNat) := by
    unfold Audit.Quote.price
    split
    · next buys => exact ⟨by omega, fun _ => Nat.le_add_right _ _, fun h => absurd h buys⟩
    · next sells => exact ⟨by omega, fun h => absurd h sells, fun _ => by omega⟩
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
  have inBand : (d.price (d.ask j) - (d.ask j).mark.toNat) + ((d.ask j).mark.toNat - d.price (d.ask j)) ≤
      (d.ask j).mark.toNat * (d.ask j).bandBps.toNat / BPS_DEN.toNat := by
    have most : d.distance (d.ask j) ≤ (d.ask j).mark.toNat * (d.ask j).bandBps.toNat / BPS_DEN.toNat :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
    unfold Audit.Quote.price
    split <;> omega
  dsimp only
  rw [qty]
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (by rw [price]; exact bounds.1),
    UInt64.le_iff_toNat_le.mpr (by rw [price]; exact within),
    fun h => UInt64.le_iff_toNat_le.mpr (by rw [price]; exact bounds.2.1 h),
    fun h => UInt64.le_iff_toNat_le.mpr (by rw [price]; exact bounds.2.2 h), by rw [price]; exact inBand,
    filled.1, filled.2⟩

theorem quoteGoodAnswer : Audit.QuoteGoodAnswer := by
  intro d ok
  obtain ⟨-, effect, data, -, -⟩ := quote_both d ok
  obtain ⟨marker, status, seq, quotes, -⟩ := effect
  have size : d.context.new.data.size = 272 := by
    obtain ⟨-, -, same⟩ := data
    change d.context.new.data.size = d.context.old.data.size at same
    rw [same]
    exact ((quote_both d ok).1.2.2.2.2.1).2.2.1
  refine ⟨by rw [size]; decide, marker, status, seq, fun j hj => ?_⟩
  have good := quoteGood d ok j hj
  dsimp only at good
  obtain ⟨positive, most, -, -, -, some_, asked⟩ := good
  exact ⟨positive, most, some_, asked⟩

/-! ### A quote that works -/

/-- A context of `ownerKey`: spread 10 bps, no impact, fill limit 100, market 7 on the list. -/
def quoteContext : ChainAcct :=
  ⟨contextKey, progKey, 1, ⟨⟨u32ToLeBytes Context.marker ++ List.replicate 140 0 ++ pubkeyToBytes ownerKey ++
    u64ToLeBytes 10 ++ u64ToLeBytes 0 ++ u64ToLeBytes 100 ++ [0, 1, 0, 0, 0, 0, 0, 0] ++ u64ToLeBytes 7 ++
    List.replicate 56 0⟩⟩, false⟩

/-- The request number 5: the taker buys 50 of market 7 at the mark 1000000, band 500 bps. -/
def quoteIx : ByteArray :=
  ⟨#[2, 1, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes 5).toArray ++ #[1, 0, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes 7).toArray ++
    (u64ToLeBytes 50).toArray ++ (u64ToLeBytes 1000000).toArray ++ (u64ToLeBytes 500).toArray ++
    (u64ToLeBytes 0).toArray⟩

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

theorem quoteWorks : Audit.QuoteWorks :=
  ⟨quoting, quote_works quoting (by
    unfold Audit.Quote.Allowed Attempt.Distinct IsContext IsRecord
    refine ⟨rfl, by decide +kernel, by decide +kernel, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, fun j small => ?_⟩
    have one : quoting.count = 1 := by decide +kernel
    obtain rfl : j = 0 := by omega
    unfold Audit.Quote.Answerable Audit.Quote.Listed
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, ⟨0, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩)⟩

end Percolator.PropAmm.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs."
