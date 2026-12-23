import Percolator.Matchers.Proofs.LimitFill
import Percolator.LimitBook.FillAnswers

/-! # `FillOrders`: what the promise allows succeeds -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract Percolator Percolator.LimitBook

/-- The one number of a stored order that a fill multiplies by is at most `BPS_DEN`. -/
def SafeOrders (s : Audit.Orders) : Prop :=
  ∀ i < 8, (s i).kind = STOP ∨ (s i).kind = TAKE ∨ (s i).kind = TRAILING → (s i).param ≤ 10000

/-! ### No step of the arithmetic overflows -/

theorem mulDivE_total (a b : UInt64) (small : b ≤ 10000) : ∃ v, mulDivE a b 10000 = .ok v := by
  have low : b.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have whole := a.toNat_lt
  have : a.toNat * b.toNat / (10000 : UInt64).toNat < 2 ^ 64 := by
    have bound : a.toNat * b.toNat ≤ a.toNat * 10000 := Nat.mul_le_mul_left _ low
    change a.toNat * b.toNat / 10000 < 2 ^ 64
    omega
  unfold mulDivE
  rw [ite_eq_left ⟨by decide, this⟩]
  exact ⟨_, rfl⟩

theorem stepE_total (a b : UInt64) (small : b ≤ 10000) : ∃ v, stepE a b = .ok v := by
  have low : b.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp small
  have whole := a.toNat_lt
  have bound : a.toNat * b.toNat ≤ a.toNat * 10000 := Nat.mul_le_mul_left _ low
  have : (a.toNat * b.toNat + 9999) / 10000 < 2 ^ 64 := by omega
  unfold stepE
  rw [ite_eq_left this]
  exact ⟨_, rfl⟩

theorem priceE_total (now : UInt64) (r : Order) (o : Offer) (band : o.band ≤ 10000)
    (safe : r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING → r.param ≤ 10000) :
    ∃ v, priceE now r o = .ok v := by
  obtain ⟨widest, w⟩ := mulDivE_total o.mark o.band band
  unfold priceE
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · next kind =>
    have kinds : r.kind = STOP ∨ r.kind = TAKE := by simpa only [Bool.or_eq_true, beq_iff_eq] using kind
    obtain ⟨asked, m⟩ := mulDivE_total o.mark r.param (safe (kinds.imp_right .inl))
    split
    · split
      · exact ⟨_, rfl⟩
      · rw [w, m]; exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rw [w, m]; exact ⟨_, rfl⟩
  split
  · next kind =>
    obtain ⟨step, m⟩ := stepE_total r.trigger r.param (safe (.inr (.inr (beq_iff_eq.mp kind))))
    split
    · exact ⟨_, rfl⟩
    · rw [m]; exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem gateE_total (now : UInt64) (r : Order) (o : Offer) (band : o.band ≤ 10000)
    (safe : r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING → r.param ≤ 10000) :
    ∃ v, gateE now r o = .ok v := by
  obtain ⟨widest, w⟩ := mulDivE_total o.mark o.band band
  obtain ⟨price, p⟩ := priceE_total now r o band safe
  unfold gateE
  simp only [p, w, Bind.bind, Except.bind, Pure.pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-! ### The eight slots -/

theorem tryOrder_total (now : UInt64) (o : Offer) (quoteAt : UInt64) (book : ByteArray) (i v : UInt64)
    (gate : gateE now (Order.readBytesAt book (orderAt i)) o = .ok v) :
    ∃ next, tryOrder now o quoteAt book i = .ok next ∧ (next = none ↔ v = 0) := by
  unfold tryOrder fill
  dsimp only
  simp only [gate, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases z : (v == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
    exact ⟨_, rfl, iff_of_false (fun c => by cases c) (beq_eq_false_iff_ne.mp z)⟩
  · simp only [↓reduceIte, Option.map_none]
    exact ⟨_, rfl, iff_of_true rfl (beq_iff_eq.mp z)⟩

/-- If no slot fails and one of them answers, the search answers. -/
theorem find_ok {σ : Type} (f : Nat → Except UInt64 (Option σ)) (err : UInt64) : ∀ l : List Nat,
    (∀ i ∈ l, ∃ r, f i = .ok r) → (∃ i ∈ l, ∃ x, f i = .ok (some x)) → ∃ x, StepLoop.find f err l = .ok x
  | [], _, ⟨_, m, _⟩ => nomatch m
  | a :: l, all, ⟨i, m, x, hit⟩ => by
    obtain ⟨r, first⟩ := all a List.mem_cons_self
    unfold StepLoop.find
    rw [first]
    cases r with
    | some y => exact ⟨y, rfl⟩
    | none =>
      refine find_ok f err l (fun k km => all k (List.mem_cons_of_mem _ km)) ⟨i, ?_, x, hit⟩
      refine (List.mem_cons.mp m).resolve_left fun same => ?_
      subst same
      rw [first] at hit
      cases hit

/-- Offer `j` succeeds on a book where the promise lets it be answered. -/
theorem answer_total (now : UInt64) (ix book : ByteArray) (j : Nat) (s : Audit.Orders)
    (agree : ∀ n < 8, (Audit.view book).order n = s n) (safe : SafeOrders s)
    (band : (Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)).band ≤ 10000) (a : Quote) (mid : Audit.Orders)
    (allowed : Audit.Answer now s (Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)) a mid) :
    ∃ new, answer now ix j book = .ok new := by
  unfold answer
  dsimp only
  generalize Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j) = o at band allowed ⊢
  obtain ⟨mode, most, mark, i, small, eligible, -, -, -, -⟩ := allowed
  have good : isOffer o = true := by
    unfold isOffer
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, or_assoc]
    exact ⟨⟨mode, most⟩, mark⟩
  simp only [good, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have read : ∀ n < 8, Order.readBytesAt book (orderAt (UInt64.ofNat n)) = s n := fun n hn => agree n hn
  have slot : ∀ n < 8, ∃ v next, gateE now (s n) o = .ok v ∧
      tryOrder now o (16 + 16 * UInt64.ofNat j) book (UInt64.ofNat n) = .ok next ∧ (next = none ↔ v = 0) := by
    intro n hn
    obtain ⟨v, gate⟩ := gateE_total now (s n) o band (safe n hn)
    obtain ⟨next, tried, none_⟩ := tryOrder_total now o (16 + 16 * UInt64.ofNat j) book (UInt64.ofNat n) v
      (by rw [read n hn]; exact gate)
    exact ⟨v, next, gate, tried, none_⟩
  refine find_ok _ _ _ (fun n hn => ?_) ⟨i, List.mem_range.mpr small, ?_⟩
  · obtain ⟨-, next, -, tried, -⟩ := slot n (List.mem_range.mp hn)
    exact ⟨next, tried⟩
  · obtain ⟨v, next, gate, tried, none_⟩ := slot i small
    have nonzero := ((gate_iff gate most _).mp eligible).2
    cases next with
    | none => exact absurd (none_.mp rfl) nonzero
    | some x => exact ⟨x, tried⟩

/-! ### The promise names one answer -/

theorem answer_one (now : UInt64) (s : Audit.Orders) (o : Offer) (safe : SafeOrders s) (band : o.band ≤ 10000)
    (a b : Quote) (s₁ s₂ : Audit.Orders) (one : Audit.Answer now s o a s₁) (two : Audit.Answer now s o b s₂) :
    a = b ∧ s₁ = s₂ := by
  obtain ⟨-, most, -, i, small, eligible, first, qty, -, after⟩ := one
  obtain ⟨-, -, -, k, small', eligible', first', qty', -, after'⟩ := two
  have same : i = k := by
    rcases Nat.lt_trichotomy i k with less | same | more
    · exact absurd eligible (first' i less _)
    · exact same
    · exact absurd eligible' (first k more _)
  subst same
  obtain ⟨v, gate⟩ := gateE_total now (s i) o band (safe i small)
  have price : a.price = b.price := UInt64.toNat_inj.mp
    (((gate_iff gate most _).mp eligible).1.symm.trans ((gate_iff gate most _).mp eligible').1)
  have both : a = b := by
    have quantity : a.qty = b.qty := qty.trans qty'.symm
    cases a; cases b
    simp only [Quote.mk.injEq]
    exact ⟨price, quantity⟩
  subst both
  exact ⟨rfl, after.trans after'.symm⟩

/-- A fill changes no order's kind or parameter. -/
theorem filled_safe (now : UInt64) (s : Audit.Orders) (i : Nat) (q : UInt64) (safe : SafeOrders s) (_small : i < 8) :
    SafeOrders (Audit.filled now s i q) := by
  have kept : ∀ n, ((Audit.filled now s i q) n).kind = (s n).kind ∧
      ((Audit.filled now s i q) n).param = (s n).param := by
    intro n
    unfold Audit.filled Audit.set
    dsimp only
    repeat' split
    all_goals (by_cases at_i : n = i <;> by_cases at_j : n = (s i).link.toNat <;> simp_all)
  intro n hn kinds
  rw [(kept n).1] at kinds
  rw [(kept n).2]
  exact safe n hn kinds

/-! ### All offers -/

theorem fold_total (now : UInt64) (ix : ByteArray) : ∀ (count start : Nat) (book : ByteArray),
    start + count ≤ 8 → book.size = 896 → ∀ s : Audit.Orders, (∀ n < 8, (Audit.view book).order n = s n) →
    SafeOrders s →
    (∀ j ∈ List.range' start count, (Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)).band ≤ 10000) →
    ∀ (answers : List Quote) (s' : Audit.Orders), Audit.Answers now s
        ((List.range' start count).map fun j => Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)) answers s' →
    ∃ new, (List.range' start count).foldlM (fun t j => answer now ix j t) book = .ok new := by
  intro count
  induction count with
  | zero => exact fun _ book _ _ _ _ _ _ _ _ _ => ⟨book, rfl⟩
  | succ count ih =>
    intro start book inside size s agree safe band answers s' promised
    rw [List.range'_succ, List.map_cons] at promised
    cases answers with
    | nil => exact promised.elim
    | cons a rest =>
    obtain ⟨mid, one, more⟩ := promised
    have here := band start (by rw [List.range'_succ]; exact List.mem_cons_self)
    obtain ⟨next, ran⟩ := answer_total now ix book start s agree safe here a mid one
    obtain ⟨a', s1, first, nextSize, orders, -⟩ := answer_sound now ix book next start (by omega) size s agree ran
    obtain ⟨-, rfl⟩ := answer_one now s _ safe here a' a s1 mid first one
    have safeMid : SafeOrders s1 := by
      obtain ⟨-, -, -, i, small, -, -, -, -, rfl⟩ := one
      exact filled_safe now s i _ safe small
    obtain ⟨new, all⟩ := ih (start + 1) next (by omega) nextSize s1 orders safeMid
      (fun j hj => band j (by rw [List.range'_succ]; exact List.mem_cons_of_mem _ hj)) rest s' more
    exact ⟨new, by rw [List.range'_succ, List.foldlM_cons, ran]; exact all⟩

/-! ### The call -/

/-- What the promise allows succeeds, on a book whose stored orders are safe and at bands of at most `BPS_DEN`. -/
theorem fill_allowed_ok (d : Audit.Fill) (al : d.Allowed)
    (safe : SafeOrders (Audit.view d.book.old.data).order) (band : ∀ o ∈ d.offers, o.band ≤ 10000) : d.ok := by
  obtain ⟨count, distinct, long, inside, one, most, writes, ⟨live, owned, size, tagged⟩,
    ⟨⟨lamports, owner, pflSize, pflTag⟩, dex, ownerIs, names, key1, callerIs⟩, answers, s', promised⟩ := al
  change (d.c.acctOrEmpty (d.key 0)).data.size = 896 at size
  have ixSmall : d.ix.size < 2 ^ 64 := by have := d.fits.2.2; omega
  have countIs : (countOf d.ix).toNat = d.count := UInt8.toNat_toUInt64 _
  have unique : ((d.metas.take 3).map TxAccMeta.key).Nodup := by
    rw [List.take_of_length_le (Nat.le_of_eq count)]
    exact distinct
  have specs := (fill_specs d).mpr ⟨⟨writes, live, owned, size, tagged⟩, pflSize, pflTag⟩
  have read : fillHandler.read.eval d.inputs = .ok (batchOf d.ix) :=
    (fill_read d.inputs (batchOf d.ix)).mpr
      ⟨(count_ok d.ix ixSmall).mpr (by rw [countIs]; exact ⟨⟨one, most⟩, inside⟩),
        ⟨lamports, owner, dex, ownerIs, names⟩,
        (fromPercolator_eval d.inputs (data_small d 1)).mpr ⟨key1, callerIs⟩, rfl⟩
  obtain ⟨-, -, orders, -⟩ := start_view _ size tagged d.seq
  have bands : ∀ j ∈ List.range' 0 d.count, (Offer.readBytesAt d.ix (32 + 48 * UInt64.ofNat j)).band ≤ 10000 := by
    intro j member
    exact band _ (by rw [offers_range]; exact List.mem_map.mpr ⟨j, member, rfl⟩)
  rw [offers_range] at promised
  obtain ⟨last, folded⟩ := fold_total d.now d.ix d.count 0 _ (by omega)
    (by rw [DslLifecycle.applyWordsBytes_size, size]) (Audit.view (d.c.acctOrEmpty (d.key 0)).data).order orders
    safe bands answers s' promised
  have result : (fillLoop (0 : Fin 3) Batch.now Batch.count).result (batchOf d.ix) d.ix
      (StepHandler.startTable (fun _ => fillHandler) (fillLoop (0 : Fin 3) Batch.now Batch.count) d.inputs
        (batchOf d.ix)
        d.c.slot (batchOf d.ix)) = .ok last := by
    change (List.range (countOf d.ix).toNat).foldlM (fun t j => answer d.now d.ix j t)
      (DslLifecycle.applyWordsBytes (d.c.acctOrEmpty (d.key 0)).data (Head.set [.header 0, .seq d.seq]).words) =
        .ok last
    rw [countIs, List.range_eq_range']
    exact folded
  obtain ⟨post, run, -⟩ := StepHandler.works_run (fun _ => fillHandler) (fillLoop (0 : Fin 3) Batch.now Batch.count)
    (fun _ => fill_safe) (fun _ => fill_bounded) (refines (0 : Fin 3) Batch.now Batch.count) fill_checked d.c
    d.metas d.sg d.ix
    d.pid PErr.aliasedAccounts d.cpi d.linked d.returns d.fits d.enough unique long (batchOf d.ix) (batchOf d.ix) last
    specs (fun p listed => nomatch listed) read rfl result
  refine ⟨post, ?_⟩
  have routed : entry ACC_MEM_LO d.start = CheckedDispatch.exactly 3
      (Handler.entry fillSteps getClockSlot PErr.aliasedAccounts) Err.invalidArgument ACC_MEM_LO d.start :=
    (congrFun (congrFun table ACC_MEM_LO) d.start).trans
      (Handler.dispatchRows_run d.fits d.opcode.1 (by rw [d.opcode.2]; exact fill_row) Proofs.unique)
  have three : d.metas.length = 3 := count
  rw [routed, CheckedDispatch.exactly_run (st := d.start) d.fits rfl (by decide), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  exact run

end Percolator.LimitBook.Proofs
