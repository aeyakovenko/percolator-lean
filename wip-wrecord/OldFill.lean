import Percolator.Matchers.Audit.LimitBook

/-!
The fill sentences of the Limit order book on `main`, from the quote's sentences.

`main`'s handler `Fill` answered offers; the request of v8 asks rows, and the handler is `Quoting`. The one premise is
`Effects`. What `main` promised of each offer is `Leg` below: the order that answered could (`CanAnswer`), it gave the
smaller of what was asked and what it may give, and the book changed by `filled`, which is unchanged. From that follow
the facts over the whole call: what each order loses, one TWAP slice per call, "all or nothing" once, and that a
stop, take-profit or trailing order had been triggered.

What is NOT the same, read by comparing `main`'s `Eligible` and `Answer` with `CanAnswer` and `Answer`:

* the request has no mode: "only reduce" is now "the maker's position is on the other side", and such an order gives at
  most that position;
* the request has no taker limit: Core has to refuse a worse price (premise `core` of `bounds`);
* the exemption from the band for a close with a taker limit is gone: every price is within the band;
* "not in a ramp" reads "no old price and no side cut";
* the order that answers is the one with the best price, the lowest slot at equal prices, not the first that can.

`main`'s `FillWorks` and `SomeFill` are `QuoteWorks` and `SomeQuote`, about the new rows.
-/

set_option autoImplicit false

namespace OldFill
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

/-! ### What one fill does to each slot -/

def cut (s : Orders) (i : Nat) (q : UInt64) (m : Nat) : UInt64 :=
  let r := s i
  if m = r.link.toNat ∧ r.link.toNat < 8 ∧ r.link.toNat ≠ i ∧ (s m).active ≠ 0 ∧ (s m).market = r.market then
    min q (s m).remaining else 0

structure Slot (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) (m : Nat) (o n : Order) : Prop where
  kind : n.kind = o.kind
  buys : n.buys = o.buys
  market : n.market = o.market
  limit : n.limit = o.limit
  trigger : n.trigger = o.trigger
  expiry : n.expiry = o.expiry
  param : n.param = o.param
  link : n.link = o.link ∨ n.link = NONE
  remaining : n.remaining = if m = i then o.remaining - q else o.remaining - cut s i q m
  active : n.active = o.active ∨ n.active = 0
  empties : (m = i ∨ cut s i q m ≠ 0) → n.remaining = 0 → n.active = 0
  flags : n.flags = o.flags ∨ (m = i ∧ n.flags = o.flags ||| FIRED)
  latch : m = i → n.remaining ≠ 0 → (o.kind = STOP ∨ o.kind = TAKE ∨ o.kind = TRAILING) → n.flags = o.flags ||| FIRED
  lastFill : n.lastFill = if m = i ∧ o.kind = TWAP then now else o.lastFill

theorem u64_sub_zero (a : UInt64) : a - 0 = a := by
  apply UInt64.toNat_inj.mp; simp

def mine (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) : Order :=
  let r := s i
  let left := r.remaining - q
  { r with remaining := left,
           flags := if left ≠ 0 ∧ (r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) then r.flags ||| FIRED else r.flags,
           active := if left = 0 then 0 else r.active, link := if left = 0 then NONE else r.link,
           lastFill := if r.kind = TWAP then now else r.lastFill }

theorem filled_eq (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) :
    filled now s i q =
      let j := (s i).link.toNat
      let t := Audit.set s i (mine now s i q)
      if j < 8 ∧ j ≠ i ∧ (t j).active ≠ 0 ∧ (t j).market = (s i).market then
        if (t j).remaining - min q (t j).remaining = 0 then
          Audit.set (Audit.set t j { t j with remaining := 0, active := 0, link := NONE }) i
            { mine now s i q with link := NONE }
        else
          Audit.set t j
            { t j with remaining := (t j).remaining - min q (t j).remaining,
                       link := if (s i).remaining - q = 0 then NONE else (t j).link }
      else t := rfl

theorem filled_slot (now : UInt64) (s : Orders) (i : Nat) (q : UInt64) (m : Nat) :
    Slot now s i q m (s m) (filled now s i q m) := by
  have own : ∀ l : UInt8, l = (mine now s i q).link ∨ l = NONE →
      Slot now s i q i (s i) { mine now s i q with link := l } := by
    intro l hl
    have hc : cut s i q i = 0 := by
      unfold cut; dsimp only; rw [if_neg]; rintro ⟨h1, _, h3, _⟩; exact h3 h1.symm
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp [mine], ?_, ?_, ?_, ?_, by simp [mine]⟩
    · rcases hl with h | h
      · rw [h]; unfold mine; dsimp only; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Or.inr h
    · unfold mine; dsimp only; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro _ h; unfold mine at h ⊢; dsimp only at h ⊢; rw [if_pos h]
    · unfold mine; dsimp only; split
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl rfl
    · intro _ h k; unfold mine at h ⊢; dsimp only at h ⊢; rw [if_pos ⟨h, k⟩]
  have other : m ≠ i → cut s i q m = 0 → Slot now s i q m (s m) (s m) := by
    intro hm hc
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, by simp [hm, hc, u64_sub_zero], Or.inl rfl,
      fun h => (h.elim (absurd · hm) (absurd hc)), Or.inl rfl, fun h => absurd h hm, by simp [hm]⟩
  have cutNone : ¬((s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
      (s (s i).link.toNat).market = (s i).market) → cut s i q m = 0 := by
    intro h; unfold cut; dsimp only; rw [if_neg]; rintro ⟨rfl, a, b, c, d⟩; exact h ⟨a, b, c, d⟩
  have cutElse : m ≠ (s i).link.toNat → cut s i q m = 0 := by
    intro h; unfold cut; dsimp only; rw [if_neg]; rintro ⟨e, _⟩; exact h e
  rw [filled_eq]
  dsimp only
  by_cases hj : (s i).link.toNat = i
  · rw [if_neg (by rintro ⟨_, h, _⟩; exact h hj)]
    by_cases hm : m = i
    · subst hm; simp only [Audit.set, if_true]; exact own _ (Or.inl rfl)
    · simp only [Audit.set, if_neg hm]; exact other hm (cutNone (by rintro ⟨_, h, _⟩; exact h hj))
  have tj : Audit.set s i (mine now s i q) (s i).link.toNat = s (s i).link.toNat := by
    simp [Audit.set, hj]
  rw [tj]
  split
  · rename_i h
    have hcj : cut s i q (s i).link.toNat = min q (s (s i).link.toNat).remaining := by
      unfold cut; dsimp only; rw [if_pos ⟨rfl, h⟩]
    split
    · rename_i hrest
      by_cases hmi : m = i
      · subst hmi; simp only [Audit.set, if_true]; exact own _ (Or.inr rfl)
      by_cases hmj : m = (s i).link.toNat
      · subst hmj
        simp only [Audit.set, if_neg hmi, if_true]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, ?_, Or.inr rfl, fun _ _ => rfl, Or.inl rfl,
          fun h => absurd h hmi, by simp [hmi]⟩
        simp only [if_neg hmi, hcj]; exact hrest.symm
      · simp only [Audit.set, if_neg hmi, if_neg hmj]; exact other hmi (cutElse hmj)
    · rename_i hrest
      by_cases hmj : m = (s i).link.toNat
      · subst hmj
        simp only [Audit.set, if_true]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp only [if_neg hj, hcj], Or.inl rfl,
          fun _ z => absurd z hrest, Or.inl rfl, fun h => absurd h hj, by simp [hj]⟩
        dsimp only; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      by_cases hmi : m = i
      · subst hmi; simp only [Audit.set, if_neg hmj, if_true]; exact own _ (Or.inl rfl)
      · simp only [Audit.set, if_neg hmj, if_neg hmi]; exact other hmi (cutElse hmj)
  · rename_i h
    have hc := cutNone (fun a => h a)
    by_cases hm : m = i
    · subst hm; simp only [Audit.set, if_true]; exact own _ (Or.inl rfl)
    · simp only [Audit.set, if_neg hm]; exact other hm hc

/-! ### The run of a quote, one state per row -/

structure Leg (now : UInt64) (s : Orders) (o : MatcherRow) (a : Quote) (i : Nat) (s' : Orders) : Prop where
  side : o.takerBuys ≤ 1
  asked : 0 < o.qty
  mark : 0 < o.mark
  lt : i < 8
  eligible : CanAnswer now (s i) o a.price.toNat
  qty : a.qty = min o.qty (mostFor (s i) o)
  qty0 : a.qty ≠ 0
  next : s' = filled now s i a.qty

theorem run_of_answers (now : UInt64) (d0 : MatcherRow) (a0 : Quote) :
    ∀ (os : List MatcherRow) (s s' : Orders) (as : List Quote), Answers now s os as s' →
      as.length = os.length ∧ ∃ (S : Nat → Orders) (sl : Nat → Nat), S 0 = s ∧ S os.length = s' ∧
        ∀ j, j < os.length → Leg now (S j) (os.getD j d0) (as.getD j a0) (sl j) (S (j + 1)) := by
  intro os
  induction os with
  | nil =>
    intro s s' as h
    cases as with
    | nil =>
      refine ⟨rfl, fun _ => s, fun _ => 0, rfl, ?_, fun j hj => absurd hj (by simp)⟩
      exact (show s' = s from h).symm
    | cons a as => exact h.elim
  | cons o os ih =>
    intro s s' as h
    cases as with
    | nil => exact h.elim
    | cons a as =>
      obtain ⟨mid, hans, hrest⟩ := h
      obtain ⟨hm, hq, hk, i, hi, hel, _, hqty, hq0, hnext⟩ := hans
      obtain ⟨hlen, S, sl, h0, hend, hlegs⟩ := ih mid s' as hrest
      refine ⟨by simp [hlen], fun j => if j = 0 then s else S (j - 1), fun j => if j = 0 then i else sl (j - 1),
        rfl, by simpa using hend, ?_⟩
      intro j hj
      cases j with
      | zero => exact ⟨hm, hq, hk, hi, hel, hqty, hq0, by simp [h0, hnext]⟩
      | succ j => simpa using hlegs j (by simpa using hj)

/-! ### Facts over the whole run -/

theorem min_toNat (a b : UInt64) : (min a b).toNat = Nat.min a.toNat b.toNat := by
  show (if a ≤ b then a else b).toNat = if a.toNat ≤ b.toNat then a.toNat else b.toNat
  by_cases h : a ≤ b
  · rw [ite_eq_left h, ite_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun k => h (UInt64.le_iff_toNat_le.mpr k))]

theorem cap_le (r : Order) : cap r ≤ r.remaining := by
  unfold cap; split
  · rw [UInt64.le_iff_toNat_le, min_toNat]; exact Nat.min_le_right _ _
  · exact UInt64.le_refl _

theorem mostFor_le (r : Order) (o : MatcherRow) : mostFor r o ≤ r.remaining := by
  unfold mostFor; split
  · rw [UInt64.le_iff_toNat_le, min_toNat]
    exact Nat.le_trans (Nat.min_le_left _ _) (UInt64.le_iff_toNat_le.mp (cap_le _))
  · exact cap_le _

theorem Leg.qty_le {now s o a i s'} (h : Leg now s o a i s') : a.qty.toNat ≤ (s i).remaining.toNat := by
  rw [h.qty, min_toNat]
  exact Nat.le_trans (Nat.min_le_right _ _) (UInt64.le_iff_toNat_le.mp (mostFor_le _ _))

theorem Leg.qty_le_max {now s o a i s'} (h : Leg now s o a i s') : a.qty ≤ o.qty := by
  rw [h.qty, UInt64.le_iff_toNat_le, min_toNat]; exact Nat.min_le_left _ _

theorem cut_le_rem (s : Orders) (i : Nat) (q : UInt64) (m : Nat) : (cut s i q m).toNat ≤ (s m).remaining.toNat := by
  unfold cut; dsimp only; split
  · rw [min_toNat]; exact Nat.min_le_right _ _
  · simp

theorem cut_le_qty (s : Orders) (i : Nat) (q : UInt64) (m : Nat) : (cut s i q m).toNat ≤ q.toNat := by
  unfold cut; dsimp only; split
  · rw [min_toNat]; exact Nat.min_le_left _ _
  · simp

/-- What one leg takes off slot `m`, as a fill and as a cut of a partner. -/
def fillAt (a : Quote) (i m : Nat) : Nat := if m = i then a.qty.toNat else 0
def cutAt (s : Orders) (a : Quote) (i m : Nat) : Nat := if m = i then 0 else (cut s i a.qty m).toNat

theorem Leg.drop {now s o a i s'} (h : Leg now s o a i s') (m : Nat) :
    (s' m).remaining.toNat + fillAt a i m + cutAt s a i m = (s m).remaining.toNat := by
  have hs := (filled_slot now s i a.qty m).remaining
  rw [← h.next] at hs
  by_cases hm : m = i
  · subst hm
    simp only [if_true] at hs
    have hq := h.qty_le
    rw [hs, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hq)]
    simp [fillAt, cutAt]; omega
  · simp only [hm, if_false] at hs
    have hc := cut_le_rem s i a.qty m
    rw [hs, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc)]
    simp [fillAt, cutAt, hm]; omega

def total (f : Nat → Nat) (n : Nat) : Nat := ((List.range n).map f).sum

theorem total_succ (f : Nat → Nat) (n : Nat) : total f (n + 1) = total f n + f n := by
  simp [total, List.range_succ]

theorem foldl_total (f : Nat → Nat) (n : Nat) : (List.range n).foldl (fun acc i => acc + f i) 0 = total f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, total_succ, ← ih]; rfl

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ, ih]

theorem total_add (f g : Nat → Nat) (n : Nat) : total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total_succ, ih]; omega

theorem total_one (v : Nat) (i n : Nat) (h : i < n) : total (fun m => if m = i then v else 0) n = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases hin : i = n
    · subst hin
      have : total (fun m => if m = i then v else 0) i = 0 := by
        have hz : ∀ k, k ≤ i → total (fun m => if m = i then v else 0) k = 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih2 => intro hk; rw [total_succ, ih2 (by omega)]; simp; omega
        exact hz i (Nat.le_refl _)
      rw [this]; simp
    · rw [ih (by omega)]; simp [Ne.symm hin]

theorem total_cut (s : Orders) (a : Quote) (i : Nat) : total (cutAt s a i) 8 ≤ a.qty.toNat := by
  by_cases hj : (s i).link.toNat < 8
  · have : ∀ m, cutAt s a i m ≤ if m = (s i).link.toNat then a.qty.toNat else 0 := by
      intro m
      by_cases hm : m = (s i).link.toNat
      · simp only [hm, if_true]; unfold cutAt; split
        · exact Nat.zero_le _
        · exact cut_le_qty _ _ _ _
      · simp only [hm, ite_false]; unfold cutAt cut; split
        · exact Nat.le_refl _
        · dsimp only; split
          · rename_i h; exact absurd h.1 hm
          · exact Nat.le_refl _
    have hle : ∀ n, total (cutAt s a i) n ≤ total (fun m => if m = (s i).link.toNat then a.qty.toNat else 0) n := by
      intro n; induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => rw [total_succ, total_succ]; exact Nat.add_le_add ih (this n)
    exact Nat.le_trans (hle 8) (Nat.le_of_eq (total_one _ _ _ hj))
  · have hz : ∀ m, m < 8 → cutAt s a i m = 0 := by
      intro m hm
      unfold cutAt cut; split
      · rfl
      · dsimp only; split
        · rename_i h; exact absurd (h.1 ▸ hm) hj
        · rfl
    have : ∀ n, n ≤ 8 → total (cutAt s a i) n = 0 := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro h; rw [total_succ, ih (by omega), hz n (by omega)]
    rw [this 8 (Nat.le_refl _)]; omega

/-! ### Per-slot facts, from a run -/

section
variable (now : UInt64) (k : Nat) (os : Nat → MatcherRow) (as : Nat → Quote) (sl : Nat → Nat) (S : Nat → Orders)
variable (run : ∀ j, j < k → Leg now (S j) (os j) (as j) (sl j) (S (j + 1)))

/-- What stays true of each slot after `n` legs. -/
structure Keeps (n m : Nat) : Prop where
  kind : (S n m).kind = (S 0 m).kind
  buys : (S n m).buys = (S 0 m).buys
  market : (S n m).market = (S 0 m).market
  limit : (S n m).limit = (S 0 m).limit
  trigger : (S n m).trigger = (S 0 m).trigger
  expiry : (S n m).expiry = (S 0 m).expiry
  param : (S n m).param = (S 0 m).param
  link : (S n m).link = (S 0 m).link ∨ (S n m).link = NONE
  remaining : (S n m).remaining.toNat ≤ (S 0 m).remaining.toNat
  inactive : (S 0 m).active = 0 → (S n m).active = 0
  emptied : 0 < (S 0 m).remaining.toNat → (S n m).remaining = 0 → (S n m).active = 0
  fired : (S 0 m).flags &&& FIRED ≠ 0 → (S n m).flags &&& FIRED ≠ 0
  userFlags : ∀ b : UInt8, b &&& FIRED = 0 → (S n m).flags &&& b = (S 0 m).flags &&& b

theorem or_fired (f b : UInt8) (h : b &&& FIRED = 0) : (f ||| FIRED) &&& b = f &&& b := by
  have : ∀ f b : BitVec 8, b &&& 32#8 = 0#8 → (f ||| 32#8) &&& b = f &&& b := by
    intro f b h
    ext i hi
    have := congrArg (fun x => x.getLsbD i) h
    simp at this
    simp [BitVec.getLsbD_eq_getElem hi] at this ⊢
    cases hb : b[i] <;> simp_all
  apply UInt8.toBitVec_inj.mp
  simpa [FIRED] using this f.toBitVec b.toBitVec (by simpa [FIRED] using congrArg UInt8.toBitVec h)

theorem fired_or (f : UInt8) : (f ||| FIRED) &&& FIRED ≠ 0 := by
  have : ∀ f : BitVec 8, (f ||| 32#8) &&& 32#8 = 32#8 := by
    intro f; ext i hi; simp; intro h; simp [h]
  intro h
  have h2 := congrArg UInt8.toBitVec h
  simp [FIRED] at h2
  rw [this] at h2
  exact absurd h2 (by decide)

include run in
theorem keeps (m : Nat) : ∀ n, n ≤ k → Keeps S n m := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.le_refl _, id,
      fun h e => by rw [e] at h; exact absurd h (by decide), id, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    have p := ih (by omega)
    have l := run n (by omega)
    have f := filled_slot now (S n) (sl n) (as n).qty m
    rw [← l.next] at f
    have hrem : (S (n+1) m).remaining.toNat ≤ (S n m).remaining.toNat := by
      have := l.drop m; omega
    refine ⟨f.kind.trans p.kind, f.buys.trans p.buys, f.market.trans p.market, f.limit.trans p.limit,
      f.trigger.trans p.trigger, f.expiry.trans p.expiry, f.param.trans p.param, ?_,
      Nat.le_trans hrem p.remaining, ?_, ?_, ?_, ?_⟩
    · rcases f.link with e | e
      · rw [e]; exact p.link
      · exact Or.inr e
    · intro h
      rcases f.active with e | e
      · rw [e]; exact p.inactive h
      · exact e
    · intro h0 hz
      rcases f.active with e | e
      · by_cases hbefore : (S n m).remaining = 0
        · rw [e]; exact p.emptied h0 hbefore
        · refine f.empties ?_ hz
          by_cases hm : m = sl n
          · exact Or.inl hm
          · refine Or.inr fun hc => hbefore ?_
            have := f.remaining
            simp only [hm, if_false, hc, u64_sub_zero] at this
            rw [← this]; exact hz
      · exact e
    · intro h
      rcases f.flags with e | ⟨_, e⟩
      · rw [e]; exact p.fired h
      · rw [e]; exact fired_or _
    · intro b hb
      rcases f.flags with e | ⟨_, e⟩
      · rw [e]; exact p.userFlags b hb
      · rw [e, or_fired _ _ hb]; exact p.userFlags b hb

/-- Trigger latches and TWAP stamps after `n` legs. -/
structure Stamps (n m : Nat) : Prop where
  latched : (S n m).flags &&& FIRED ≠ 0 →
    (S 0 m).flags &&& FIRED ≠ 0 ∨ ∃ j, j < n ∧ sl j = m ∧ Triggered { S 0 m with flags := 0 } (os j).mark
  lastFill : (S n m).lastFill = (S 0 m).lastFill ∨
    ((S 0 m).kind = TWAP ∧ (S n m).lastFill = now ∧ ∃ j, j < n ∧ sl j = m)
  stamped : (∃ j, j < n ∧ sl j = m) → (S 0 m).kind = TWAP → (S n m).lastFill = now

/-- A leg of a stop, take-profit or trailing order found the order triggered. -/
theorem Leg.triggered {s o a i s'} (l : Leg now s o a i s')
    (kind : (s i).kind = STOP ∨ (s i).kind = TAKE ∨ (s i).kind = TRAILING) : Triggered (s i) o.mark := by
  have hp := l.eligible.2.2.2.2.2.2.2.2.1
  unfold Price at hp
  dsimp only at hp
  rcases kind with h | h | h
  · simp [h, STOP, LIMIT, TAKE] at hp; exact hp.1
  · simp [h, STOP, LIMIT, TAKE] at hp; exact hp.1
  · simp [h, STOP, LIMIT, TAKE, TRAILING] at hp; exact hp.2.2.1

include run in
theorem stamps (m : Nat) : ∀ n, n ≤ k → Stamps now os sl S n m := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Or.inl, Or.inl rfl, fun ⟨j, h, _⟩ => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    have p := ih (by omega)
    have q := keeps now k os as sl S run m n (by omega)
    have l := run n (by omega)
    have f := filled_slot now (S n) (sl n) (as n).qty m
    rw [← l.next] at f
    have old : (S n m).flags &&& FIRED ≠ 0 →
        (S 0 m).flags &&& FIRED ≠ 0 ∨ ∃ j, j < n + 1 ∧ sl j = m ∧ Triggered { S 0 m with flags := 0 } (os j).mark :=
      fun h => (p.latched h).imp id fun ⟨j, hj, a, b⟩ => ⟨j, by omega, a, b⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rcases f.flags with e | ⟨hm, e⟩
      · exact old (e ▸ h)
      · rcases f.link with _ | _ <;> (
          by_cases h0 : (S 0 m).flags &&& FIRED ≠ 0
          · exact Or.inl h0
          · by_cases hbefore : (S n m).flags &&& FIRED ≠ 0
            · exact old hbefore
            · by_cases kind : (S n m).kind = STOP ∨ (S n m).kind = TAKE ∨ (S n m).kind = TRAILING
              · refine Or.inr ⟨n, by omega, hm.symm, ?_⟩
                have t := Leg.triggered now l (hm ▸ kind)
                rw [← hm] at t
                unfold Triggered at t ⊢
                rcases t with t | t
                · exact absurd t hbefore
                · refine Or.inr ?_
                  simpa [q.kind, q.buys, q.trigger, q.param] using t
              · exfalso
                -- only a fill of such an order sets the latch
                have := l.next
                have flagsSame : (S (n+1) m).flags = (S n m).flags := by
                  rw [this, filled_eq]; dsimp only
                  have kind' : ¬((S n (sl n)).kind = STOP ∨ (S n (sl n)).kind = TAKE ∨ (S n (sl n)).kind = TRAILING) :=
                    hm ▸ kind
                  have same : (mine now (S n) (sl n) (as n).qty).flags = (S n (sl n)).flags := by
                    unfold mine; dsimp only; rw [if_neg (fun h => kind' h.2)]
                  subst hm
                  split
                  · rename_i hc
                    have hne' : sl n ≠ (S n (sl n)).link.toNat := Ne.symm hc.2.1
                    split <;> simp [Percolator.LimitBook.Audit.set, hne', same]
                  · simp [Percolator.LimitBook.Audit.set, same]
                rw [flagsSame] at h
                exact hbefore h)
    · rw [f.lastFill]
      split
      · rename_i hc
        exact Or.inr ⟨q.kind ▸ hc.2, rfl, n, by omega, hc.1.symm⟩
      · exact p.lastFill.imp id fun ⟨a, b, j, hj, e⟩ => ⟨a, b, j, by omega, e⟩
    · rintro ⟨j, hj, e⟩ ht
      rw [f.lastFill]
      split
      · rfl
      · rename_i hc
        have : j < n := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact h
          · subst h; exact absurd ⟨e.symm, q.kind.trans ht⟩ hc
        exact p.stamped ⟨j, this, e⟩ ht

include run in
/-- The conservation law over the eight slots. -/
theorem sums : ∀ n, n ≤ k →
    total (fun m => (S n m).remaining.toNat) 8 + total (fun j => (as j).qty.toNat) n +
      total (fun m => total (fun j => cutAt (S j) (as j) (sl j) m) n) 8 = total (fun m => (S 0 m).remaining.toNat) 8 ∧
    total (fun m => total (fun j => cutAt (S j) (as j) (sl j) m) n) 8 ≤ total (fun j => (as j).qty.toNat) n ∧
    total (fun m => total (fun j => fillAt (as j) (sl j) m) n) 8 = total (fun j => (as j).qty.toNat) n := by
  intro n
  induction n with
  | zero =>
    intro _
    have z : ∀ f : Nat → Nat, total f 0 = 0 := fun _ => rfl
    simp only [z, total_zero]
    exact ⟨by omega, Nat.le_refl _, trivial⟩
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have l := run n (by omega)
    have hfill : total (fun m => fillAt (as n) (sl n) m) 8 = (as n).qty.toNat := total_one _ _ _ l.lt
    have hcut : total (fun m => cutAt (S n) (as n) (sl n) m) 8 ≤ (as n).qty.toNat := total_cut (S n) (as n) (sl n)
    have hdrop : total (fun m => (S (n+1) m).remaining.toNat) 8 + total (fun m => fillAt (as n) (sl n) m) 8 +
        total (fun m => cutAt (S n) (as n) (sl n) m) 8 = total (fun m => (S n m).remaining.toNat) 8 := by
      rw [← total_add, ← total_add]
      exact congrArg (fun f => total f 8) (funext fun m => l.drop m)
    have e1 : (fun m => total (fun j => cutAt (S j) (as j) (sl j) m) (n+1)) =
        fun m => total (fun j => cutAt (S j) (as j) (sl j) m) n + cutAt (S n) (as n) (sl n) m := by
      funext m; rw [total_succ]
    have e2 : (fun m => total (fun j => fillAt (as j) (sl j) m) (n+1)) =
        fun m => total (fun j => fillAt (as j) (sl j) m) n + fillAt (as n) (sl n) m := by
      funext m; rw [total_succ]
    rw [e1, e2, total_add, total_add, total_succ (fun j => (as j).qty.toNat)]
    have hcut' : total (cutAt (S n) (as n) (sl n)) 8 ≤ (as n).qty.toNat := hcut
    have hfill' : total (fillAt (as n) (sl n)) 8 = (as n).qty.toNat := hfill
    have hdrop' : total (fun m => (S (n+1) m).remaining.toNat) 8 + total (fillAt (as n) (sl n)) 8 +
        total (cutAt (S n) (as n) (sl n)) 8 = total (fun m => (S n m).remaining.toNat) 8 := hdrop
    omega
end


/-! ### The sentence -/

/-- What `main` promised of a fill. `k` rows, `S j` the orders before row `j`, `sl j` the order that answered it. -/
theorem old_fill (ef : Effects) (d : Quoting) (ok : d.ok) :
    let q := (view d.book.new.data).quote
    ∃ (S : Nat → Orders) (sl : Nat → Nat), S 0 = (view d.book.old.data).order ∧
      (∀ m < 8, (view d.book.new.data).order m = S d.count m) ∧
      (∀ j, j < d.count → Leg d.c.slot (S j) (MatcherRequest.row d.ix j) (q j) (sl j) (S (j + 1))) ∧
      (∀ n, n ≤ d.count → ∀ m, Keeps S n m) ∧
      (∀ n, n ≤ d.count → ∀ m, Stamps d.c.slot (MatcherRequest.row d.ix) sl S n m) ∧
      total (fun m => (S d.count m).remaining.toNat) 8 + total (fun j => (q j).qty.toNat) d.count +
          total (fun m => total (fun j => cutAt (S j) (q j) (sl j) m) d.count) 8 =
        total (fun m => (S 0 m).remaining.toNat) 8 := by
  intro q
  obtain ⟨answers, s', run, _, _, orders, quotes, _⟩ := (ef.2.2.1 d ok).1
  obtain ⟨len, S, sl, h0, hend, legs⟩ :=
    run_of_answers d.c.slot (MatcherRequest.row d.ix 0) (q 0) _ _ _ _ run
  have count : d.rows.length = d.count := by simp [Quoting.rows]
  have row : ∀ j, j < d.count → d.rows.getD j (MatcherRequest.row d.ix 0) = MatcherRequest.row d.ix j := by
    intro j hj; simp [Quoting.rows, List.getD_eq_getElem?_getD, hj]
  have quote : ∀ j, j < d.count → answers.getD j (q 0) = q j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, quotes j hj]; rfl
  have legs' : ∀ j, j < d.count → Leg d.c.slot (S j) (MatcherRequest.row d.ix j) (q j) (sl j) (S (j + 1)) := by
    intro j hj
    have l := legs j (by omega)
    rwa [row j hj, quote j hj] at l
  refine ⟨S, sl, h0, fun m hm => ?_, legs', fun n hn m => keeps d.c.slot _ _ _ sl S legs' m n hn,
    fun n hn m => stamps d.c.slot _ _ _ sl S legs' m n hn,
    (sums d.c.slot _ _ _ sl S legs' _ (Nat.le_refl _)).1⟩
  rw [orders m hm, ← hend, count]

/-! ### The old per-row promise, with Core's check

The old matcher checked the taker's limit. The request has none: Core checks every quote against it (`GoodAnswer` of
Core's trade). `core` below is that check; everything else is the quote's `Effects`. -/

theorem marketPrice_bound (buys : Bool) (mark limit : UInt64) (slip p : Nat) (h : p = marketPrice buys mark limit slip)
    (hp : 0 < p) (hl : limit ≠ 0) : if buys then p ≤ limit.toNat else limit.toNat ≤ p := by
  unfold marketPrice at h
  dsimp only at h
  rw [ite_eq_right hl] at h
  cases buys
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    generalize (if slip < mark.toNat then mark.toNat - slip else 1) = raw at h
    split at h
    · rename_i c; subst h; exact c
    · split at h <;> omega
  · simp only [ite_true] at h ⊢
    split at h
    · rename_i c; subst h; exact c
    · split at h <;> omega

theorem makersPrice (now : UInt64) (r : Order) (mark band : UInt64) (p : Nat) (hp : 0 < p)
    (h : Price now r mark band p) (hl : r.limit ≠ 0) :
    if r.buys ≠ 0 then p ≤ r.limit.toNat else r.limit.toNat ≤ p := by
  have m : ∀ slip, p = marketPrice (decide (r.buys ≠ 0)) mark r.limit slip →
      if r.buys ≠ 0 then p ≤ r.limit.toNat else r.limit.toNat ≤ p := by
    intro slip e
    have := marketPrice_bound _ _ _ _ _ e hp hl
    by_cases b : r.buys = 0 <;> simp [b] at this ⊢ <;> exact this
  unfold Price at h
  dsimp only at h
  split at h
  · obtain ⟨_, e⟩ := h
    split at e
    · subst e
      split
      · have : min mark r.limit ≤ r.limit := by
          show (if mark ≤ r.limit then mark else r.limit) ≤ r.limit
          split
          · assumption
          · exact UInt64.le_refl _
        exact UInt64.le_iff_toNat_le.mp this
      · have : r.limit ≤ max mark r.limit := by
          show r.limit ≤ (if mark ≤ r.limit then r.limit else mark)
          split
          · exact UInt64.le_refl _
          · rename_i c
            exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.le_iff_toNat_le] at c; omega)
        exact UInt64.le_iff_toNat_le.mp this
    · subst e; split <;> exact Nat.le_refl _
  · split at h
    · exact m _ h.2
    · split at h
      · exact m _ h.2.2.2
      · exact m _ h.2.2.2

theorem price_kind (now : UInt64) (r : Order) (mark band : UInt64) (p : Nat) (h : Price now r mark band p) :
    r.kind = LIMIT ∨ r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING ∨ r.kind = TWAP := by
  unfold Price at h
  dsimp only at h
  split at h
  · exact Or.inl ‹_›
  split at h
  · rename_i c; exact c.elim (fun c => Or.inr (Or.inl c)) fun c => Or.inr (Or.inr (Or.inl c))
  split at h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ‹_›)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

/-- What the old fill promise said of each offer, about row `j`: `r` is the order as it was before the call. -/
structure Bound (now : UInt64) (old : Orders) (S : Nat → Orders) (sl : Nat → Nat) (rows : Nat → MatcherRow)
    (q : Nat → Quote) (limit : Nat → UInt64) (count j : Nat) : Prop where
  asked : 0 < (rows j).qty ∧ 0 < (rows j).mark
  price : 0 < (q j).price ∧ (q j).price ≤ MAX_PRICE
  qty : 0 < (q j).qty ∧ (q j).qty ≤ (rows j).qty
  takers : limit j ≠ 0 → ((rows j).takerBuys ≠ 0 → (q j).price ≤ limit j) ∧
    ((rows j).takerBuys = 0 → limit j ≤ (q j).price)
  order : sl j < 8 ∧ (old (sl j)).active ≠ 0 ∧ (old (sl j)).market = (rows j).marketId ∧
    ((old (sl j)).buys ≠ 0) ≠ ((rows j).takerBuys ≠ 0) ∧ (q j).qty ≤ (old (sl j)).remaining
  makers : (old (sl j)).limit ≠ 0 → ((old (sl j)).buys ≠ 0 → (q j).price ≤ (old (sl j)).limit) ∧
    ((old (sl j)).buys = 0 → (old (sl j)).limit ≤ (q j).price)
  latched : (old (sl j)).kind = STOP ∨ (old (sl j)).kind = TAKE ∨ (old (sl j)).kind = TRAILING →
    0 < (S count (sl j)).remaining → (S count (sl j)).flags &&& FIRED ≠ 0
  expiry : (old (sl j)).expiry = 0 ∨ now ≤ (old (sl j)).expiry
  band : ((q j).price.toNat - (rows j).mark.toNat) + ((rows j).mark.toNat - (q j).price.toNat) ≤
    bps (rows j).mark (rows j).bandBps
  reduce : (old (sl j)).flags &&& REDUCE_ONLY ≠ 0 → Closes (old (sl j)) (rows j)
  ramp : (old (sl j)).flags &&& NOT_IN_RAMP ≠ 0 → (rows j).oldPrice = 0 ∧ (rows j).cut = 0
  post : (old (sl j)).flags &&& POST_ONLY ≠ 0 → (old (sl j)).limit ≠ 0 ∧
    ((old (sl j)).buys ≠ 0 → (old (sl j)).limit ≤ (rows j).mark) ∧
    ((old (sl j)).buys = 0 → (rows j).mark ≤ (old (sl j)).limit)
  whole : (old (sl j)).flags &&& ALL_OR_NOTHING ≠ 0 →
    ((old (sl j)).kind ≠ TWAP → (S count (sl j)).remaining = 0 ∧ ∀ i, i < j → sl i ≠ sl j) ∧
    ((old (sl j)).kind = TWAP → (S count (sl j)).remaining = 0 ∨ (q j).qty = (old (sl j)).trigger)
  kind : (old (sl j)).kind = LIMIT ∨ (old (sl j)).kind = STOP ∨ (old (sl j)).kind = TAKE ∨
    (old (sl j)).kind = TRAILING ∨ (old (sl j)).kind = TWAP
  limitKind : (old (sl j)).kind = LIMIT → (old (sl j)).limit ≠ 0
  trigger : (old (sl j)).kind = STOP ∨ (old (sl j)).kind = TAKE ∨ (old (sl j)).kind = TRAILING →
    ((old (sl j)).kind = TRAILING → (old (sl j)).trigger ≠ 0 ∧ (old (sl j)).param ≠ 0) ∧
    ((old (sl j)).flags &&& FIRED ≠ 0 ∨
      ∃ i, i ≤ j ∧ sl i = sl j ∧ Triggered { old (sl j) with flags := 0 } (rows i).mark)
  twap : (old (sl j)).kind = TWAP → (old (sl j)).trigger ≠ 0 ∧ (q j).qty ≤ (old (sl j)).trigger ∧
    ((old (sl j)).lastFill = 0 ∨ (old (sl j)).lastFill.toNat + (old (sl j)).param.toNat ≤ now.toNat) ∧
    (0 < (old (sl j)).param → now ≠ 0 → ∀ i, i < j → sl i ≠ sl j)

theorem bounds (now : UInt64) (k : Nat) (rows : Nat → MatcherRow) (q : Nat → Quote) (limit : Nat → UInt64)
    (sl : Nat → Nat) (S : Nat → Orders)
    (run : ∀ j, j < k → Leg now (S j) (rows j) (q j) (sl j) (S (j + 1)))
    (core : ∀ j, j < k → limit j ≠ 0 →
      ((rows j).takerBuys ≠ 0 → (q j).price ≤ limit j) ∧ ((rows j).takerBuys = 0 → limit j ≤ (q j).price)) :
    ∀ j, j < k → Bound now (S 0) S sl rows q limit k j := by
  intro j hj
  have l := run j hj
  have keep : ∀ m n, n ≤ k → Keeps S n m := fun m => keeps now k rows q sl S run m
  have stamp : ∀ m n, n ≤ k → Stamps now rows sl S n m := fun m => stamps now k rows q sl S run m
  have kj := keep (sl j) j (by omega)
  obtain ⟨eact, emk, erem, eexp, eside, ered, eramp, epost, eprice, epos, emax, eband, eaon, etwap⟩ := l.eligible
  have activeS0 : (S 0 (sl j)).active ≠ 0 := fun h => eact (kj.inactive h)
  have qle : (q j).qty.toNat ≤ (S 0 (sl j)).remaining.toNat := Nat.le_trans l.qty_le kj.remaining
  have flagS : ∀ b : UInt8, b &&& FIRED = 0 → (S j (sl j)).flags &&& b = (S 0 (sl j)).flags &&& b := kj.userFlags
  have mono : ∀ n, j + 1 ≤ n → n ≤ k → (S n (sl j)).remaining.toNat ≤ (S (j+1) (sl j)).remaining.toNat := by
    intro n h
    induction h with
    | refl => intro _; exact Nat.le_refl _
    | @step n hn ih =>
      intro hn'
      have d := (run n (by omega)).drop (sl j)
      have := ih (by omega)
      show (S (n+1) (sl j)).remaining.toNat ≤ (S (j+1) (sl j)).remaining.toNat
      omega
  have emptyAfter : (q j).qty = (S j (sl j)).remaining → (S (j+1) (sl j)).remaining.toNat = 0 := by
    intro h
    have d := l.drop (sl j)
    simp only [fillAt, cutAt, if_true, h] at d
    omega
  have zeroAtEnd : (S (j+1) (sl j)).remaining.toNat = 0 → (S k (sl j)).remaining = 0 := by
    intro z
    have := mono k (by omega) (Nat.le_refl _)
    exact UInt64.toNat_inj.mp (by simp; omega)
  have buys0 : (S j (sl j)).buys = (S 0 (sl j)).buys := kj.buys
  have lim0 : (S j (sl j)).limit = (S 0 (sl j)).limit := kj.limit
  refine
    { asked := ⟨l.asked, l.mark⟩
      price := ⟨UInt64.lt_iff_toNat_lt.mpr (by simpa using epos), UInt64.le_iff_toNat_le.mpr emax⟩
      qty := ?_
      takers := core j hj
      order := ⟨l.lt, activeS0, by rw [← kj.market, emk], by rw [← buys0]; exact eside,
        UInt64.le_iff_toNat_le.mpr qle⟩
      makers := ?_
      latched := ?_
      expiry := ?_
      band := eband
      reduce := ?_
      ramp := fun h => eramp (by rw [flagS _ (by decide)]; exact h)
      post := ?_
      whole := ?_
      kind := by rw [← kj.kind]; exact price_kind _ _ _ _ _ eprice
      limitKind := ?_
      trigger := ?_
      twap := ?_ }
  · refine ⟨UInt64.lt_iff_toNat_lt.mpr ?_, l.qty_le_max⟩
    have : (q j).qty.toNat ≠ 0 := fun h => l.qty0 (UInt64.toNat_inj.mp (by simpa using h))
    simpa using Nat.pos_of_ne_zero this
  · intro h
    rw [← lim0] at h ⊢
    have := makersPrice _ _ _ _ _ epos eprice h
    rw [buys0] at this
    constructor
    · intro b
      rw [ite_eq_left b] at this
      exact UInt64.le_iff_toNat_le.mpr this
    · intro b
      rw [ite_eq_right (fun c => c b)] at this
      exact UInt64.le_iff_toNat_le.mpr this
  · intro kind rest
    have left : (S (j+1) (sl j)).remaining ≠ 0 := by
      intro z
      have := zeroAtEnd (by rw [z]; rfl)
      rw [this] at rest
      exact absurd rest (by decide)
    have f := filled_slot now (S j) (sl j) (q j).qty (sl j)
    rw [← l.next] at f
    have set_ := f.latch rfl left (by rw [kj.kind]; exact kind)
    have fired : (S (j+1) (sl j)).flags &&& FIRED ≠ 0 := by rw [set_]; exact fired_or _
    have : ∀ n, j + 1 ≤ n → n ≤ k → (S n (sl j)).flags &&& FIRED ≠ 0 := by
      intro n h
      induction h with
      | refl => intro _; exact fired
      | @step n hn ih =>
        intro hn'
        have f := filled_slot now (S n) (sl n) (q n).qty (sl j)
        rw [← (run n (by omega)).next] at f
        rcases f.flags with e | ⟨_, e⟩
        · rw [e]; exact ih (by omega)
        · rw [e]; exact fired_or _
    exact this k (by omega) (Nat.le_refl _)
  · rcases eexp with h | h
    · exact Or.inl (kj.expiry ▸ h)
    · exact Or.inr (kj.expiry ▸ h)
  · intro h
    have c := ered (by rw [flagS _ (by decide)]; exact h)
    unfold Closes at c ⊢
    rwa [buys0] at c
  · intro h
    obtain ⟨a, b⟩ := epost (by rw [flagS _ (by decide)]; exact h)
    rw [buys0, lim0] at b
    rw [lim0] at a
    refine ⟨a, fun c => ?_, fun c => ?_⟩
    · rwa [ite_eq_left c] at b
    · rwa [ite_eq_right (fun d => d c)] at b
  · intro h
    have fok : (S j (sl j)).flags &&& ALL_OR_NOTHING ≠ 0 := by rw [flagS _ (by decide)]; exact h
    obtain ⟨fits, most⟩ := eaon fok
    have w : (q j).qty = cap (S j (sl j)) := by
      rw [l.qty, most]
      apply UInt64.toNat_inj.mp
      rw [min_toNat]
      exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp fits)
    constructor
    · intro nt
      have nt' : (S j (sl j)).kind ≠ TWAP := by rw [kj.kind]; exact nt
      have c : cap (S j (sl j)) = (S j (sl j)).remaining := by unfold cap; rw [ite_eq_right nt']
      refine ⟨zeroAtEnd (emptyAfter (w.trans c)), fun i hi same => ?_⟩
      have l' := run i (by omega)
      have ki := keep (sl j) i (by omega)
      have fok' : (S i (sl i)).flags &&& ALL_OR_NOTHING ≠ 0 := by
        rw [same, ki.userFlags _ (by decide)]; exact h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, eaon', _⟩ := l'.eligible
      obtain ⟨fits', most'⟩ := eaon' fok'
      have nt'' : (S i (sl i)).kind ≠ TWAP := by rw [same, ki.kind]; exact nt
      have q' : (q i).qty = (S i (sl i)).remaining := by
        have c' : cap (S i (sl i)) = (S i (sl i)).remaining := by unfold cap; rw [ite_eq_right nt'']
        rw [l'.qty, most', c']
        rw [c'] at fits'
        apply UInt64.toNat_inj.mp
        rw [min_toNat]
        exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp fits')
      have z' : (S (i+1) (sl j)).remaining.toNat = 0 := by
        have d := l'.drop (sl i)
        simp only [fillAt, cutAt, ite_true, q'] at d
        rw [← same]; omega
      have : ∀ n, i + 1 ≤ n → n ≤ k → (S n (sl j)).remaining.toNat = 0 := by
        intro n h
        induction h with
        | refl => intro _; exact z'
        | @step n hn ih =>
          intro hn'
          have d := (run n (by omega)).drop (sl j)
          have := ih (by omega)
          show (S (n+1) (sl j)).remaining.toNat = 0
          omega
      exact erem (UInt64.toNat_inj.mp (by simpa using this j (by omega) (by omega)))
    · intro tw
      have tw' : (S j (sl j)).kind = TWAP := by rw [kj.kind]; exact tw
      have c : cap (S j (sl j)) = min (S j (sl j)).trigger (S j (sl j)).remaining := by
        unfold cap; rw [ite_eq_left tw']
      by_cases le : (S j (sl j)).trigger.toNat ≤ (S j (sl j)).remaining.toNat
      · right
        rw [w, c, ← kj.trigger]
        apply UInt64.toNat_inj.mp
        rw [min_toNat]; exact Nat.min_eq_left le
      · left
        refine zeroAtEnd (emptyAfter ?_)
        rw [w, c]; apply UInt64.toNat_inj.mp; rw [min_toNat]; exact Nat.min_eq_right (by omega)
  · intro t
    have t' : (S j (sl j)).kind = LIMIT := by rw [kj.kind]; exact t
    unfold Price at eprice
    dsimp only at eprice
    rw [ite_eq_left t'] at eprice
    rw [← lim0]; exact eprice.1
  · intro kind
    have kind' : (S j (sl j)).kind = STOP ∨ (S j (sl j)).kind = TAKE ∨ (S j (sl j)).kind = TRAILING := by
      rw [kj.kind]; exact kind
    refine ⟨fun t => ?_, ?_⟩
    · have t' : (S j (sl j)).kind = TRAILING := by rw [kj.kind]; exact t
      unfold Price at eprice
      dsimp only at eprice
      simp [t', TRAILING, LIMIT, STOP, TAKE] at eprice
      rw [← kj.trigger, ← kj.param]; exact ⟨eprice.1, eprice.2.1⟩
    · rcases Leg.triggered now l kind' with fired | now_
      · rcases (stamp (sl j) j (by omega)).latched fired with h | ⟨i, hi, a, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, a, b⟩
      · refine Or.inr ⟨j, Nat.le_refl _, rfl, Or.inr ?_⟩
        simpa [kj.kind, kj.buys, kj.trigger, kj.param] using now_
  · intro tw
    have tw' : (S j (sl j)).kind = TWAP := by rw [kj.kind]; exact tw
    have pt := eprice
    unfold Price at pt
    dsimp only at pt
    simp [tw', TWAP, LIMIT, STOP, TAKE, TRAILING] at pt
    obtain ⟨nz, ready, _⟩ := pt
    have st := stamp (sl j) j (by omega)
    have noEarlier : 0 < (S 0 (sl j)).param → now ≠ 0 → ∀ i, i < j → sl i ≠ sl j := by
      intro hp hnow i hi same
      have stamped := st.stamped ⟨i, hi, same⟩ tw
      rw [stamped, kj.param] at ready
      rcases ready with z | le
      · exact hnow z
      · have := UInt64.lt_iff_toNat_lt.mp hp
        simp at this; omega
    refine ⟨by rw [← kj.trigger]; exact nz, ?_, ?_, noEarlier⟩
    · have most : mostFor (S j (sl j)) (rows j) ≤ (S j (sl j)).trigger := by
        have c : cap (S j (sl j)) ≤ (S j (sl j)).trigger := by
          unfold cap; rw [ite_eq_left tw', UInt64.le_iff_toNat_le, min_toNat]; exact Nat.min_le_left _ _
        unfold mostFor; split
        · rw [UInt64.le_iff_toNat_le, min_toNat]
          exact Nat.le_trans (Nat.min_le_left _ _) (UInt64.le_iff_toNat_le.mp c)
        · exact c
      have : (q j).qty ≤ (S j (sl j)).trigger := by
        rw [l.qty, UInt64.le_iff_toNat_le, min_toNat]
        exact Nat.le_trans (Nat.min_le_right _ _) (UInt64.le_iff_toNat_le.mp most)
      exact kj.trigger ▸ this
    · rcases st.lastFill with h | ⟨_, h, i, hi, same⟩
      · rwa [h, kj.param] at ready
      · rw [h, kj.param] at ready
        -- an earlier row used this order in this call, so there is no interval
        have zp : (S 0 (sl j)).param = 0 ∨ now = 0 := by
          by_cases hp : (S 0 (sl j)).param = 0
          · exact Or.inl hp
          · by_cases hn : now = 0
            · exact Or.inr hn
            · refine absurd same (noEarlier (UInt64.lt_iff_toNat_lt.mpr ?_) hn i hi)
              have : (S 0 (sl j)).param.toNat ≠ 0 := fun h => hp (UInt64.toNat_inj.mp (by simpa using h))
              simpa using Nat.pos_of_ne_zero this
        have first : ∀ n, n ≤ j → (∃ i, i < n ∧ sl i = sl j) → (S 0 (sl j)).lastFill = 0 ∨
            (S 0 (sl j)).lastFill.toNat + (S 0 (sl j)).param.toNat ≤ now.toNat := by
          intro n
          induction n with
          | zero => intro _ ⟨i, hi, _⟩; omega
          | succ n ih =>
            intro hn ⟨i, hi, same⟩
            by_cases earlier : ∃ i, i < n ∧ sl i = sl j
            · exact ih (by omega) earlier
            have here : sl n = sl j := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
              · exact absurd ⟨i, h, same⟩ earlier
              · exact h ▸ same
            have before : (S n (sl j)).lastFill = (S 0 (sl j)).lastFill := by
              rcases (stamp (sl j) n (by omega)).lastFill with h | ⟨_, _, h⟩
              · exact h
              · exact absurd h earlier
            have kn := keep (sl j) n (by omega)
            obtain ⟨_, _, _, _, _, _, _, _, pn, _⟩ := (run n (by omega)).eligible
            have tn : (S n (sl n)).kind = TWAP := by rw [here, kn.kind]; exact tw
            unfold Price at pn
            dsimp only at pn
            simp [tn, TWAP, LIMIT, STOP, TAKE, TRAILING] at pn
            obtain ⟨_, ready', _⟩ := pn
            rw [here, before, kn.param] at ready'
            exact ready'
        exact first j (Nat.le_refl _) ⟨i, hi, same⟩

#print axioms bounds
#print axioms old_fill

end OldFill
