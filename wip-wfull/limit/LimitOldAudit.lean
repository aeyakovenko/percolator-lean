import Percolator.Matchers.Audit.LimitBook
import Percolator.Matchers.Audit.LimitMatcher

/-!
The six promises of the old Limit matcher, from the sentences that landed (`Audit/LimitBook.lean`), all but `paused`.
`*_from` at the end take only `OnlyIf` and `Effects`; `old_rejects` takes `OnlyIf` and `OnlySixCalls`.

To check, on a tree with main (439f81a6): restore from `48694c17~1` `Percolator/LimitMatcher.lean`,
`Percolator/Matchers/{Impl/LimitMatcherBase,Impl/LimitMatcherDsl,Impl/Common,Audit/Common,Audit/LimitMatcher}.lean`,
`lake build Percolator.Matchers.Audit.LimitMatcher Percolator.Matchers.Audit.LimitBook`, then `lake env lean` this file.
-/

set_option autoImplicit false
namespace LimitDerive
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit Percolator.Matchers.Audit Percolator.Matchers.Impl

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
      let t := Percolator.LimitBook.Audit.set s i (mine now s i q)
      if j < 8 ∧ j ≠ i ∧ (t j).active ≠ 0 ∧ (t j).market = (s i).market then
        if (t j).remaining - min q (t j).remaining = 0 then
          Percolator.LimitBook.Audit.set (Percolator.LimitBook.Audit.set t j { t j with remaining := 0, active := 0, link := NONE }) i
            { mine now s i q with link := NONE }
        else
          Percolator.LimitBook.Audit.set t j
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
    · subst hm; simp only [Percolator.LimitBook.Audit.set, if_true]; exact own _ (Or.inl rfl)
    · simp only [Percolator.LimitBook.Audit.set, if_neg hm]; exact other hm (cutNone (by rintro ⟨_, h, _⟩; exact h hj))
  have tj : Percolator.LimitBook.Audit.set s i (mine now s i q) (s i).link.toNat = s (s i).link.toNat := by
    simp [Percolator.LimitBook.Audit.set, hj]
  rw [tj]
  split
  · rename_i h
    have hcj : cut s i q (s i).link.toNat = min q (s (s i).link.toNat).remaining := by
      unfold cut; dsimp only; rw [if_pos ⟨rfl, h⟩]
    split
    · rename_i hrest
      by_cases hmi : m = i
      · subst hmi; simp only [Percolator.LimitBook.Audit.set, if_true]; exact own _ (Or.inr rfl)
      by_cases hmj : m = (s i).link.toNat
      · subst hmj
        simp only [Percolator.LimitBook.Audit.set, if_neg hmi, if_true]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, ?_, Or.inr rfl, fun _ _ => rfl, Or.inl rfl,
          fun h => absurd h hmi, by simp [hmi]⟩
        simp only [if_neg hmi, hcj]; exact hrest.symm
      · simp only [Percolator.LimitBook.Audit.set, if_neg hmi, if_neg hmj]; exact other hmi (cutElse hmj)
    · rename_i hrest
      by_cases hmj : m = (s i).link.toNat
      · subst hmj
        simp only [Percolator.LimitBook.Audit.set, if_true]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by simp only [if_neg hj, hcj], Or.inl rfl,
          fun _ z => absurd z hrest, Or.inl rfl, fun h => absurd h hj, by simp [hj]⟩
        dsimp only; split
        · exact Or.inr rfl
        · exact Or.inl rfl
      by_cases hmi : m = i
      · subst hmi; simp only [Percolator.LimitBook.Audit.set, if_neg hmj, if_true]; exact own _ (Or.inl rfl)
      · simp only [Percolator.LimitBook.Audit.set, if_neg hmj, if_neg hmi]; exact other hmi (cutElse hmj)
  · rename_i h
    have hc := cutNone (fun a => h a)
    by_cases hm : m = i
    · subst hm; simp only [Percolator.LimitBook.Audit.set, if_true]; exact own _ (Or.inl rfl)
    · simp only [Percolator.LimitBook.Audit.set, if_neg hm]; exact other hm hc

/-! ### The run of a fill, one state per offer -/

structure Leg (now : UInt64) (s : Orders) (o : Offer) (a : Quote) (i : Nat) (s' : Orders) : Prop where
  mode : o.mode = 0 ∨ o.mode = 1 ∨ o.mode = 4
  maxQty : 0 < o.maxQty
  mark : 0 < o.mark
  lt : i < 8
  eligible : Eligible now (s i) o a.price.toNat
  qty : a.qty = min o.maxQty (cap (s i))
  qty0 : a.qty ≠ 0
  next : s' = filled now s i a.qty

theorem run_of_answers (now : UInt64) (d0 : Offer) (a0 : Quote) :
    ∀ (os : List Offer) (s s' : Orders) (as : List Quote), Answers now s os as s' →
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

theorem Leg.qty_le {now s o a i s'} (h : Leg now s o a i s') : a.qty.toNat ≤ (s i).remaining.toNat := by
  rw [h.qty, min_toNat]
  exact Nat.le_trans (Nat.min_le_right _ _) (UInt64.le_iff_toNat_le.mp (cap_le _))

theorem Leg.qty_le_max {now s o a i s'} (h : Leg now s o a i s') : a.qty ≤ o.maxQty := by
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

/-! ### The old per-slot facts, from a run -/

section
variable (now : UInt64) (k : Nat) (os : Nat → Offer) (as : Nat → Quote) (sl : Nat → Nat) (S : Nat → Orders)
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
/-- The old conservation law over the eight slots. -/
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

/-! ### The old byte readers are the records -/

theorem at8 (m : Nat) (h : m < 8) : (UInt64.ofNat m).toNat = m := by
  rw [UInt64.toNat_ofNat']; omega

theorem order_eq (data : ByteArray) (m : Nat) (h : m < 8) :
    let o := (view data).order m
    let r := readOrderSlot data m
    r.active = o.active ∧ r.orderType = o.kind ∧ r.makerIsBuy = o.buys ∧ r.flags = o.flags ∧ r.ocoLink = o.link ∧
    r.marketId = o.market ∧ r.limitPrice = o.limit ∧ r.triggerPrice = o.trigger ∧ r.remainingQty = o.remaining ∧
    r.expirySlot = o.expiry ∧ r.paramA = o.param ∧ r.lastFillSlot = o.lastFill := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quote_eq (data : ByteArray) (j : Nat) (h : j < 8) :
    readQuotePrice data j = ((view data).quote j).price ∧ readQuoteQty data j = ((view data).quote j).qty := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

def offerAt (ix : ByteArray) (j : Nat) : Offer := Offer.readBytesAt ix (32 + 48 * UInt64.ofNat j)

theorem offer_eq (ix : ByteArray) (j : Nat) (h : j < 8) :
    let o := offerAt ix j
    let b := 32 + j * 48
    o.mode = byteArrayRead ix b ∧ o.takerLong = byteArrayRead ix (b + 1) ∧ o.market_ = byteArrayRead ix (b + 2) ∧
    o.market = byteArrayReadU64 ix (b + 8) ∧ o.maxQty = byteArrayReadU64 ix (b + 16) ∧
    o.takerLimit = byteArrayReadU64 ix (b + 24) ∧ o.mark = byteArrayReadU64 ix (b + 32) ∧
    o.band = byteArrayReadU64 ix (b + 40) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mode_of (ix : ByteArray) (j : Nat) (h : j < 8) : (offerAt ix j).mode = byteArrayRead ix (32 + j * 48) :=
  (offer_eq ix j h).1

theorem price_kind (now : UInt64) (r : Order) (o : Offer) (p : Nat) (h : Price now r o p) : r.kind ≤ Percolator.LimitMatcher.OrdType.twap := by
  unfold Price at h
  dsimp only at h
  split at h
  · rename_i c; rw [c]; decide
  · split at h
    · rename_i c; rcases c with c | c <;> rw [c] <;> decide
    · split at h
      · rename_i c; rw [c]; decide
      · rw [h.1]; decide

/-! ### The old fill promise, from the new one -/

theorem ready_of (now last par : UInt64) (h : last = 0 ∨ last.toNat + par.toNat ≤ now.toNat) :
    Percolator.LimitMatcher.twapReadyU64 now last par = true := by
  unfold Percolator.LimitMatcher.twapReadyU64
  rcases h with h | h
  · simp [h]
  · have c : last ≤ now := UInt64.le_iff_toNat_le.mpr (by omega)
    have : par ≤ now - last := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ c]; omega)
    simp [c, this]

theorem oldTriggered (r : Order) (s0 : Orders) (m : Nat) (data : ByteArray) (hm : m < 8)
    (eq : r = (view data).order m) (kind : r.kind = STOP ∨ r.kind = TAKE ∨ r.kind = TRAILING) (mark : UInt64)
    (t : Triggered { r with flags := 0 } mark) : orderTriggerFired (readOrderSlot data m) mark := by
  obtain ⟨_, a2, a3, _, _, _, _, a8, _, _, a11, _⟩ := order_eq data m hm
  unfold orderTriggerFired
  rw [a2, a3, a8, a11, ← eq]
  unfold Triggered at t
  have z : ¬({ r with flags := 0 } : Order).flags &&& FIRED ≠ 0 := by
    show ¬((0 : UInt8) &&& FIRED ≠ 0); decide
  have t := t.resolve_left z
  dsimp only at t
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have k' : r.kind = STOP := k
    rw [ite_eq_left k'] at t
    split
    · rename_i b; rwa [ite_eq_left b] at t
    · rename_i b; rwa [ite_eq_right b] at t
  · have k' : r.kind = TAKE := k
    rw [ite_eq_right (by rw [k']; decide), ite_eq_left k'] at t
    split
    · rename_i b; rwa [ite_eq_left b] at t
    · rename_i b; rwa [ite_eq_right b] at t
  · have k' : r.kind = TRAILING := k
    rw [ite_eq_right (by rw [k']; decide), ite_eq_right (by rw [k']; decide)] at t
    have bound : r.trigger.toNat * r.param.toNat + 9999 = r.trigger.toNat * r.param.toNat + BPS_DEN.toNat - 1 := by
      have : BPS_DEN.toNat = 10000 := rfl
      omega
    rw [bound] at t
    have h10 : BPS_DEN.toNat = 10000 := rfl
    rw [h10] at t ⊢
    dsimp only
    generalize (r.trigger.toNat * r.param.toNat + 10000 - 1) / 10000 = step at t ⊢
    have m64 := mark.toNat_lt
    have t64 := r.trigger.toNat_lt
    split
    · rename_i b
      rw [ite_eq_left b] at t
      have : (UInt64.ofNat step).toNat = step := by rw [UInt64.toNat_ofNat']; omega
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, this]; omega
    · rename_i b
      rw [ite_eq_right b] at t
      have e : (UInt64.ofNat step).toNat = step := by rw [UInt64.toNat_ofNat']; omega
      have lt : UInt64.ofNat step < r.trigger := UInt64.lt_iff_toNat_lt.mpr (by omega)
      refine ⟨lt, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]; omega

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

theorem makersPrice (now : UInt64) (r : Order) (o : Offer) (p : Nat) (hp : 0 < p) (h : Price now r o p)
    (hl : r.limit ≠ 0) : if r.buys ≠ 0 then p ≤ r.limit.toNat else r.limit.toNat ≤ p := by
  have m : ∀ slip, p = marketPrice (decide (r.buys ≠ 0)) o.mark r.limit slip →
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
      · have : min o.mark r.limit ≤ r.limit := by
          show (if o.mark ≤ r.limit then o.mark else r.limit) ≤ r.limit
          split
          · assumption
          · exact UInt64.le_refl _
        exact UInt64.le_iff_toNat_le.mp this
      · have : r.limit ≤ max o.mark r.limit := by
          show r.limit ≤ (if o.mark ≤ r.limit then r.limit else o.mark)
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

theorem foldl_if (f : Nat → Nat) (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    (List.range n).foldl (fun acc j => if p j then acc + f j else acc) 0 = total (fun j => if p j then f j else 0) n := by
  rw [← foldl_total]
  congr 1
  funext acc j
  split <;> omega

theorem perSlot (now : UInt64) (k : Nat) (os : Nat → Offer) (as : Nat → Quote) (sl : Nat → Nat) (S : Nat → Orders)
    (run : ∀ j, j < k → Leg now (S j) (os j) (as j) (sl j) (S (j + 1))) (m : Nat) : ∀ n, n ≤ k →
    (S n m).remaining.toNat + total (fun j => fillAt (as j) (sl j) m) n + total (fun j => cutAt (S j) (as j) (sl j) m) n =
      (S 0 m).remaining.toNat := by
  intro n
  induction n with
  | zero => intro _; have z : ∀ f : Nat → Nat, total f 0 = 0 := fun _ => rfl
            simp only [z, Nat.add_zero]
  | succ n ih =>
    intro hn
    have p := ih (by omega)
    have d := (run n (by omega)).drop m
    rw [total_succ, total_succ]; omega

theorem total_pos (f : Nat → Nat) (n : Nat) (h : 0 < total f n) : ∃ j, j < n ∧ 0 < f j := by
  induction n with
  | zero => exact absurd h (by simp [total])
  | succ n ih =>
    rw [total_succ] at h
    by_cases hf : 0 < f n
    · exact ⟨n, by omega, hf⟩
    · obtain ⟨j, hj, p⟩ := ih (by omega); exact ⟨j, by omega, p⟩

theorem old_fill (data data' ix : ByteArray) (k : Nat) (hk : k ≤ 8) (as : Nat → Quote) (sl : Nat → Nat)
    (S : Nat → Orders)
    (start : S 0 = (view data).order) (stop : ∀ m < 8, (view data').order m = S k m)
    (quotes : ∀ j < k, as j = (view data').quote j)
    (run : ∀ j, j < k → Leg (byteArrayReadU64 ix 16) (S j) (offerAt ix j) (as j) (sl j) (S (j + 1))) :
    (∀ j, j < k → LimitFillLegBound data data' ix sl j) ∧ LimitFillBookInvariants data data' k sl := by
  have qq : ∀ j, j < k → readQuotePrice data' j = (as j).price ∧ readQuoteQty data' j = (as j).qty := by
    intro j hj; rw [quotes j hj]; exact quote_eq data' j (by omega)
  have sum1 : ∀ i, slotFillSum data' k sl i = total (fun j => fillAt (as j) (sl j) i) k := by
    intro i
    unfold slotFillSum
    rw [foldl_if (fun j => (readQuoteQty data' j).toNat) (fun j => sl j = i)]
    unfold total; congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj : j < k := List.mem_range.mp hj
    unfold fillAt
    by_cases h : sl j = i
    · simp [h, (qq j hj).2]
    · simp [h, Ne.symm h]
  have keep : ∀ m n, n ≤ k → Keeps S n m := fun m => keeps _ k _ as sl S run m
  have stamp : ∀ m n, n ≤ k → Stamps (byteArrayReadU64 ix 16) (offerAt ix) sl S n m :=
    fun m => stamps _ k _ as sl S run m
  constructor
  · intro j hj
    have l := run j hj
    have hm : sl j < 8 := l.lt
    have kj := keep (sl j) j (by omega)
    have o0 := order_eq data (sl j) hm
    have o1 := order_eq data' (sl j) hm
    have oo := offer_eq ix j (by omega)
    obtain ⟨_, tl, mf, mk, mq, tlim, mrk, bd⟩ := oo
    have md := (offer_eq ix j (by omega)).1
    have e := l.eligible
    obtain ⟨eact, emk, erem, eexp, eside, ered, eramp, epost, eprice, epos, emax, eband, elim, eaon⟩ := e
    have S0 : S 0 (sl j) = (view data).order (sl j) := by rw [start]
    have Sk : S k (sl j) = (view data').order (sl j) := (stop _ hm).symm
    have activeS0 : (S 0 (sl j)).active ≠ 0 := fun h => eact (kj.inactive h)
    have takerB : takerBuys (offerAt ix j) = ((byteArrayRead ix (32 + j * 48) != 1 &&
        byteArrayRead ix (32 + j * 48 + 1) != 0) || (byteArrayRead ix (32 + j * 48) == 1 &&
        byteArrayRead ix (32 + j * 48 + 1) == 0)) := by unfold takerBuys; rw [md, tl]
    have qle : (as j).qty.toNat ≤ (S 0 (sl j)).remaining.toNat := Nat.le_trans l.qty_le kj.remaining
    have buys0 : (S j (sl j)).buys = (S 0 (sl j)).buys := kj.buys
    have flagS : ∀ b : UInt8, b &&& FIRED = 0 → (S j (sl j)).flags &&& b = (S 0 (sl j)).flags &&& b := kj.userFlags
    have after : (S (j+1) (sl j)).remaining.toNat ≤ (S 0 (sl j)).remaining.toNat :=
      (keep (sl j) (j+1) (by omega)).remaining
    -- what is left at the end is at most what this leg left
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
    -- a leg that takes the whole slice of a slot that is not TWAP leaves nothing
    have whole : ((S j (sl j)).flags &&& ALL_OR_NOTHING ≠ 0 ∨ (S j (sl j)).kind = TWAP) →
        (as j).qty = cap (S j (sl j)) := by
      intro h
      have := eaon h
      rw [l.qty]
      apply UInt64.toNat_inj.mp
      rw [min_toNat]
      exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp this)
    have emptyAfter : (as j).qty = (S j (sl j)).remaining → (S (j+1) (sl j)).remaining.toNat = 0 := by
      intro h
      have d := l.drop (sl j)
      simp only [fillAt, cutAt, if_true, h] at d
      omega
    have mode := l.mode; rw [md] at mode
    have mq0 := l.maxQty; rw [mq] at mq0
    have mk0 := l.mark; rw [mrk] at mk0
    have pr := (qq j hj).1
    have qt := (qq j hj).2
    have lim0 : (S j (sl j)).limit = (S 0 (sl j)).limit := kj.limit
    unfold LimitFillLegBound
    dsimp only
    rw [pr, qt]
    obtain ⟨r_act, r_kind, r_buys, r_flags, _, r_mid, r_lim, r_trig, r_rem, r_exp, r_param, r_last⟩ := o0
    obtain ⟨_, _, _, r1_flags, _, _, _, _, r1_rem, _, _, _⟩ := o1
    rw [r_act, r_kind, r_buys, r_flags, r_mid, r_lim, r_trig, r_rem, r_exp, r_param, r_last, r1_flags, r1_rem,
      ← S0, ← Sk]
    refine ⟨mode, mq0, mk0, ?_, ?_, ?_, ?_, ?_, hm, activeS0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.lt_iff_toNat_lt.mpr (by simpa using epos)
    · exact UInt64.le_iff_toNat_le.mpr emax
    · rw [UInt64.lt_iff_toNat_lt]
      have := l.qty0
      have : (as j).qty.toNat ≠ 0 := fun h => this (UInt64.toNat_inj.mp (by simpa using h))
      simpa using Nat.pos_of_ne_zero this
    · rw [← mq]; exact l.qty_le_max
    · intro h
      rw [← tlim] at h ⊢
      have := elim h
      rw [takerB] at this
      constructor
      · intro b; simp only [b, if_true] at this; exact UInt64.le_iff_toNat_le.mpr this
      · intro b; simp only [b] at this; exact UInt64.le_iff_toNat_le.mpr (by simpa using this)
    · rw [← kj.market, emk, mk]
    · have := eside
      rw [takerB, buys0] at this
      revert this
      cases ((byteArrayRead ix (32 + j * 48) != 1 && byteArrayRead ix (32 + j * 48 + 1) != 0) ||
        (byteArrayRead ix (32 + j * 48) == 1 && byteArrayRead ix (32 + j * 48 + 1) == 0)) <;>
        by_cases b : (S 0 (sl j)).buys = 0 <;> simp [b]
    · exact UInt64.le_iff_toNat_le.mpr qle
    · intro h
      rw [← lim0] at h ⊢
      have := makersPrice _ _ _ _ epos eprice h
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
        have := mono k (by omega) (Nat.le_refl _)
        rw [z] at this
        have rest := UInt64.lt_iff_toNat_lt.mp rest
        simp at this rest; omega
      have f := filled_slot (byteArrayReadU64 ix 16) (S j) (sl j) (as j).qty (sl j)
      rw [← l.next] at f
      have set_ := f.latch rfl left (by rw [kj.kind]; exact kind)
      have fired : (S (j+1) (sl j)).flags &&& FIRED ≠ 0 := by rw [set_]; exact fired_or _
      have : ∀ n, j + 1 ≤ n → n ≤ k → (S n (sl j)).flags &&& FIRED ≠ 0 := by
        intro n h
        induction h with
        | refl => intro _; exact fired
        | @step n hn ih =>
          intro hn'
          have f := filled_slot (byteArrayReadU64 ix 16) (S n) (sl n) (as n).qty (sl j)
          rw [← (run n (by omega)).next] at f
          rcases f.flags with e | ⟨_, e⟩
          · rw [e]; exact ih (by omega)
          · rw [e]; exact fired_or _
      exact this k (by omega) (Nat.le_refl _)
    · rcases eexp with h | h
      · exact Or.inl (kj.expiry ▸ h)
      · exact Or.inr (kj.expiry ▸ h)
    · intro h
      have : ¬(((offerAt ix j).mode = 1 ∨ (offerAt ix j).mode = 4) ∧ (offerAt ix j).takerLimit ≠ 0) := by
        rw [md, tlim]; exact h
      have b := eband this
      rw [mrk, bd] at b
      unfold bps at b
      show _ ≤ (byteArrayReadU64 ix (32 + j * 48 + 32)).toNat *
        (byteArrayReadU64 ix (32 + j * 48 + 40)).toNat / 10000
      split
      · rename_i c
        have := UInt64.le_iff_toNat_le.mp c
        omega
      · rename_i c
        have := Nat.lt_of_not_ge (fun x => c (UInt64.le_iff_toNat_le.mpr x))
        omega
    · intro h
      rw [← mode_of ix j (by omega)]
      exact ered (by rw [flagS _ (by decide)]; exact h)
    · intro h
      rw [← mf]
      exact eramp (by rw [flagS _ (by decide)]; exact h)
    · intro h
      obtain ⟨a, b⟩ := epost (by rw [flagS _ (by decide)]; exact h)
      rw [buys0, mrk, lim0] at b
      rw [lim0] at a
      refine ⟨a, fun c => ?_, fun c => ?_⟩
      · rwa [ite_eq_left c] at b
      · rwa [ite_eq_right (fun d => d c)] at b
    · intro h
      have fok : (S j (sl j)).flags &&& ALL_OR_NOTHING ≠ 0 := by rw [flagS _ (by decide)]; exact h
      have w := whole (Or.inl fok)
      constructor
      · intro nt
        have nt' : (S j (sl j)).kind ≠ TWAP := by rw [kj.kind]; exact nt
        have c : cap (S j (sl j)) = (S j (sl j)).remaining := by unfold cap; rw [ite_eq_right nt']
        have z := emptyAfter (w.trans c)
        have := mono k (by omega) (Nat.le_refl _)
        refine ⟨UInt64.toNat_inj.mp (by simp; omega), fun j' hj' same => ?_⟩
        have l' := run j' (by omega)
        have kj' := keep (sl j) j' (by omega)
        have fok' : (S j' (sl j')).flags &&& ALL_OR_NOTHING ≠ 0 := by
          rw [same, kj'.userFlags _ (by decide)]; exact h
        have e' := l'.eligible
        have nt'' : (S j' (sl j')).kind ≠ TWAP := by rw [same, kj'.kind]; exact nt
        have q' : (as j').qty = (S j' (sl j')).remaining := by
          rw [l'.qty]
          have le := e'.2.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inl fok')
          have c' : cap (S j' (sl j')) = (S j' (sl j')).remaining := by unfold cap; rw [ite_eq_right nt'']
          rw [c'] at le ⊢
          apply UInt64.toNat_inj.mp
          rw [min_toNat]
          exact Nat.min_eq_right (UInt64.le_iff_toNat_le.mp le)
        have z' : (S (j'+1) (sl j)).remaining.toNat = 0 := by
          have d := l'.drop (sl j')
          simp only [fillAt, cutAt, ite_true, q'] at d
          rw [← same]; omega
        have : ∀ n, j' + 1 ≤ n → n ≤ k → (S n (sl j)).remaining.toNat = 0 := by
          intro n h
          induction h with
          | refl => intro _; exact z'
          | @step n hn ih =>
            intro hn'
            have d := (run n (by omega)).drop (sl j)
            have := ih (by omega)
            show (S (n+1) (sl j)).remaining.toNat = 0
            omega
        have zj := this j (by omega) (by omega)
        exact erem (UInt64.toNat_inj.mp (by simpa using zj))
      · intro tw
        have tw' : (S j (sl j)).kind = TWAP := by rw [kj.kind]; exact tw
        have c : cap (S j (sl j)) = min (S j (sl j)).trigger (S j (sl j)).remaining := by unfold cap; rw [ite_eq_left tw']
        by_cases le : (S j (sl j)).trigger.toNat ≤ (S j (sl j)).remaining.toNat
        · right
          rw [w, c, ← kj.trigger]
          apply UInt64.toNat_inj.mp
          rw [min_toNat]; exact Nat.min_eq_left le
        · left
          have z := emptyAfter (by
            rw [w, c]; apply UInt64.toNat_inj.mp; rw [min_toNat]; exact Nat.min_eq_right (by omega))
          have := mono k (by omega) (Nat.le_refl _)
          exact UInt64.toNat_inj.mp (by simp; omega)
    · have := price_kind _ _ _ _ eprice
      rw [kj.kind] at this; exact this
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
      · have trig := Leg.triggered _ l kind'
        have key : (S 0 (sl j)).flags &&& Percolator.LimitMatcher.OrdFlag.triggered ≠ 0 ∨
            ∃ j', j' ≤ j ∧ sl j' = sl j ∧ Triggered { S 0 (sl j) with flags := 0 } (offerAt ix j').mark := by
          rcases trig with fired | now_
          · rcases (stamp (sl j) j (by omega)).latched fired with h | ⟨j', hj', a, b⟩
            · exact Or.inl h
            · exact Or.inr ⟨j', by omega, a, b⟩
          · refine Or.inr ⟨j, Nat.le_refl _, rfl, Or.inr ?_⟩
            simpa [kj.kind, kj.buys, kj.trigger, kj.param] using now_
        rcases key with h | ⟨j', hj', a, b⟩
        · exact Or.inl h
        · refine Or.inr ⟨j', hj', a, ?_⟩
          have mk' := (offer_eq ix j' (by omega)).2.2.2.2.2.2.1
          rw [mk'] at b
          exact oldTriggered (S 0 (sl j)) (view data).order (sl j) data hm S0 kind _ b
    · intro tw
      have tw' : (S j (sl j)).kind = TWAP := by rw [kj.kind]; exact tw
      have pt := eprice
      unfold Price at pt
      dsimp only at pt
      simp [tw', TWAP, LIMIT, STOP, TAKE, TRAILING] at pt
      obtain ⟨nz, ready, _⟩ := pt
      have st := stamp (sl j) j (by omega)
      have noEarlier : 0 < (S 0 (sl j)).param → byteArrayReadU64 ix 16 ≠ 0 → ∀ j', j' < j → sl j' ≠ sl j := by
        intro hp hnow j' hj' same
        have stamped := st.stamped ⟨j', hj', same⟩ tw
        rw [stamped, kj.param] at ready
        rcases ready with z | le
        · exact hnow z
        · have := UInt64.lt_iff_toNat_lt.mp hp
          simp at this; omega
      refine ⟨by rw [← kj.trigger]; exact nz, ?_, ?_, noEarlier⟩
      · have : (as j).qty ≤ (S j (sl j)).trigger := by
          rw [whole (Or.inr tw')]; unfold cap; rw [ite_eq_left tw', UInt64.le_iff_toNat_le, min_toNat]
          exact Nat.min_le_left _ _
        exact kj.trigger ▸ this
      · rcases st.lastFill with h | ⟨_, h, j', hj', same⟩
        · rw [h, kj.param] at ready
          exact ready_of _ _ _ ready
        · rw [h, kj.param] at ready
          -- an earlier leg of this order filled it in this call, so there is no interval
          have zp : (S 0 (sl j)).param = 0 ∨ byteArrayReadU64 ix 16 = 0 := by
            by_cases hp : (S 0 (sl j)).param = 0
            · exact Or.inl hp
            · by_cases hn : byteArrayReadU64 ix 16 = 0
              · exact Or.inr hn
              · refine absurd same (noEarlier (UInt64.lt_iff_toNat_lt.mpr ?_) hn j' hj')
                have : (S 0 (sl j)).param.toNat ≠ 0 := fun h => hp (UInt64.toNat_inj.mp (by simpa using h))
                simpa using Nat.pos_of_ne_zero this
          -- the first leg that filled it saw the old time
          have first : ∀ n, n ≤ j → (∃ i, i < n ∧ sl i = sl j) →
              (S 0 (sl j)).lastFill = 0 ∨
                (S 0 (sl j)).lastFill.toNat + (S 0 (sl j)).param.toNat ≤ (byteArrayReadU64 ix 16).toNat := by
            intro n
            induction n with
            | zero => intro _ ⟨i, hi, _⟩; omega
            | succ n ih =>
              intro hn ⟨i, hi, e⟩
              by_cases earlier : ∃ i, i < n ∧ sl i = sl j
              · exact ih (by omega) earlier
              · have : i = n := by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
                  · exact absurd ⟨i, h, e⟩ earlier
                  · exact h
                subst this
                have l' := run i (by omega)
                have ki := keep (sl j) i (by omega)
                have same0 : (S i (sl j)).lastFill = (S 0 (sl j)).lastFill := by
                  rcases (stamp (sl j) i (by omega)).lastFill with h | ⟨_, _, h⟩
                  · exact h
                  · exact absurd h earlier
                have p' := l'.eligible.2.2.2.2.2.2.2.2.1
                have t'' : (S i (sl i)).kind = TWAP := by rw [e, ki.kind]; exact tw
                unfold Price at p'
                dsimp only at p'
                simp [t'', TWAP, LIMIT, STOP, TAKE, TRAILING] at p'
                have r' := p'.2.1
                rw [e, same0, ki.param] at r'
                exact r'
          exact ready_of _ _ _ (first j (Nat.le_refl _) ⟨j', hj', same⟩)
  · refine ⟨fun i hi => ?_, ?_⟩
    · have oi := order_eq data i hi
      have oi' := order_eq data' i hi
      have S0 : S 0 i = (view data).order i := by rw [start]
      have Sk : S k i = (view data').order i := (stop _ hi).symm
      have kk := keep i k (Nat.le_refl _)
      have slot := perSlot _ k _ as sl S run i k (Nat.le_refl _)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := oi
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := oi'
      dsimp only
      rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, ← S0, ← Sk, sum1]
      refine ⟨kk.kind, kk.buys, kk.market, kk.limit, kk.trigger, kk.expiry, kk.param, kk.link,
        UInt64.le_iff_toNat_le.mpr kk.remaining, kk.inactive, fun h z => kk.emptied ?_ z, kk.fired, by omega⟩
      have := UInt64.lt_iff_toNat_lt.mp h
      simpa using this
    · have sm := sums _ k _ as sl S run k (Nat.le_refl _)
      have rem0 : total (fun i => (readOrderSlot data i).remainingQty.toNat) 8 =
          total (fun m => (S 0 m).remaining.toNat) 8 := by
        unfold total; congr 1; refine List.map_congr_left fun m hm => ?_
        rw [(order_eq data m (List.mem_range.mp hm)).2.2.2.2.2.2.2.2.1, start]
      have remk : total (fun i => (readOrderSlot data' i).remainingQty.toNat) 8 =
          total (fun m => (S k m).remaining.toNat) 8 := by
        unfold total; congr 1; refine List.map_congr_left fun m hm => ?_
        rw [(order_eq data' m (List.mem_range.mp hm)).2.2.2.2.2.2.2.2.1, stop m (List.mem_range.mp hm)]
      have legs : total (fun j => (readQuoteQty data' j).toNat) k = total (fun j => (as j).qty.toNat) k := by
        unfold total; congr 1; refine List.map_congr_left fun j hj => ?_
        rw [(qq j (List.mem_range.mp hj)).2]
      have fills : total (fun i => slotFillSum data' k sl i) 8 =
          total (fun m => total (fun j => fillAt (as j) (sl j) m) k) 8 :=
        congrArg (fun f => total f 8) (funext sum1)
      have oco : total (fun i => slotOcoCancel data data' k sl i) 8 =
          total (fun m => total (fun j => cutAt (S j) (as j) (sl j) m) k) 8 := by
        unfold total; congr 1; refine List.map_congr_left fun m hm => ?_
        have hm := List.mem_range.mp hm
        have slot := perSlot _ k _ as sl S run m k (Nat.le_refl _)
        unfold slotOcoCancel
        rw [(order_eq data m hm).2.2.2.2.2.2.2.2.1, (order_eq data' m hm).2.2.2.2.2.2.2.2.1, ← start, stop m hm, sum1]
        unfold total at slot ⊢; omega
      dsimp only
      have h8 : Percolator.LimitMatcher.MAX_ORDERS.toNat = 8 := rfl
      simp only [h8, foldl_total]
      rw [rem0, remk, legs, fills, oco]
      refine ⟨sm.2.2, by omega, sm.2.1, fun i hi pos => ?_⟩
      have slot := perSlot _ k _ as sl S run i k (Nat.le_refl _)
      have pos' : 0 < total (fun j => cutAt (S j) (as j) (sl j) i) k := by
        unfold slotOcoCancel at pos
        rw [(order_eq data i hi).2.2.2.2.2.2.2.2.1, (order_eq data' i hi).2.2.2.2.2.2.2.2.1, ← start, stop i hi, sum1] at pos
        unfold total at slot pos ⊢; omega
      obtain ⟨j, hj, c⟩ := total_pos _ _ pos'
      have l := run j hj
      unfold cutAt cut at c
      dsimp only at c
      split at c
      · simp at c
      rename_i ne
      split at c
      case isFalse => simp at c
      rename_i h
      obtain ⟨e, hlt, hne, _, hmk⟩ := h
      have km := keep (sl j) j (by omega)
      have ki := keep i j (by omega)
      have link0 : (S 0 (sl j)).link = (S j (sl j)).link := by
        rcases km.link with h | h
        · exact h.symm
        · rw [h] at hlt; exact absurd hlt (by decide)
      refine ⟨sl j, l.lt, fun x => ne x.symm, ?_, ?_, ?_⟩
      · rw [sum1]
        have : ∀ n, j < n → 0 < total (fun x => fillAt (as x) (sl x) (sl j)) n := by
          intro n
          induction n with
          | zero => intro h; omega
          | succ n ih =>
            intro h
            rw [total_succ]
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
            · have := ih h; omega
            · subst h
              have q : (as j).qty.toNat ≠ 0 := fun h => l.qty0 (UInt64.toNat_inj.mp (by simpa using h))
              simp only [fillAt, ite_true]; omega
        exact this k hj
      · rw [(order_eq data (sl j) l.lt).2.2.2.2.1, ← start, link0, e]
      · rw [(order_eq data (sl j) l.lt).2.2.2.2.2.1, (order_eq data i hi).2.2.2.2.2.1, ← start, ← km.market, ← ki.market,
          hmk]

/-! ### The old six promises on one attempt: what `Allowed` and `Effect` give

Each conclusion has every conjunct of the old definition in `Matchers/Audit/LimitMatcher.lean`, in its order, with
`c.acctOrEmpty ctx.key` read as `d.book.old` and `ctx'` as `d.book.new`. The `paused` conjuncts are the only ones
left out. The account list shape comes from `AccountCounts`. -/

/-- The old frame: the book keeps its owner and no other account changes. -/
theorem frame {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (b : Pubkey)
    (a a' : ChainAcct) (od : a.lamports ≠ 0 ∧ a' = { a with data := a'.data } ∧ a'.data.size = a.data.size)
    (oc : d.OnlyChanges [b]) : a'.owner = a.owner ∧ ∀ k, k ≠ b → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  refine ⟨?_, fun k h => oc k (by simpa using h)⟩
  rw [od.2.1]

/-- An `OnlyOrders` step keeps the marker and the three keys. -/
theorem headers (old new : ByteArray) (s' : Orders) (h : OnlyOrders old new s')
    (bm : (view old).head = (view old).head) (m : byteArrayReadU32 old 0 = Head.marker) :
    (readLimitBook new).ret.magic = MAGIC_MRET ∧ (readLimitBook new).owner = (readLimitBook old).owner ∧
    (readLimitBook new).percolatorProg = (readLimitBook old).percolatorProg ∧
    (readLimitBook new).dex = (readLimitBook old).dex := by
  obtain ⟨mk, head, _, _⟩ := h
  refine ⟨mk.trans m, ?_, ?_, ?_⟩
  · show (view new).head.owner = (view old).head.owner; rw [head]
  · show (view new).head.percolatorProg = (view old).head.percolatorProg; rw [head]
  · show (view new).head.dex = (view old).head.dex; rw [head]

theorem instructions_key : instructionsAccount = sysvarIxPubkey := rfl

theorem old_fill_promise (d : Fill) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let data := d.book.old.data
    let data' := d.book.new.data
    let c0 := readLimitBook data
    let p0 := PortfolioHeader.readBytes d.portfolio.old.data
    let k := (byteArrayRead d.ix 1).toNat
    d.book.writable ∧ d.book.old.owner = d.pid ∧ c0.ret.magic = MAGIC_MRET ∧
    d.portfolio.old.owner = c0.percolatorProg ∧ d.portfolio.old.data.size = PflOff.size.toNat ∧
    p0.magic = MAGIC_PORTFOLIO ∧ p0.dex = c0.dex ∧ p0.owner = c0.owner ∧ p0.matcherCtx = d.book.key ∧
    d.sysvar.key = sysvarIxPubkey ∧
    SysvarCallerIsTradeWithMatcher d.sysvar.old.data c0.dex d.portfolio.key d.book.key c0.percolatorProg ∧
    1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ d.ix.size ∧
    (readLimitBook data').ret = ⟨MAGIC_MRET, 0, byteArrayReadU64 d.ix 24⟩ ∧
    (∃ slotOf, (∀ j, j < k → LimitFillLegBound data data' d.ix slotOf j) ∧ LimitFillBookInvariants data data' k slotOf) ∧
    (readLimitBook data').owner = c0.owner ∧ (readLimitBook data').percolatorProg = c0.percolatorProg ∧
    (readLimitBook data').dex = c0.dex ∧
    d.book.new.owner = d.book.old.owner ∧ (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, _, h32, h1, h8, wr, book, from_, _⟩ := al
  obtain ⟨pf, pdex, pown, pctx, skey, caller⟩ := from_
  obtain ⟨answers, s', ans, marker, head, orders, quotes, _⟩ := ef
  obtain ⟨_, bowner, _, bmarker⟩ := book
  obtain ⟨_, powner, psize, pmarker⟩ := pf
  have len : d.offers.length = d.count := by simp [Fill.offers]
  let d0 := offerAt d.ix 0
  let a0 := (view d.book.new.data).quote 0
  obtain ⟨alen, S, sl, S0, Send, legs⟩ := run_of_answers d.now d0 a0 _ _ _ _ ans
  rw [len] at legs Send alen
  have offers : ∀ j, j < d.count → d.offers.getD j d0 = offerAt d.ix j := by
    intro j hj
    simp [Fill.offers, List.getD_eq_getElem?_getD, hj, offerAt]
  have ansj : ∀ j, j < d.count → answers.getD j a0 = (view d.book.new.data).quote j := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, quotes j hj, Option.getD_some]
  have old := old_fill d.book.old.data d.book.new.data d.ix d.count h8 (fun j => answers.getD j a0) sl S S0
    (fun m hm => by rw [orders m hm, Send]) ansj
    (fun j hj => by have l := legs j hj; rw [offers j hj] at l; exact l)
  have hd : (view d.book.new.data).head = _ := head
  refine ⟨wr, bowner, bmarker, powner, psize, pmarker, pdex, pown, pctx, skey, caller, h1, h8, ?_, ?_, ⟨sl, old⟩,
    ?_, ?_, ?_, fr.1, fr.2⟩
  · have : d.count * 48 = (byteArrayRead d.ix 1).toNat * 48 := rfl
    omega
  · have st : (view d.book.new.data).head.status = 0 := by rw [hd]
    have sq : (view d.book.new.data).head.seq = d.seq := by rw [hd]
    exact congr (congr (congrArg MatcherReturnView.mk marker) st) sq
  · show (view d.book.new.data).head.owner = (view d.book.old.data).head.owner
    rw [hd]
  · show (view d.book.new.data).head.percolatorProg = (view d.book.old.data).head.percolatorProg
    rw [hd]
  · show (view d.book.new.data).head.dex = (view d.book.old.data).head.dex
    rw [hd]

theorem old_init_promise (d : Init) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let c' := readLimitBook d.book.new.data
    d.book.signed ∧ d.owner.signed ∧ d.book.writable ∧ d.book.old.owner = d.pid ∧
    d.book.old.data.size = Percolator.LimitMatcher.BookOff.size.toNat ∧ (readLimitBook d.book.old.data).ret.magic = 0 ∧
    d.dex.old.owner = d.percolator.key ∧ d.dex.old.data.size = DexOff.size.toNat ∧
    (Dex.readBytes d.dex.old.data).magic = MAGIC_DEX ∧
    c'.ret.magic = MAGIC_MRET ∧ c'.ret.status = 0 ∧ c'.owner = d.owner.key ∧ c'.percolatorProg = d.percolator.key ∧
    c'.dex = d.dex.key ∧ (∀ i, i < 8 → (readOrderSlot d.book.new.data i).active = 0) ∧
    d.book.new.owner = d.book.old.owner ∧ (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, s1, s2, wr, ⟨_, bowner, bsize, bm⟩, ⟨_, downer, dsize, dm⟩⟩ := al
  obtain ⟨marker, head, orders, _⟩ := ef
  refine ⟨s1, s2, wr, bowner, bsize, bm, downer, dsize, dm, marker, ?_, ?_, ?_, ?_, fun i hi => ?_, fr.1, fr.2⟩
  · show (view d.book.new.data).head.status = 0; rw [head]; rfl
  · show (view d.book.new.data).head.owner = d.owner.key; rw [head]
  · show (view d.book.new.data).head.percolatorProg = d.percolator.key; rw [head]
  · show (view d.book.new.data).head.dex = d.dex.key; rw [head]
  · rw [(order_eq _ i hi).1, orders i hi]; rfl

theorem old_place_promise (d : Place) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let c0 := readLimitBook d.book.old.data
    let c' := readLimitBook d.book.new.data
    let slot := (byteArrayRead d.ix 1).toNat
    let s' := readOrderSlot d.book.new.data slot
    d.owner.signed ∧ d.owner.key = c0.owner ∧ d.book.writable ∧ d.book.old.owner = d.pid ∧ c0.ret.magic = MAGIC_MRET ∧
    54 ≤ d.ix.size ∧ slot < 8 ∧ byteArrayRead d.ix 2 ≤ Percolator.LimitMatcher.OrdType.twap ∧
    0 < byteArrayReadU64 d.ix 6 ∧ 0 < byteArrayReadU64 d.ix 30 ∧ byteArrayReadU64 d.ix 14 ≤ MAX_PRICE ∧
    c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧ c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧
    s'.active = 1 ∧ s'.orderType = byteArrayRead d.ix 2 ∧
    s'.makerIsBuy = (if byteArrayRead d.ix 3 != 0 then 1 else 0) ∧ s'.flags = (byteArrayRead d.ix 4 &&& 0x1F) ∧
    s'.flags &&& Percolator.LimitMatcher.OrdFlag.triggered = 0 ∧ s'.marketId = byteArrayReadU64 d.ix 6 ∧
    s'.limitPrice = byteArrayReadU64 d.ix 14 ∧ s'.triggerPrice = byteArrayReadU64 d.ix 22 ∧
    s'.remainingQty = byteArrayReadU64 d.ix 30 ∧ s'.expirySlot = byteArrayReadU64 d.ix 38 ∧
    s'.paramA = byteArrayReadU64 d.ix 46 ∧
    d.book.new.owner = d.book.old.owner ∧ (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, h54, ⟨sg, wr, ⟨_, bowner, _, bm⟩, own⟩, slt, gp, gl⟩ := al
  obtain ⟨g1, g2, g3, g4, _⟩ := gp
  obtain ⟨mk, head, _, orders⟩ := ef
  have slot : d.req.slot.toNat = (byteArrayRead d.ix 1).toNat := rfl
  have new : (view d.book.new.data).order d.req.slot.toNat = Place.order d.req := by
    rw [orders _ slt]
    split
    · simp [Percolator.LimitBook.Audit.set]
    · rename_i h
      have := (gl h).2.1
      simp [Percolator.LimitBook.Audit.set, Ne.symm this]
  have oe := order_eq d.book.new.data d.req.slot.toNat slt
  rw [new] at oe
  obtain ⟨a1, a2, a3, a4, _, a6, a7, a8, a9, a10, a11, _⟩ := oe
  have buys : (if d.req.buys ≠ 0 then (1 : UInt8) else 0) = (if byteArrayRead d.ix 3 != 0 then 1 else 0) := by
    show (if byteArrayRead d.ix 3 ≠ 0 then (1 : UInt8) else 0) = _
    by_cases h : byteArrayRead d.ix 3 = 0 <;> simp [h]
  have nofire : ∀ f : UInt8, (f &&& 0x1F) &&& Percolator.LimitMatcher.OrdFlag.triggered = 0 := by
    intro f
    rw [UInt8.and_assoc]
    have : (0x1F : UInt8) &&& Percolator.LimitMatcher.OrdFlag.triggered = 0 := by decide
    rw [this, UInt8.and_zero]
  rw [← slot]
  refine ⟨sg, own.symm, wr, bowner, bm, h54, slt, g4, g1, g2, g3, mk.trans bm, ?_, ?_, ?_, a1, a2, a3.trans buys, a4,
    ?_, a6, a7, a8, a9, a10, a11, fr.1, fr.2⟩
  · show (view _).head.owner = (view _).head.owner; rw [head]
  · show (view _).head.percolatorProg = (view _).head.percolatorProg; rw [head]
  · show (view _).head.dex = (view _).head.dex; rw [head]
  · rw [a4]; exact nofire _

theorem old_cancel_promise (d : Cancel) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let c0 := readLimitBook d.book.old.data
    let c' := readLimitBook d.book.new.data
    d.owner.signed ∧ d.owner.key = c0.owner ∧ d.book.writable ∧ d.book.old.owner = d.pid ∧ c0.ret.magic = MAGIC_MRET ∧
    d.book.new.owner = d.book.old.owner ∧ c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
    c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧
    2 ≤ d.ix.size ∧ (byteArrayRead d.ix 1).toNat < 8 ∧
    (readOrderSlot d.book.new.data (byteArrayRead d.ix 1).toNat).active = 0 ∧
    (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, h2, ⟨sg, wr, ⟨_, bowner, _, bm⟩, own⟩, slt⟩ := al
  have hd := headers _ _ _ ef rfl bm
  obtain ⟨_, _, _, orders⟩ := ef
  refine ⟨sg, own.symm, wr, bowner, bm, fr.1, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, h2, slt, ?_, fr.2⟩
  show (readOrderSlot d.book.new.data d.slot).active = 0
  rw [(order_eq _ d.slot slt).1, orders d.slot slt]
  unfold removed
  simp [Percolator.LimitBook.Audit.set, empty]
  rfl

theorem old_cancelAll_promise (d : CancelAll) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let c0 := readLimitBook d.book.old.data
    let c' := readLimitBook d.book.new.data
    d.owner.signed ∧ d.owner.key = c0.owner ∧ d.book.writable ∧ d.book.old.owner = d.pid ∧ c0.ret.magic = MAGIC_MRET ∧
    d.book.new.owner = d.book.old.owner ∧ c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
    c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧
    (∀ i, i < 8 → (readOrderSlot d.book.new.data i).active = 0) ∧
    (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, sg, wr, ⟨_, bowner, _, bm⟩, own⟩ := al
  have hd := headers _ _ _ ef rfl bm
  obtain ⟨_, _, _, orders⟩ := ef
  refine ⟨sg, own.symm, wr, bowner, bm, fr.1, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, fun i hi => ?_, fr.2⟩
  rw [(order_eq _ i hi).1, orders i hi]; rfl

theorem old_crank_promise (d : Crank) (al : d.Allowed) (ef : d.Effect) (od : d.book.OnlyDataChanges)
    (oc : d.OnlyChanges [d.book.key]) :
    let data := d.book.old.data
    let c0 := readLimitBook data
    let m0 := Market.readBytes d.market.old.data
    let slot := (byteArrayRead d.ix 1).toNat
    let o0 := readOrderSlot data slot
    let o' := readOrderSlot d.book.new.data slot
    d.book.writable ∧ d.book.old.owner = d.pid ∧ c0.ret.magic = MAGIC_MRET ∧ 2 ≤ d.ix.size ∧ slot < 8 ∧
    d.market.old.owner = c0.percolatorProg ∧ d.market.old.data.size = MktOff.size.toNat ∧
    m0.magic = MAGIC_MARKET ∧ m0.dex = c0.dex ∧ m0.status = STATUS_ACTIVE ∧
    m0.lastOracleSlot ≤ d.c.slot ∧ d.c.slot - m0.lastOracleSlot ≤ m0.maxStaleness ∧
    o0.active ≠ 0 ∧ o0.orderType = Percolator.LimitMatcher.OrdType.trailingStop ∧ o0.marketId = m0.marketId ∧
    o0.flags &&& Percolator.LimitMatcher.OrdFlag.triggered = 0 ∧
    (if o0.makerIsBuy ≠ 0 then o'.triggerPrice ≤ o0.triggerPrice ∧ o'.triggerPrice ≤ m0.markPrice
      else o0.triggerPrice ≤ o'.triggerPrice ∧ m0.markPrice ≤ o'.triggerPrice) ∧
    (∀ j, j < 8 → j ≠ slot → readOrderSlot d.book.new.data j = readOrderSlot data j) ∧
    d.book.new.owner = d.book.old.owner ∧ (readLimitBook d.book.new.data).ret.magic = MAGIC_MRET ∧
    (readLimitBook d.book.new.data).owner = c0.owner ∧
    (readLimitBook d.book.new.data).percolatorProg = c0.percolatorProg ∧
    (readLimitBook d.book.new.data).dex = c0.dex ∧
    (∀ k, k ≠ d.book.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k) := by
  have fr := frame d d.book.key d.book.old d.book.new od oc
  obtain ⟨_, _, h2, wr, ⟨_, bowner, _, bm⟩, ⟨_, mowner, msize, mm⟩, mdex, st, _, f1, f2, slt, act, ty, mid, fl⟩ := al
  have hd := headers _ _ _ ef rfl bm
  obtain ⟨_, _, _, orders⟩ := ef
  have o0 := order_eq d.book.old.data d.slot slt
  obtain ⟨a1, a2, a3, a4, _, a6, _, a8, _⟩ := o0
  have new := (order_eq d.book.new.data d.slot slt).2.2.2.2.2.2.2.1
  rw [orders d.slot slt] at new
  simp only [Percolator.LimitBook.Audit.set, ite_true] at new
  refine ⟨wr, bowner, bm, h2, slt, mowner, msize, mm, mdex, st, f1, f2, ?_, ?_, ?_, ?_, ?_, fun j hj ne => ?_, fr.1,
    hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, fr.2⟩
  · show (readOrderSlot d.book.old.data d.slot).active ≠ 0; rw [a1]; exact act
  · show (readOrderSlot d.book.old.data d.slot).orderType = _; rw [a2]; exact ty
  · show (readOrderSlot d.book.old.data d.slot).marketId = _; rw [a6]; exact mid
  · show (readOrderSlot d.book.old.data d.slot).flags &&& _ = 0; rw [a4]; exact fl
  · show if (readOrderSlot d.book.old.data d.slot).makerIsBuy ≠ 0 then _ else _
    show if (readOrderSlot d.book.old.data d.slot).makerIsBuy ≠ 0 then
        (readOrderSlot d.book.new.data d.slot).triggerPrice ≤ (readOrderSlot d.book.old.data d.slot).triggerPrice ∧
        (readOrderSlot d.book.new.data d.slot).triggerPrice ≤ d.mkt.markPrice
      else (readOrderSlot d.book.old.data d.slot).triggerPrice ≤ (readOrderSlot d.book.new.data d.slot).triggerPrice ∧
        d.mkt.markPrice ≤ (readOrderSlot d.book.new.data d.slot).triggerPrice
    rw [a3, a8, new]
    unfold followed
    by_cases b : ((view d.book.old.data).order d.slot).buys = 0
    case' pos => rw [ite_eq_right (not_not_intro b), ite_eq_right (not_not_intro b)]
    case' neg => rw [ite_eq_left b, ite_eq_left b]
    · exact ⟨UInt64.le_iff_toNat_le.mpr (by rw [min_toNat]; exact Nat.min_le_left _ _),
        UInt64.le_iff_toNat_le.mpr (by rw [min_toNat]; exact Nat.min_le_right _ _)⟩
    · have mx : ∀ a b : UInt64, a ≤ max a b ∧ b ≤ max a b := by
        intro a b
        show a ≤ (if a ≤ b then b else a) ∧ b ≤ (if a ≤ b then b else a)
        split
        · rename_i c; exact ⟨c, UInt64.le_refl _⟩
        · rename_i c
          exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (by rw [UInt64.le_iff_toNat_le] at c; omega)⟩
      exact mx _ _
  · have old := order_eq d.book.old.data j hj
    have new := order_eq d.book.new.data j hj
    rw [orders j hj] at new
    have ne' : j ≠ d.slot := ne
    simp only [Percolator.LimitBook.Audit.set, ne', ite_false] at new
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := old
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := new
    have ext : ∀ x y : OrderSlotView, x.active = y.active → x.orderType = y.orderType → x.makerIsBuy = y.makerIsBuy →
        x.flags = y.flags → x.ocoLink = y.ocoLink → x.marketId = y.marketId → x.limitPrice = y.limitPrice →
        x.triggerPrice = y.triggerPrice → x.remainingQty = y.remainingQty → x.expirySlot = y.expirySlot →
        x.paramA = y.paramA → x.lastFillSlot = y.lastFillSlot → x = y := by
      intro x y; cases x; cases y; simp_all
    exact ext _ _ (c1.trans b1.symm) (c2.trans b2.symm) (c3.trans b3.symm) (c4.trans b4.symm) (c5.trans b5.symm)
      (c6.trans b6.symm) (c7.trans b7.symm) (c8.trans b8.symm) (c9.trans b9.symm) (c10.trans b10.symm)
      (c11.trans b11.symm) (c12.trans b12.symm)

/-- Old L6, without `paused`: a missing or wrong signature (ops 0, 1, 3, 4), a wrong instructions account, a market
that is not active, an opcode of 6 or more. -/
theorem old_rejects (only : OnlyIf) (six : OnlySixCalls) :
    (∀ d : Init, (¬ d.book.signed ∨ ¬ d.owner.signed) → ¬ d.ok) ∧
    (∀ d : Place, (¬ d.owner.signed ∨ d.owner.key ≠ (readLimitBook d.book.old.data).owner) → ¬ d.ok) ∧
    (∀ d : Cancel, (¬ d.owner.signed ∨ d.owner.key ≠ (readLimitBook d.book.old.data).owner) → ¬ d.ok) ∧
    (∀ d : CancelAll, (¬ d.owner.signed ∨ d.owner.key ≠ (readLimitBook d.book.old.data).owner) → ¬ d.ok) ∧
    (∀ d : Fill, d.sysvar.key ≠ sysvarIxPubkey → ¬ d.ok) ∧
    (∀ d : Crank, (Market.readBytes d.market.old.data).status ≠ STATUS_ACTIVE → ¬ d.ok) ∧
    (∀ (op : UInt8) (d : Attempt entry op 0), 6 ≤ op.toNat → ¬ d.ok) := by
  obtain ⟨oi, op, of_, oc, oca, ocr⟩ := only
  refine ⟨fun d h ok => ?_, fun d h ok => ?_, fun d h ok => ?_, fun d h ok => ?_, fun d h ok => ?_,
    fun d h ok => ?_, six⟩
  · have a := oi d ok
    exact h.elim (fun n => n a.2.2.1) (fun n => n a.2.2.2.1)
  · obtain ⟨sg, _, _, own⟩ := (op d ok).2.2.2.1
    exact h.elim (fun n => n sg) (fun n => n own.symm)
  · obtain ⟨sg, _, _, own⟩ := (oc d ok).2.2.2.1
    exact h.elim (fun n => n sg) (fun n => n own.symm)
  · obtain ⟨sg, _, _, own⟩ := (oca d ok).2.2
    exact h.elim (fun n => n sg) (fun n => n own.symm)
  · exact h (of_ d ok).2.2.2.2.2.2.2.2.1.2.2.2.2.1
  · exact h (ocr d ok).2.2.2.2.2.2.2.1

#print axioms old_fill_promise
#print axioms old_crank_promise

end LimitDerive

/-! ### The same six, with the landed sentences as the only premises -/

namespace LimitDerive
open LeanSVM LeanSVM.Math LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

def init_from (oi : OnlyIf) (ef : Effects) (d : Init) (ok : d.ok) :=
  old_init_promise d (oi.1 d ok) (ef.1 d ok).1 (ef.1 d ok).2.1 (ef.1 d ok).2.2
def place_from (oi : OnlyIf) (ef : Effects) (d : Place) (ok : d.ok) :=
  old_place_promise d (oi.2.1 d ok) (ef.2.1 d ok).1 (ef.2.1 d ok).2.1 (ef.2.1 d ok).2.2
def fill_from (oi : OnlyIf) (ef : Effects) (d : Fill) (ok : d.ok) :=
  old_fill_promise d (oi.2.2.1 d ok) (ef.2.2.1 d ok).1 (ef.2.2.1 d ok).2.1 (ef.2.2.1 d ok).2.2
def cancel_from (oi : OnlyIf) (ef : Effects) (d : Cancel) (ok : d.ok) :=
  old_cancel_promise d (oi.2.2.2.1 d ok) (ef.2.2.2.1 d ok).1 (ef.2.2.2.1 d ok).2.1 (ef.2.2.2.1 d ok).2.2
def cancelAll_from (oi : OnlyIf) (ef : Effects) (d : CancelAll) (ok : d.ok) :=
  old_cancelAll_promise d (oi.2.2.2.2.1 d ok) (ef.2.2.2.2.1 d ok).1 (ef.2.2.2.2.1 d ok).2.1 (ef.2.2.2.2.1 d ok).2.2
def crank_from (oi : OnlyIf) (ef : Effects) (d : Crank) (ok : d.ok) :=
  old_crank_promise d (oi.2.2.2.2.2 d ok) (ef.2.2.2.2.2 d ok).1 (ef.2.2.2.2.2 d ok).2.1 (ef.2.2.2.2.2 d ok).2.2

#print axioms init_from
#print axioms place_from
#print axioms fill_from
#print axioms cancel_from
#print axioms cancelAll_from
#print axioms crank_from
#print axioms old_rejects
end LimitDerive
