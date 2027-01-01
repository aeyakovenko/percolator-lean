import Percolator.Core.Proofs.TradeFolds

/-!
# The top-up of Op 11 and Op 23

After the settlement every traded position is looked at once more: its lock is filled up from the free money, and a
record in which nothing is left is erased. `tops_ok`: that is `TradePurse.topAll`, for both portfolios.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeTops

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeRecords (holdings)
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Proofs.Settle (sub_toNat add_toNat least_toNat)
open Percolator.Core.Proofs.TradeTable Percolator.Core.Proofs.TradeRows Percolator.Core.Proofs.TradeViews
open Percolator.Core.Proofs.TradeSums (loose topAll_free)
open Percolator.Core.Proofs.TradePurse (topAll)
open Percolator.Core.Proofs.TradeFolds

/-- A position after a fill: its units are on one side, and without units it needs no margin. -/
structure Fine (y : Position) : Prop where
  one : y.long = 0 ∨ y.short = 0
  flat : y.long = 0 → y.short = 0 → y.mm = 0 ∧ y.im = 0
  short : y.lock ≤ y.mm

/-- What is left in the table: nothing, if there are no units and no unpaid gain. -/
def keep (y : Position) : Option Position :=
  if y.long = 0 ∧ y.short = 0 ∧ y.unpaid = 0 then none else some y

/-- A state with other free money for one side. -/
def withFree (maker : Bool) (s : Impl.TradeRecords.St) (free : UInt64) : Impl.TradeRecords.St :=
  if maker then { s with fM := free } else { s with fT := free }

def freeOf (maker : Bool) (s : Impl.TradeRecords.St) : UInt64 := if maker then s.fM else s.fT

theorem compute_ok {maker : Bool} {s : Impl.TradeRecords.St} {p : Impl.TradeRecords.Held} {t : Impl.TradeRecords.Top Impl.TradeRecords.St}
    (ok : (Impl.TradeRecords.topUp.compute maker s p).eval = .ok t) (x : Position) (lock : x.lock = p.lock)
    (mm : x.mm = p.mm) : let r := Impl.TradeFill.topUp (loose (freeOf maker s)) x
    t = ⟨r.2.lock, p.raw, p.unpaid, withFree maker s r.1.free⟩ := by
  have eq := Except.ok.inj ok
  rw [← eq]
  simp only [Impl.TradeFill.topUp, loose, freeOf, withFree, lock, mm]
  cases maker <;> rfl

variable {n : Nat} {len : UInt64} {la : Nat} {L A γ o : Type} {h : Trade n len la L A γ o} {a b : Fin n}
  {Good : UInt64 → L → A → Impl.TradeRecords.Market → Position → Position → Impl.TradeRecords.Filled → Prop}

/-- **One traded position gets its lock filled up.** -/
theorem top_one {maker : Bool} {d₀ d d' : ByteArray} {s s' : Impl.TradeRecords.St} {A' B' : List Row} {key : Pubkey}
    {id : UInt64} {x : Position} (rows : Rows d₀ d (A' ++ ⟨key, id, some x⟩ :: B'))
    (nodup : ((A' ++ (⟨key, id, some x⟩ : Row) :: B').map (·.id)).Nodup) (fine : Fine x)
    (run : h.topOne Impl.TradeRecords.topUp maker (holdings a) d s id key = .ok (d', s')) :
    let r := Impl.TradeFill.topUp (loose (freeOf maker s)) x
    s' = withFree maker s r.1.free ∧ Rows d₀ d' (A' ++ ⟨key, id, keep r.2⟩ :: B') ∧
      ∀ f g, Reads f g → sumRec f d' + (g x).toNat = sumRec f d + (g r.2).toNat := by
  obtain ⟨j, lt, factor, is⟩ := rows.each ⟨key, id, some x⟩ (List.mem_append_right _ List.mem_cons_self)
  dsimp only at is
  unfold OfferCall.topOne at run
  rw [find_there rows.toGood lt is] at run
  obtain ⟨_, first, run⟩ := ok_bind run
  cases first
  obtain ⟨t, computed, run⟩ := ok_bind run
  rw [topUp_eval, is] at computed
  have t_is := compute_ok computed x rfl rfl
  dsimp only at t_is ⊢
  generalize hr : Impl.TradeFill.topUp (loose (freeOf maker s)) x = r at t_is ⊢
  have shape : r.2 = { x with lock := r.2.lock } := by
    rw [← hr]
    rfl
  have flatLock : x.long = 0 → x.short = 0 → r.2.lock = 0 := by
    intro l0 s0
    have none_ := (fine.flat l0 s0).1
    have lock0 : x.lock = 0 := by
      have := UInt64.le_iff_toNat_le.mp fine.short
      rw [none_] at this
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp this)
    have more := least_toNat (x.mm - x.lock) (freeOf maker s)
    have least0 : Impl.Settle.least (x.mm - x.lock) (freeOf maker s) = 0 := by
      refine UInt64.toNat_inj.mp ?_
      rw [more, none_, lock0]
      exact Nat.zero_min _
    rw [← hr]
    change x.lock + Impl.Settle.least (x.mm - x.lock) (freeOf maker s) = 0
    rw [least0, lock0]
    rfl
  have units : x.long + x.short = 0 ↔ x.long = 0 ∧ x.short = 0 := by
    rcases fine.one with e | e
    · rw [e, UInt64.zero_add]
      exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
    · rw [e, UInt64.add_zero]
      exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  have gone : Impl.TradeRecords.topUp.empty t = true ↔ x.long = 0 ∧ x.short = 0 ∧ x.unpaid = 0 := by
    rw [t_is]
    change (r.2.lock == 0 && (x.long + x.short) == 0 && x.unpaid == 0) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, units]
    exact ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨flatLock h.1 h.2.1, h.1, h.2.1⟩, h.2.2⟩⟩
  have wrote := put_lock rows.size lt t.lock
  rw [is] at wrote
  have eq := Except.ok.inj run
  rw [recAt_eq] at eq
  change (if Impl.TradeRecords.topUp.empty t = true then (List.range 104).foldl (fun d k => d.set! (136 + j * 104 + k) 0)
    (OfferCall.put d (136 + j * 104) (.put Rec.Leg.lockedMmOff t.lock .nil)) else
      OfferCall.put d (136 + j * 104) (.put Rec.Leg.lockedMmOff t.lock .nil), t.s) = _ at eq
  have eq1 := congrArg Prod.fst eq
  have eq2 := congrArg Prod.snd eq
  dsimp only at eq1 eq2
  refine ⟨by rw [← eq2, t_is], ?_⟩
  have lock_is : t.lock = r.2.lock := by rw [t_is]
  have record : locked (recordOf key id x factor) t.lock = recordOf key id r.2 factor := by
    rw [lock_is, shape]
    rfl
  rw [record] at wrote
  have upd : Upd d d' j (leftOf key id factor (keep r.2)) := by
    rw [← eq1]
    have longs : r.2.long = x.long ∧ r.2.short = x.short ∧ r.2.unpaid = x.unpaid := by
      rw [shape]
      exact ⟨rfl, rfl, rfl⟩
    unfold keep
    rw [longs.1, longs.2.1, longs.2.2]
    by_cases e : x.long = 0 ∧ x.short = 0 ∧ x.unpaid = 0
    · rw [ite_eq_left (gone.mpr e), ite_eq_left e]
      exact wrote.trans (erased (wrote.size.trans rows.size) lt)
    · rw [ite_eq_right fun g => e (gone.mp g), ite_eq_right e]
      exact wrote
  refine ⟨rows.change nodup lt is upd, fun f g rd => ?_⟩
  have sum := sum_upd upd lt f
  rw [is, rd.new] at sum
  rw [sum]
  refine congrArg (sumRec f d + UInt64.toNat ·) ?_
  unfold keep
  by_cases e : r.2.long = 0 ∧ r.2.short = 0 ∧ r.2.unpaid = 0
  · rw [ite_eq_left e]
    have l0 : x.long = 0 := by
      have := e.1
      rwa [shape] at this
    have s0 : x.short = 0 := by
      have := e.2.1
      rwa [shape] at this
    have margins := fine.flat l0 s0
    refine Eq.trans ((rd.of noPosition).trans ?_) (rd.none r.2 (flatLock l0 s0) ?_ ?_).symm
    · rw [empty_position, rd.zero]
    · rw [shape]
      exact margins.1
    · rw [shape]
      exact margins.2
  · rw [ite_eq_right e]
    exact rd.new ..

/-! ### All traded positions -/

/-- What the portfolio holds in the traded markets after the top-up. -/
def rowsTop (done : List One) (ys : List Position) : List Row :=
  List.zipWith (fun z y => ⟨z.e.key, idAt z.e, keep y⟩) done ys

theorem rowsTop_ids : ∀ {done : List One} {ys : List Position}, ys.length = done.length →
    (rowsTop done ys).map (·.id) = done.map (idAt ·.e)
  | [], _, _ => by simp only [rowsTop, List.zipWith_nil_left, List.map_nil]
  | z :: done, [], h => absurd h.symm (Nat.succ_ne_zero _)
  | z :: done, y :: ys, h => by
    simp only [rowsTop, List.zipWith_cons_cons, List.map_cons]
    exact congrArg _ (rowsTop_ids (Nat.succ.inj h))

theorem topAll_length : ∀ {l : List Position} {p : Impl.TradeFill.Purse}, (topAll p l).2.length = l.length
  | [], _ => rfl
  | _ :: l, _ => congrArg (· + 1) (topAll_length (l := l))

theorem topAll_cons (free : UInt64) (x : Position) (l : List Position) :
    let r := Impl.TradeFill.topUp (loose free) x
    (topAll (loose free) (x :: l)).1.free = (topAll (loose r.1.free) l).1.free ∧
      (topAll (loose free) (x :: l)).2 = r.2 :: (topAll (loose r.1.free) l).2 := by
  have same := topAll_free (l := l) (p := (Impl.TradeFill.topUp (loose free) x).1)
    (q := loose (Impl.TradeFill.topUp (loose free) x).1.free) rfl
  exact ⟨same.1, congrArg _ same.2⟩

/-- What the top-up has done with the traded markets `done`, seen from the state `d` before it. -/
structure Topped (T M : ByteArray) (d d' : OfferCall.Done Impl.TradeRecords.St) (rowsA rowsB : List Row)
    (done : List One) (p q : Impl.TradeFill.Purse × List Position) : Prop where
  state : d'.state = { d.state with fT := p.1.free, fM := q.1.free }
  markets : d'.markets = d.markets
  taker : Rows T d'.taker (rowsA ++ rowsTop done p.2)
  maker : Rows M d'.maker (rowsB ++ rowsTop done q.2)
  sumA : ∀ f g, Reads f g → sumRec f d'.taker + (done.map fun z => (g z.v.a).toNat).sum =
    sumRec f d.taker + (p.2.map fun y => (g y).toNat).sum
  sumB : ∀ f g, Reads f g → sumRec f d'.maker + (done.map fun z => (g z.v.b).toNat).sum =
    sumRec f d.maker + (q.2.map fun y => (g y).toNat).sum

theorem both_free {s : Impl.TradeRecords.St} (x y : UInt64) :
    withFree true (withFree false s x) y = { s with fT := x, fM := y } := rfl

/-- **The top-up of all traded positions**, in the order of the markets. -/
theorem tops_ok (is : IsTrade h a b Good) {T M : ByteArray} {x : Query.Inputs (Fin n)} :
    ∀ {l : List (TrailEntry × Nat)} {done : List One} {d d' : OfferCall.Done Impl.TradeRecords.St}
    {rowsA rowsB : List Row}, (done.map fun z => (z.e, z.i)) = l.filter (fun p => h.traded x p.2) →
    Rows T d.taker (rowsA ++ done.map rowA) → Rows M d.maker (rowsB ++ done.map rowB) →
    ((rowsA ++ done.map rowA).map (·.id)).Nodup → ((rowsB ++ done.map rowB).map (·.id)).Nodup →
    (∀ z ∈ done, Fine z.v.a ∧ Fine z.v.b) → l.foldlM (h.topBoth Impl.TradeRecords.topUp x) d = .ok d' →
    Topped T M d d' rowsA rowsB done (topAll (loose d.state.fT) (done.map (·.v.a)))
      (topAll (loose d.state.fM) (done.map (·.v.b))) := by
  intro l
  induction l with
  | nil =>
    intro done d d' rowsA rowsB are ra rb _ _ _ run
    have none_ : done = [] := List.map_eq_nil_iff.mp are
    have eq := Except.ok.inj run
    subst none_ eq
    exact ⟨rfl, rfl, ra, rb, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨e, i⟩ := p
    intro done d d' rowsA rowsB are ra rb na nb fine run
    obtain ⟨d1, one, rest⟩ := ok_bind run
    unfold OfferCall.topBoth at one
    by_cases tr : h.traded x i = true
    · rw [List.filter_cons_of_pos (by exact tr)] at are
      obtain ⟨z, done, rfl, first, tail_⟩ := List.map_eq_cons_iff.mp are
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
      have now := fine z List.mem_cons_self
      simp only [tr, Bool.not_true, Bool.false_eq_true, ite_false, is.taker, is.maker, idOf_eq is] at one
      obtain ⟨⟨t, s⟩, oneA, one⟩ := ok_bind one
      obtain ⟨⟨m, s'⟩, oneB, one⟩ := ok_bind one
      have eq := Except.ok.inj one
      subst eq
      obtain ⟨sa, ta, wa⟩ := top_one ra na now.1 oneA
      obtain ⟨sb, tb, wb⟩ := top_one rb nb now.2 oneB
      have cutA := topAll_cons d.state.fT z.v.a (done.map (·.v.a))
      have cutB := topAll_cons d.state.fM z.v.b (done.map (·.v.b))
      have freeB : freeOf true s = d.state.fM := by rw [sa]; rfl
      rw [freeB] at sb tb wb
      dsimp only [freeOf] at sa ta wa sb tb wb cutA cutB
      rw [ite_eq_right Bool.false_ne_true] at sa ta wa
      generalize Impl.TradeFill.topUp (loose d.state.fT) z.v.a = ta' at *
      generalize Impl.TradeFill.topUp (loose d.state.fM) z.v.b = tb' at *
      have state : s' = { d.state with fT := ta'.1.free, fM := tb'.1.free } := by
        rw [sb, sa]
        exact both_free ..
      have next := ih (rowsA := rowsA ++ [⟨z.e.key, idAt z.e, keep ta'.2⟩])
        (rowsB := rowsB ++ [⟨z.e.key, idAt z.e, keep tb'.2⟩]) tail_
        (by simpa only [List.append_assoc, List.singleton_append] using ta)
        (by simpa only [List.append_assoc, List.singleton_append] using tb)
        (by simpa only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, rowA] using na)
        (by simpa only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons, rowB] using nb)
        (fun y hy => fine y (List.mem_cons_of_mem _ hy)) rest
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := next
      dsimp only at n1 n2 n3 n4 n5 n6
      rw [state] at n1 n3 n4 n5 n6
      dsimp only at n1 n3 n4 n5 n6
      rw [List.map_cons, List.map_cons]
      refine ⟨?_, n2, ?_, ?_, fun f g rd => ?_, fun f g rd => ?_⟩
      · rw [n1, cutA.1, cutB.1]
      · rw [cutA.2]
        simpa only [rowsTop, List.zipWith_cons_cons, List.append_assoc, List.singleton_append] using n3
      · rw [cutB.2]
        simpa only [rowsTop, List.zipWith_cons_cons, List.append_assoc, List.singleton_append] using n4
      · have h1 := wa f g rd
        have h2 := n5 f g rd
        rw [cutA.2]
        simp only [List.map_cons, List.sum_cons] at h2 ⊢
        omega
      · have h1 := wb f g rd
        have h2 := n6 f g rd
        rw [cutB.2]
        simp only [List.map_cons, List.sum_cons] at h2 ⊢
        omega
    · simp only [tr, Bool.not_false, ite_true] at one
      have eq := Except.ok.inj one
      subst eq
      rw [List.filter_cons_of_neg (by exact tr)] at are
      exact ih are ra rb na nb fine rest

end Percolator.Core.Proofs.TradeTops
