import Percolator.Core.Proofs.TradeTable

/-!
# The position table after all fills, and after the top-up

`Rows d₀ d rows`: the portfolio `d` is the portfolio `d₀`, but for the markets in `rows`. Of each of these it holds the
listed position, or none. Every step of Op 11 and Op 23 on a table keeps this (`Rows.fill`, `Rows.top`), and
`sumRec` follows what each step does to a sum over the records.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeRows

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.OfferCall (OfferCall)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeRecords (holdings positionWords)
open Percolator.Core.Proofs.TradeTable
open Percolator.Core.Proofs.TradeDone (positionOf)

/-- What a portfolio holds in one of the traded markets now. `none`: no record. -/
structure Row where
  (key : Pubkey) (id : UInt64) (now : Option Position)

/-- The record of position `y` in this market. -/
def recordOf (key : Pubkey) (id : UInt64) (y : Position) (factor : UInt64) : Rec.Leg :=
  { filled (opened noPosition id key) y with factor := factor }

/-- What `d` holds in this market. -/
def Row.In (r : Row) (d : ByteArray) : Prop :=
  match r.now with
  | some y => ∃ j < 8, ∃ factor, positionIn d j = recordOf r.key r.id y factor
  | none => ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId ≠ r.id

/-- A portfolio as every operation leaves it: a free place is all zeros, and no market is held twice. -/
structure Good (d : ByteArray) : Prop where
  size : d.size = 968
  free : ∀ j < 8, (positionIn d j).active = 0 → positionIn d j = noPosition
  once : ∀ i < 8, ∀ j < 8, (positionIn d i).active ≠ 0 → (positionIn d j).active ≠ 0 →
    (positionIn d i).marketId = (positionIn d j).marketId → i = j

structure Rows (d₀ d : ByteArray) (rows : List Row) : Prop extends Good d where
  head : ∀ i < 136, byteArrayRead d i = byteArrayRead d₀ i
  each : ∀ r ∈ rows, r.In d
  /-- The other markets, record for record. -/
  rest : ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId ∉ rows.map (·.id) →
    positionIn d₀ j = positionIn d j
  kept : ∀ j < 8, (positionIn d₀ j).active ≠ 0 → (positionIn d₀ j).marketId ∉ rows.map (·.id) →
    positionIn d j = positionIn d₀ j

theorem Rows.nil {d : ByteArray} (good : Good d) : Rows d d [] :=
  ⟨good, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ### Sums over the records -/

def sumRec (f : Rec.Leg → UInt64) (d : ByteArray) : Nat := ((List.range 8).map fun j => (f (positionIn d j)).toNat).sum

theorem sum_one {g g' : Nat → Nat} {j : Nat} (same : ∀ k, k ≠ j → g' k = g k) : ∀ n, j < n →
    ((List.range n).map g').sum + g j = ((List.range n).map g).sum + g' j := by
  have below : ∀ n, n ≤ j → ((List.range n).map g').sum = ((List.range n).map g).sum := by
    intro n h
    refine congrArg List.sum (List.map_congr_left fun k hk => same k ?_)
    have := List.mem_range.mp hk
    omega
  intro n
  induction n with
  | zero => exact fun h => absurd h (Nat.not_lt_zero j)
  | succ n ih =>
    intro h
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    by_cases e : j = n
    · subst e
      rw [below j (Nat.le_refl j)]
      omega
    · have := ih (by omega)
      rw [same n (Ne.symm e)]
      omega

theorem sum_upd {d d' : ByteArray} {j : Nat} {l : Rec.Leg} (upd : Upd d d' j l) (lt : j < 8) (f : Rec.Leg → UInt64) :
    sumRec f d' + (f (positionIn d j)).toNat = sumRec f d + (f l).toNat := by
  have := sum_one (g := fun k => (f (positionIn d k)).toNat) (g' := fun k => (f (positionIn d' k)).toNat) (j := j)
    (fun k ne => by rw [upd.others k ne]) 8 lt
  rw [upd.now] at this
  exact this

/-! ### What is held in one market -/

/-- The position of `d` in the market with this number, zeros if it has none. -/
def held (d : ByteArray) (id : UInt64) : Position :=
  match (List.range 8).find? fun j => (positionIn d j).active != 0 && (positionIn d j).marketId == id with
  | some j => positionOf (positionIn d j)
  | none => ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem held_some {d : ByteArray} (good : Good d) {id : UInt64} {j : Nat} (lt : j < 8)
    (used : (positionIn d j).active ≠ 0) (is : (positionIn d j).marketId = id) :
    held d id = positionOf (positionIn d j) := by
  unfold held
  split
  · next i first =>
    have at_ := List.find?_some first
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at at_
    rw [good.once i (List.mem_range.mp (List.mem_of_find?_eq_some first)) j lt at_.1 used (at_.2.trans is.symm)]
  · next no =>
    have := List.find?_eq_none.mp no j (List.mem_range.mpr lt)
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at this
    exact absurd ⟨used, is⟩ this

theorem held_none {d : ByteArray} {id : UInt64}
    (no : ∀ j < 8, (positionIn d j).active ≠ 0 → (positionIn d j).marketId ≠ id) :
    held d id = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  unfold held
  split
  · next i first =>
    have at_ := List.find?_some first
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at at_
    exact absurd at_.2 (no i (List.mem_range.mp (List.mem_of_find?_eq_some first)) at_.1)
  · rfl

/-- A market that has not had its turn holds what it held before. -/
theorem Rows.untouched {d₀ d : ByteArray} {rows : List Row} (h : Rows d₀ d rows) (good : Good d₀) {id : UInt64}
    (new : id ∉ rows.map (·.id)) : held d id = held d₀ id := by
  by_cases any : ∃ j, j < 8 ∧ (positionIn d j).active ≠ 0 ∧ (positionIn d j).marketId = id
  · obtain ⟨j, lt, used, is⟩ := any
    have same := h.rest j lt used (by rwa [is])
    rw [held_some h.toGood lt used is]
    rw [← same] at used is ⊢
    exact (held_some good lt used is).symm
  · rw [held_none fun j lt used is => any ⟨j, lt, used, is⟩]
    refine (held_none fun j lt used is => ?_).symm
    have same := h.kept j lt used (by rwa [is])
    rw [← same] at used is
    exact any ⟨j, lt, used, is⟩

/-! ### One fill -/

theorem opened_position (id : UInt64) (key : Pubkey) :
    positionOf (opened noPosition id key) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  have flat : ¬ SIDE_FLAT = SIDE_LONG ∧ ¬ SIDE_FLAT = SIDE_SHORT := by decide
  change (⟨if SIDE_FLAT = SIDE_LONG then 0 else 0, if SIDE_FLAT = SIDE_SHORT then 0 else 0, 0, 0, 0, 0, 0⟩ :
    Position) = _
  rw [ite_eq_right flat.1, ite_eq_right flat.2]

theorem filled_same {l : Rec.Leg} {id : UInt64} {key : Pubkey} (is : l.marketId = id) (of : l.market = key)
    (y : Position) : filled l y = recordOf key id y l.factor := by
  subst is of
  rfl

theorem recordOf_used (key : Pubkey) (id : UInt64) (y : Position) (factor : UInt64) :
    (recordOf key id y factor).active ≠ 0 := by
  change (1 : UInt8) ≠ 0
  decide

/-- One place got a record of a market that no other place has. -/
theorem Rows.put {d₀ d d' : ByteArray} {rows : List Row} (h : Rows d₀ d rows) {key : Pubkey} {id : UInt64}
    {y : Position} {factor : UInt64} (new : id ∉ rows.map (·.id)) {j : Nat} (lt : j < 8)
    (upd : Upd d d' j (recordOf key id y factor))
    (was : (positionIn d j).active = 0 ∨ (positionIn d j).marketId = id)
    (only : ∀ k < 8, k ≠ j → (positionIn d k).active ≠ 0 → (positionIn d k).marketId ≠ id) :
    Rows d₀ d' (rows ++ [⟨key, id, some y⟩]) := by
  have ids : (rows ++ [(⟨key, id, some y⟩ : Row)]).map (·.id) = rows.map (·.id) ++ [id] := by simp
  have used := recordOf_used key id y factor
  have is : (recordOf key id y factor).marketId = id := rfl
  refine ⟨⟨upd.size.trans h.size, fun k hk free => ?_, fun a ha b hb ua ub same => ?_⟩,
    fun i hi => (upd.head i hi).trans (h.head i hi), fun r mem => ?_, fun k hk u out => ?_, fun k hk u out => ?_⟩
  · by_cases e : k = j
    · subst e
      rw [upd.now] at free
      exact absurd free used
    · rw [upd.others k e] at free ⊢
      exact h.free k hk free
  · by_cases ea : a = j
    · by_cases eb : b = j
      · exact ea.trans eb.symm
      · subst ea
        rw [upd.now, upd.others b eb, is] at same
        rw [upd.others b eb] at ub
        exact absurd same.symm (only b hb eb ub)
    · by_cases eb : b = j
      · subst eb
        rw [upd.now, upd.others a ea, is] at same
        rw [upd.others a ea] at ua
        exact absurd same (only a ha ea ua)
      · rw [upd.others a ea] at ua same
        rw [upd.others b eb] at ub same
        exact h.once a ha b hb ua ub same
  · rcases List.mem_append.mp mem with old | now
    · have other : r.id ≠ id := fun e => new (e ▸ List.mem_map_of_mem old)
      have was_in := h.each r old
      unfold Row.In at was_in ⊢
      split at was_in
      · next x some_ =>
        obtain ⟨k, hk, other_, eq⟩ := was_in
        have ne : k ≠ j := by
          rintro rfl
          rw [eq] at was
          exact was.elim (fun free => recordOf_used _ _ _ _ free) other
        exact ⟨k, hk, other_, (upd.others k ne).trans eq⟩
      · next none_ =>
        intro k hk u
        by_cases e : k = j
        · subst e
          rw [upd.now, is]
          exact other.symm
        · rw [upd.others k e] at u ⊢
          exact was_in k hk u
    · rw [List.mem_singleton.mp now]
      exact ⟨j, lt, factor, upd.now⟩
  · rw [ids, List.mem_append, List.mem_singleton, not_or] at out
    by_cases e : k = j
    · subst e
      rw [upd.now, is] at out
      exact absurd rfl out.2
    · rw [upd.others k e] at u out ⊢
      exact h.rest k hk u out.1
  · rw [ids, List.mem_append, List.mem_singleton, not_or] at out
    have still := h.kept k hk u out.1
    by_cases e : k = j
    · subst e
      rw [still] at was
      exact absurd was (not_or.mpr ⟨u, out.2⟩)
    · exact (upd.others k e).trans still

/-- `f` reads from a record the number `g` of its position. -/
structure Reads (f : Rec.Leg → UInt64) (g : Position → UInt64) : Prop where
  of : ∀ l, f l = g (positionOf l)
  new : ∀ k i y factor, f (recordOf k i y factor) = g y
  none : ∀ y, y.lock = 0 → y.mm = 0 → y.im = 0 → g y = 0

theorem Reads.zero {f : Rec.Leg → UInt64} {g : Position → UInt64} (r : Reads f g) : g ⟨0, 0, 0, 0, 0, 0, 0⟩ = 0 :=
  r.none _ rfl rfl rfl

theorem reads_lock : Reads (·.lockedMm) (·.lock) := ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ h _ _ => h⟩
theorem reads_mm : Reads (·.cachedMm) (·.mm) := ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ h _ => h⟩
theorem reads_im : Reads (·.cachedIm) (·.im) := ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ h => h⟩

theorem empty_position : positionOf noPosition = ⟨0, 0, 0, 0, 0, 0, 0⟩ := opened_position 0 Pubkey.zero

section Fill
variable {n : Nat} {len : UInt64} {la lr lm ll : Nat} {α M P L A γ σ o ρ τ φ π μ κ : Type}
  {h : OfferCall n len la lr lm ll α M P L A γ σ o ρ τ φ π μ κ} {a : Fin n}

/-- **One fill on one table**: the fill sees the position that was held before the call, and its result is the
position held now. -/
theorem Rows.fill {d₀ d t : ByteArray} {rows : List Row} (rs : Rows d₀ d rows) (good : Good d₀) {key : Pubkey}
    {id : UInt64} (new : id ∉ rows.map (·.id)) {j : Nat} (ok : h.place (holdings a) d id key = .ok (j, t)) :
    positionOf (positionIn t j) = held d₀ id ∧ j < 8 ∧ t.size = 968 ∧
    ∀ y : Position, let d' := OfferCall.put t (136 + j * 104) (positionWords y)
      Rows d₀ d' (rows ++ [⟨key, id, some y⟩]) ∧
      ∀ f g, Reads f g → sumRec f d' + (g (held d₀ id)).toNat = sumRec f d + (g y).toNat := by
  rw [← rs.untouched good new]
  rcases placed rs.size ok with ⟨found, rfl⟩ | ⟨none_, lt, free, upd⟩
  · obtain ⟨lt, used, is, of⟩ := find_some found
    have now := held_some rs.toGood lt used is
    refine ⟨now.symm, lt, rs.size, fun y => ?_⟩
    have upd := put_position rs.size lt y
    rw [filled_same is of] at upd
    refine ⟨rs.put new lt upd (.inr is) fun k hk ne u same => ne (rs.once k hk j lt u used (same.trans is.symm)),
      fun f g r => ?_⟩
    have := sum_upd upd lt f
    rwa [r.new, r.of (positionIn _ j), ← now] at this
  · have no := find_none none_
    have zero := rs.free j lt free
    rw [zero] at upd
    have now := held_none no
    refine ⟨by rw [upd.now, now, opened_position], lt, upd.size.trans rs.size, fun y => ?_⟩
    have two := put_position (upd.size.trans rs.size) lt y
    rw [upd.now] at two
    have both := upd.trans two
    refine ⟨rs.put new lt both (.inl free) fun k hk _ u => no k hk u, fun f g r => ?_⟩
    have := sum_upd both lt f
    rw [zero, r.of noPosition, empty_position, r.zero] at this
    rw [now, r.zero]
    refine this.trans ?_
    rw [← r.new key id y]
    rfl

/-! ### The top-up -/

theorem find_there {d : ByteArray} (good : Good d) {key : Pubkey} {id : UInt64} {y : Position} {factor : UInt64}
    {j : Nat} (lt : j < 8) (is : positionIn d j = recordOf key id y factor) : h.find (holdings a) d id key = .ok (some j) := by
  cases found : h.find (holdings a) d id key with
  | error e =>
    unfold OfferCall.find at found
    split at found
    · cases found
    · next i first =>
      split at found
      · cases found
      · next wrong =>
        have at_ := List.find?_some first
        rw [Bool.and_eq_true, inUse_iff, beq_iff_eq, TradeTable.id_eq] at at_
        have same := good.once i (List.mem_range.mp (List.mem_of_find?_eq_some first)) j lt at_.1 (by
          rw [is]
          exact recordOf_used _ _ _ _) (by
          rw [is]
          exact at_.2)
        rw [beq_iff_eq, key_eq, same, is] at wrong
        exact absurd rfl wrong
  | ok r =>
    cases r with
    | none =>
      have := find_none found j lt
      rw [is] at this
      exact absurd rfl (this (recordOf_used _ _ _ _))
    | some i =>
      obtain ⟨li, used, id_, -⟩ := find_some found
      have same := good.once i li j lt used (by
        rw [is]
        exact recordOf_used _ _ _ _) (by
        rw [is]
        exact id_)
      rw [same]
end Fill

/-- What stands in a place that holds this position, or nothing. -/
def leftOf (key : Pubkey) (id : UInt64) (factor : UInt64) : Option Position → Rec.Leg
  | some y => recordOf key id y factor
  | none => noPosition

/-- The record of one traded market got other numbers, or was erased. The other markets stay. -/
theorem Rows.change {d₀ d d' : ByteArray} {A B : List Row} {key : Pubkey} {id : UInt64} {x : Position}
    {now : Option Position} (h : Rows d₀ d (A ++ ⟨key, id, some x⟩ :: B))
    (nodup : ((A ++ (⟨key, id, some x⟩ : Row) :: B).map (·.id)).Nodup) {j : Nat} (lt : j < 8)
    {factor : UInt64} (is : positionIn d j = recordOf key id x factor)
    (upd : Upd d d' j (leftOf key id factor now)) :
    Rows d₀ d' (A ++ ⟨key, id, now⟩ :: B) := by
  have ids : (A ++ (⟨key, id, now⟩ : Row) :: B).map (·.id) = (A ++ (⟨key, id, some x⟩ : Row) :: B).map (·.id) := by
    simp only [List.map_append, List.map_cons]
  have was_used : (positionIn d j).active ≠ 0 := by
    rw [is]
    exact recordOf_used _ _ _ _
  have was_id : (positionIn d j).marketId = id := by
    rw [is]
    rfl
  have listed : id ∈ (A ++ (⟨key, id, some x⟩ : Row) :: B).map (·.id) := by simp
  have gone : noPosition.active = 0 := rfl
  -- whatever stands in place `j` now, if it is in use it is of this market
  have now_id : (positionIn d' j).active ≠ 0 → (positionIn d' j).marketId = id := by
    rw [upd.now]
    cases now with
    | some y => exact fun _ => rfl
    | none => exact fun u => absurd gone u
  refine ⟨⟨upd.size.trans h.size, fun k hk free => ?_, fun p hp q hq up uq same => ?_⟩,
    fun i hi => (upd.head i hi).trans (h.head i hi), fun r mem => ?_, fun k hk u out => ?_, fun k hk u out => ?_⟩
  · by_cases e : k = j
    · subst e
      rw [upd.now] at free ⊢
      cases now with
      | some y => exact absurd free (recordOf_used _ _ _ _)
      | none => rfl
    · rw [upd.others k e] at free ⊢
      exact h.free k hk free
  · by_cases ep : p = j
    · by_cases eq : q = j
      · exact ep.trans eq.symm
      · subst ep
        have := now_id up
        rw [upd.others q eq] at uq same
        exact absurd (h.once q hq p hp uq was_used (same.symm.trans (this.trans was_id.symm))) eq
    · by_cases eq : q = j
      · subst eq
        have := now_id uq
        rw [upd.others p ep] at up same
        exact absurd (h.once p hp q hq up was_used (same.trans (this.trans was_id.symm))) ep
      · rw [upd.others p ep] at up same
        rw [upd.others q eq] at uq same
        exact h.once p hp q hq up uq same
  · have split_ : r = ⟨key, id, now⟩ ∨ r ∈ A ++ (⟨key, id, some x⟩ : Row) :: B ∧ r.id ≠ id := by
      rw [List.map_append, List.map_cons, List.nodup_append] at nodup
      obtain ⟨-, nb, apart⟩ := nodup
      rcases List.mem_append.mp mem with m | m
      · exact .inr ⟨List.mem_append_left _ m, apart _ (List.mem_map_of_mem m) _ List.mem_cons_self⟩
      · rcases List.mem_cons.mp m with m | m
        · exact .inl m
        · exact .inr ⟨List.mem_append_right _ (List.mem_cons_of_mem _ m),
            fun e => (List.nodup_cons.mp nb).1 (List.mem_map.mpr ⟨r, m, e⟩)⟩
    rcases split_ with rfl | ⟨old, other⟩
    · unfold Row.In
      cases now with
      | some y => exact ⟨j, lt, factor, upd.now⟩
      | none =>
        intro k hk u same
        have ne : k ≠ j := by
          rintro rfl
          rw [upd.now] at u
          exact u gone
        rw [upd.others k ne] at u same
        exact ne (h.once k hk j lt u was_used (same.trans was_id.symm))
    · have was_in := h.each r old
      unfold Row.In at was_in ⊢
      split at was_in
      · obtain ⟨k, hk, other_, eq⟩ := was_in
        have ne : k ≠ j := by
          rintro rfl
          rw [eq] at was_id
          exact other was_id
        exact ⟨k, hk, other_, (upd.others k ne).trans eq⟩
      · intro k hk u
        by_cases e : k = j
        · subst e
          rw [now_id u]
          exact other.symm
        · rw [upd.others k e] at u ⊢
          exact was_in k hk u
  · rw [ids] at out
    have ne : k ≠ j := by
      rintro rfl
      rw [now_id u] at out
      exact out listed
    rw [upd.others k ne] at u out ⊢
    exact h.rest k hk u out
  · rw [ids] at out
    have still := h.kept k hk u out
    have ne : k ≠ j := by
      rintro rfl
      rw [← still, was_id] at out
      exact out listed
    exact (upd.others k ne).trans still

end Percolator.Core.Proofs.TradeRows
