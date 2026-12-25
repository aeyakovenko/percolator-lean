/-! # Filling the oldest first: what the older ones got is all there was, or all that they lacked -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers

/-- The sum over the places that pass `q`. -/
def over (q : Nat → Bool) (f : Nat → Nat) (l : List Nat) : Nat := (l.map fun i => if q i then f i else 0).sum

theorem over_congr {q r : Nat → Bool} {f g : Nat → Nat} {l : List Nat}
    (h : ∀ i ∈ l, (if q i then f i else 0) = if r i then g i else 0) : over q f l = over r g l := by
  unfold over
  rw [List.map_congr_left h]

theorem over_cons (q : Nat → Bool) (f : Nat → Nat) (a : Nat) (l : List Nat) :
    over q f (a :: l) = (if q a then f a else 0) + over q f l := by
  simp [over]

/-- Taking one place out of a list without doubles. -/
theorem over_split {q : Nat → Bool} {f : Nat → Nat} : ∀ {l : List Nat} {m : Nat}, l.Nodup → m ∈ l → q m = true →
    over q f l = over (fun i => q i && i != m) f l + f m
  | [], _, _, member, _ => by cases member
  | a :: l, m, nodup, member, qm => by
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    by_cases same : a = m
    · subst same
      have : over q f l = over (fun i => q i && i != a) f l := by
        refine over_congr fun i member => ?_
        have : i ≠ a := fun h => fresh (h ▸ member)
        simp [this]
      rw [over_cons, over_cons, this]
      simp [qm]
      omega
    · have member : m ∈ l := (List.mem_cons.mp member).resolve_left fun h => same h.symm
      rw [over_cons, over_cons, over_split rest member qm]
      have : (a != m) = true := by simp [same]
      simp only [this, Bool.and_true]
      omega

/-- The place with the largest key, among those that pass `q`. -/
theorem largest (q : Nat → Bool) (key : Nat → Nat) : ∀ l : List Nat, (∃ i ∈ l, q i = true) →
    ∃ m ∈ l, q m = true ∧ ∀ i ∈ l, q i = true → key i ≤ key m
  | [], h => by
    obtain ⟨i, member, _⟩ := h
    cases member
  | a :: l, h => by
    by_cases rest : ∃ i ∈ l, q i = true
    · obtain ⟨m, member, qm, most⟩ := largest q key l rest
      by_cases better : q a = true ∧ key m ≤ key a
      · refine ⟨a, List.mem_cons_self, better.1, fun i mi qi => ?_⟩
        rcases List.mem_cons.mp mi with rfl | mi
        · exact Nat.le_refl _
        · exact Nat.le_trans (most i mi qi) better.2
      · refine ⟨m, List.mem_cons_of_mem _ member, qm, fun i mi qi => ?_⟩
        rcases List.mem_cons.mp mi with rfl | mi
        · exact Nat.le_of_lt (Nat.lt_of_not_le fun h => better ⟨qi, h⟩)
        · exact most i mi qi
    · obtain ⟨i, mi, qi⟩ := h
      have qa : q a = true := by
        rcases List.mem_cons.mp mi with rfl | mi
        · exact qi
        · exact absurd ⟨i, mi, qi⟩ rest
      refine ⟨a, List.mem_cons_self, qa, fun j mj qj => ?_⟩
      rcases List.mem_cons.mp mj with rfl | mj
      · exact Nat.le_refl _
      · exact absurd ⟨j, mj, qj⟩ rest

/-- The sum of what the places below the key `bound` lack. -/
def below (key a : Nat → Nat) (l : List Nat) (bound : Nat) : Nat := over (fun i => decide (key i < bound)) a l

/-- Each place, in the order of the keys, gets what it lacks of what the ones before it left of `E`. Those below a key
got all of `E`, or all that they lacked. -/
theorem greedy {key a : Nat → Nat} {l : List Nat} (nodup : l.Nodup) (E : Nat)
    (distinct : ∀ i ∈ l, ∀ j ∈ l, key i = key j → a i ≠ 0 → a j ≠ 0 → i = j) (bound : Nat) :
    below key (fun i => min (a i) (E - below key a l (key i))) l bound = min E (below key a l bound) := by
  -- places that lack nothing get nothing: count only the others
  generalize count : (l.filter fun i => decide (key i < bound) && a i != 0).length = n
  induction n using Nat.strongRecOn generalizing bound with
  | ind n ih =>
    by_cases any : ∃ i ∈ l, (decide (key i < bound) && a i != 0) = true
    · obtain ⟨m, member, qm, most⟩ := largest _ key l any
      have qm' : key m < bound ∧ a m ≠ 0 := by simpa using qm
      -- below `bound` is below `key m`, and `m`
      have split (f : Nat → Nat) (zero : ∀ i, a i = 0 → f i = 0) :
          below key f l bound = below key f l (key m) + f m := by
        have first := over_split (q := fun i => decide (key i < bound)) (f := f) nodup member (by simpa using qm'.1)
        unfold below
        rw [first]
        congr 1
        refine over_congr fun i mi => ?_
        by_cases none : a i = 0
        · simp [zero i none]
        by_cases isM : i = m
        · simp [isM]
        have : (decide (key i < bound) && i != m) = decide (key i < key m) := by
          have other : key i ≠ key m := fun h => isM (distinct i mi m member h none qm'.2)
          by_cases low : key i < bound
          · have := most i mi (by simp [low, none])
            have lt : key i < key m := by omega
            simp [low, isM, lt]
          · have high : ¬ key i < key m := by omega
            simp [low, high]
        rw [this]
      have smaller : (l.filter fun i => decide (key i < key m) && a i != 0).length < n := by
        rw [← count]
        have sub : (l.filter fun i => decide (key i < key m) && a i != 0) =
            (l.filter fun i => decide (key i < bound) && a i != 0).filter fun i => decide (key i < key m) := by
          rw [List.filter_filter]
          refine List.filter_congr fun i _ => ?_
          by_cases low : key i < key m
          · have : key i < bound := Nat.lt_trans low qm'.1
            simp [low, this]
          · simp [low]
        rw [sub]
        refine List.length_filter_lt_length_iff_exists.mpr ⟨m, List.mem_filter.mpr ⟨member, qm⟩, ?_⟩
        simp
      have before := ih _ smaller (key m) rfl
      rw [split _ (fun i h => by rw [h, Nat.zero_min]), split a (fun _ h => h), before]
      omega
    · have none (f : Nat → Nat) (zero : ∀ i, a i = 0 → f i = 0) : below key f l bound = 0 := by
        unfold below over
        refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x member => ?_
        obtain ⟨i, mi, rfl⟩ := List.mem_map.mp member
        split
        · rename_i low
          exact zero i (Classical.byContradiction fun h => any ⟨i, mi, by simp_all⟩)
        · rfl
      rw [none _ (fun i h => by rw [h, Nat.zero_min]), none a (fun _ h => h), Nat.min_zero]

end Percolator.Proofs.Keepers
