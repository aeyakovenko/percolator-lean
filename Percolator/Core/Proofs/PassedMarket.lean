import LeanSVM.Verify.QueryTrailingDecode

/-! A market is found among the accounts after the first `n` exactly when it is passed there and no account up to it is
passed twice. -/
namespace Percolator.Core.Proofs.PassedMarket
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}

/-- The account `i` was not passed before. -/
abbrev Fresh (ms : List TxAccMeta) (i : Nat) (h : i < ms.length) : Prop := ms[i].key ∉ (ms.take i).map (·.key)

private theorem entries_cons {n : Nat} (h : n < ms.length) :
    trailingEntries c ms sg n = trailingEntry c ms sg ⟨n, h⟩ :: trailingEntries c ms sg (n + 1) := by
  unfold trailingEntries
  rw [List.drop_eq_getElem_cons (by simpa using h), List.map_cons, List.getElem_finRange]
  rfl

private theorem entries_nil {n : Nat} (h : ms.length ≤ n) : trailingEntries c ms sg n = [] := by
  unfold trailingEntries
  rw [List.drop_eq_nil_of_le (by simpa using h)]
  rfl

theorem find_iff {key : Pubkey} {missing dupErr : UInt64} {e : TrailEntry} : ∀ {n : Nat},
    findEval key missing dupErr (trailingEntries c ms sg n) = .ok e ↔
      ∃ j : Fin ms.length, n ≤ j.val ∧ e = trailingEntry c ms sg j ∧ ms[j].key = key ∧
        ∀ i (h : i < ms.length), n ≤ i → i ≤ j.val → Fresh ms i h := by
  intro n
  induction gap : ms.length - n generalizing n with
  | zero =>
    rw [entries_nil (by omega)]
    refine ⟨nofun, ?_⟩
    rintro ⟨j, after, -⟩
    have := j.isLt
    omega
  | succ gap ih =>
    have h : n < ms.length := by omega
    rw [entries_cons h, findEval]
    by_cases twice : (trailingEntry c ms sg ⟨n, h⟩).dup = true
    · rw [ite_eq_left twice]
      refine ⟨nofun, ?_⟩
      rintro ⟨j, after, -, -, fresh⟩
      exact absurd (of_decide_eq_true twice) (fresh n h (Nat.le_refl _) after)
    · rw [ite_eq_right twice]
      have first : Fresh ms n h := fun again => twice (decide_eq_true again)
      by_cases here : (trailingEntry c ms sg ⟨n, h⟩).key = key
      · rw [ite_eq_left here]
        constructor
        · rintro ⟨⟩
          refine ⟨⟨n, h⟩, Nat.le_refl _, rfl, here, fun i hi low high => ?_⟩
          obtain rfl : i = n := Nat.le_antisymm high low
          exact first
        · rintro ⟨j, after, rfl, is, fresh⟩
          rcases Nat.eq_or_lt_of_le after with same | later
          · subst same
            rfl
          · refine absurd ?_ (fresh j.val j.isLt after (Nat.le_refl _))
            refine List.mem_map.mpr ⟨ms[n], List.mem_take_iff_getElem.mpr ⟨n, by omega, rfl⟩, ?_⟩
            exact here.trans is.symm
      · rw [ite_eq_right here, ih (by omega)]
        constructor
        · rintro ⟨j, after, same, is, fresh⟩
          refine ⟨j, by omega, same, is, fun i hi low high => ?_⟩
          rcases Nat.eq_or_lt_of_le low with same | later
          · subst same
            exact first
          · exact fresh i hi later high
        · rintro ⟨j, after, same, is, fresh⟩
          rcases Nat.eq_or_lt_of_le after with now | later
          · subst now
            exact absurd is here
          · exact ⟨j, later, same, is, fun i hi low high => fresh i hi (by omega) high⟩

private theorem unique_of_fresh : ∀ {k : Nat}, k ≤ ms.length → (∀ i (h : i < ms.length), i < k → Fresh ms i h) →
    ((ms.take k).map (·.key)).Nodup
  | 0, _, _ => List.nodup_nil
  | k + 1, long, fresh => by
    rw [List.take_succ_eq_append_getElem (by omega), List.map_append]
    refine List.nodup_append.mpr ⟨unique_of_fresh (by omega) fun i h small => fresh i h (by omega),
      List.pairwise_singleton _ _, fun a ha b hb same => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    exact fresh k (by omega) (Nat.lt_succ_self k) (same ▸ ha)

private theorem fresh_of_unique {k i : Nat} (u : ((ms.take k).map (·.key)).Nodup) (h : i < ms.length) (small : i < k) :
    Fresh ms i h := by
  intro again
  obtain ⟨m, hm, same⟩ := List.mem_map.mp again
  obtain ⟨a, ha, rfl⟩ := List.mem_take_iff_getElem.mp hm
  have size : ((ms.take k).map (·.key)).length = min k ms.length := by
    rw [List.length_map, List.length_take]
  have ne := List.pairwise_iff_getElem.mp u a i (by omega) (by omega) (by omega)
  simp only [List.getElem_map, List.getElem_take] at ne
  exact ne same

/-- In the words of the promise. -/
theorem passed_iff {n : Nat} {key : Pubkey} (u : ((ms.take n).map (·.key)).Nodup) :
    (∃ front m rest, ms = front ++ m :: rest ∧ n ≤ front.length ∧ m.key = key ∧
      ((front ++ [m]).map (·.key)).Nodup) ↔
    ∃ j : Fin ms.length, n ≤ j.val ∧ ms[j].key = key ∧
      ∀ i (h : i < ms.length), n ≤ i → i ≤ j.val → Fresh ms i h := by
  constructor
  · rintro ⟨front, m, rest, rfl, long, is, single⟩
    refine ⟨⟨front.length, by simp⟩, long, by simpa using is, fun i h _ high => ?_⟩
    refine fresh_of_unique (k := front.length + 1) ?_ h (Nat.lt_succ_of_le high)
    have cut : (front ++ m :: rest).take (front.length + 1) = front ++ [m] := by
      simp [List.take_append, List.take_of_length_le]
    rw [cut]
    exact single
  · rintro ⟨j, after, is, fresh⟩
    refine ⟨ms.take j.val, ms[j], ms.drop (j.val + 1), ?_, ?_, is, ?_⟩
    · exact (List.take_append_drop j.val ms).symm.trans (congrArg _ (List.drop_eq_getElem_cons j.isLt))
    · rw [List.length_take]
      have := j.isLt
      omega
    · have cut : ms.take j.val ++ [ms[j]] = ms.take (j.val + 1) := (List.take_succ_eq_append_getElem j.isLt).symm
      rw [cut]
      refine unique_of_fresh (Nat.succ_le_of_lt j.isLt) fun i h small => ?_
      by_cases low : i < n
      · exact fresh_of_unique u h low
      · exact fresh i h (by omega) (by omega)

end Percolator.Core.Proofs.PassedMarket
