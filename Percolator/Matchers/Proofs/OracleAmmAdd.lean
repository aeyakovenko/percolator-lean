import Percolator.Matchers.Audit.OracleAmmAdd

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.OracleAmmAdd

open LeanSVM Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher.Plan Percolator.Matchers.Audit.OracleAmmAdd

theorem create_some {n p d c} (h : create n p d = some c) :
    c = ⟨n, p, d, [], false⟩ ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 8 := by
  unfold create at h
  split at h
  · rename_i r
    cases h
    exact ⟨rfl, UInt8.le_iff_toNat_le.mp r.1, UInt8.le_iff_toNat_le.mp r.2⟩
  · cases h

theorem add_some {c a m ad f c'} (h : add c a m ad f = some c') :
    c.usable = false ∧ limitsOk a = true ∧ marketOk c a m = true ∧ adapterOk c a m ad f = true ∧
    (∀ s ∈ c.markets, s.marketId ≠ a.marketId) ∧
    c' = { c with markets := c.markets ++ [slotOf a m ad f],
                  usable := c.markets.length + 1 == c.declared.toNat } := by
  unfold add at h
  split at h
  · rename_i r
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at r
    obtain ⟨⟨⟨⟨u, l⟩, mk⟩, adp⟩, fresh⟩ := r
    exact ⟨u, l, mk, adp, fresh, rfl⟩
  · cases h

theorem appends : ∀ c a m ad f c', add c a m ad f = some c' →
    c'.declared = c.declared ∧ c'.percProg = c.percProg ∧ c'.dex = c.dex ∧
      ∃ s, c'.markets = c.markets ++ [s] ∧ s.marketId = a.marketId := by
  intro c a m ad f c' h
  obtain ⟨_, _, _, _, _, rfl⟩ := add_some h
  exact ⟨rfl, rfl, rfl, _, rfl, rfl⟩

structure Inv (c : Build) : Prop where
  declared : 1 ≤ c.declared.toNat ∧ c.declared.toNat ≤ 8
  count    : if c.usable then c.markets.length = c.declared.toNat
             else c.markets.length < c.declared.toNat
  nodup    : (c.markets.map (·.marketId)).Nodup
  checked  : ∀ s ∈ c.markets, Checked c s

theorem inv {c : Build} (h : Reached c) : Inv c := by
  induction h with
  | created h =>
    obtain ⟨rfl, lo, hi⟩ := create_some h
    exact ⟨⟨lo, hi⟩, by simp; omega, by simp, by simp⟩
  | @added c a m ad f c' _ h ih =>
    obtain ⟨u, l, mk, adp, fresh, rfl⟩ := add_some h
    have less : c.markets.length < c.declared.toNat := by simpa [u] using ih.count
    refine ⟨ih.declared, ?_, ?_, ?_⟩
    · dsimp only
      split
      · rename_i e
        simpa using e
      · rename_i e
        rw [beq_iff_eq] at e
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih.nodup, by simp, ?_⟩
      intro x hx y hy same
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact fresh s hs (same.trans hy)
    · intro s hs
      rcases List.mem_append.mp hs with old | new
      · exact ih.checked s old
      · rw [List.mem_singleton] at new
        exact ⟨a, m, ad, f, l, mk, adp, new⟩

theorem addPromises : AddPromises where
  complete c h u := by
    have i := inv h
    have n : c.markets.length = c.declared.toNat := by simpa [u] using i.count
    exact ⟨n, n ▸ i.declared.1, n ▸ i.declared.2, i.nodup⟩
  checked c h := (inv h).checked
  missing c h u := by simpa [u] using (inv h).count
  closed c a m ad f u := by simp [add, u]
  appends := appends

theorem plainOnly : PlainOnly := by
  intro c a m ad f c' h
  obtain ⟨_, l, _, ok, _, _⟩ := add_some h
  unfold adapterOk at ok
  unfold limitsOk at l
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok l
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨flags, alpha⟩, _⟩, market⟩, type⟩, key⟩, _⟩, _⟩, _⟩ := ok
  exact ⟨flags, alpha, type, l.1.1.1.1.1.1.1, market, key⟩

end Percolator.Matchers.Proofs.OracleAmmAdd
