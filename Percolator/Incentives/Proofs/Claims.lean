import Percolator.Incentives.Proofs.Epoch

/-!
# Percolator.Incentives.Proofs.Claims

What a row of claims mints is in the pools' totals, so the claims of an epoch are within the schedule.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

instance (c : Chain) (pid k : Pubkey) : Decidable (PoolIn c pid k) := by
  unfold PoolIn IsRecord
  infer_instance

/-- What the pool `k` has minted, 0 if it is no pool. -/
def mintedAt (pid : Pubkey) (c : Chain) (k : Pubkey) : Nat :=
  if PoolIn c pid k then (poolAt c k).totalMinted.toNat else 0

theorem minted_grows {dep : Deployment} {c c' : Chain} {es : List TxEntry} (reached : Reached entry dep c)
    (path : HistoryPath (EntryStep dep) c es c') (k : Pubkey) : mintedAt dep.progId c k ≤ mintedAt dep.progId c' k := by
  unfold mintedAt
  by_cases pool : PoolIn c dep.progId k
  · have kept := poolsKept dep c c' es k reached path pool
    rw [ite_eq_left pool, ite_eq_left kept.1]
    exact kept.2.2.2.2.2
  · rw [ite_eq_right pool]
    exact Nat.zero_le _

/-- The keys of a list, each once. -/
theorem keys_once {α β : Type} [DecidableEq β] (f : α → β) : ∀ l : List α,
    ∃ L : List β, L.Nodup ∧ (∀ x ∈ l, f x ∈ L) ∧ ∀ k ∈ L, ∃ x ∈ l, f x = k
  | [] => ⟨[], List.nodup_nil, by simp, by simp⟩
  | x :: rest => by
    obtain ⟨L, nodup, all, only⟩ := keys_once f rest
    by_cases there : f x ∈ L
    · refine ⟨L, nodup, fun y h => ?_, fun k h => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ there
        · exact all y h
      · obtain ⟨y, listed, same⟩ := only k h
        exact ⟨y, List.mem_cons_of_mem _ listed, same⟩
    · refine ⟨f x :: L, List.nodup_cons.mpr ⟨there, nodup⟩, fun y h => ?_, fun k h => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (all y h)
      · rcases List.mem_cons.mp h with h | h
        · exact ⟨x, List.mem_cons_self, h.symm⟩
        · obtain ⟨y, listed, same⟩ := only k h
          exact ⟨y, List.mem_cons_of_mem _ listed, same⟩

theorem sum_more {α : Type} [DecidableEq α] {f g : α → Nat} {x : α} {amount : Nat} (le : ∀ k, f k ≤ g k)
    (more : f x + amount ≤ g x) : ∀ {L : List α}, L.Nodup → x ∈ L → (L.map f).sum + amount ≤ (L.map g).sum
  | [], _, h => absurd h List.not_mem_nil
  | y :: rest, nodup, h => by
    rw [List.nodup_cons] at nodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      have := sum_le_sum (f := f) (g := g) rest fun k _ => le k
      omega
    · have := sum_more le more nodup.2 h
      have := le y
      omega

/-- One claim: its pool is a pool before and after, and the pool's total grows by the payout. -/
theorem claim_counted {dep : Deployment} {d : Claim} (reached : Reached entry dep d.c) (stepped : Stepped dep d)
    (ok : d.ok) : PoolIn d.c dep.progId d.pool.key ∧ PoolIn d.committed dep.progId d.pool.key ∧
      mintedAt dep.progId d.c d.pool.key + d.payout ≤ mintedAt dep.progId d.committed d.pool.key := by
  obtain ⟨program, step⟩ := stepped
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, poolRecord, -, -, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d ok
  have was : PoolIn d.c dep.progId d.pool.key := program ▸ poolRecord
  have path : HistoryPath (EntryStep dep) d.c [.ours d.metas d.sg d.ix d.calls] d.committed :=
    .entry step (.nil _)
  have kept := poolsKept dep d.c d.committed _ d.pool.key reached path was
  refine ⟨was, kept.1, ?_⟩
  unfold mintedAt
  rw [ite_eq_left was, ite_eq_left kept.1]
  obtain ⟨-, -, minted, -, poolData, -⟩ := claim_effect d ok
  have now : poolAt d.committed d.pool.key = d.pool.after := by
    unfold poolAt
    rw [now_data ok poolData]
    rfl
  rw [now, minted]
  exact Nat.le_refl _

/-- The payouts of a row are in the totals of their pools, and the pools are still there at the end. -/
theorem row_counted {dep : Deployment} {c' : Chain} (L : List Pubkey) (nodup : L.Nodup) :
    ∀ (ds : List Claim) (c : Chain), Reached entry dep c → InRow dep c ds c' → (∀ d ∈ ds, d.ok ∧ d.pool.key ∈ L) →
    Reached entry dep c' ∧
    (ds.map Claim.payout).sum + (L.map (mintedAt dep.progId c)).sum ≤ (L.map (mintedAt dep.progId c')).sum ∧
    ∀ d ∈ ds, SamePool dep.progId d.c c' d.pool.key
  | [], c, reached, row, _ => by
    obtain ⟨between, path⟩ := row
    refine ⟨reached_after reached path, ?_, by simp⟩
    simpa using sum_le_sum L fun k _ => minted_grows reached path k
  | d :: rest, c, reached, row, all => by
    obtain ⟨⟨between, path⟩, stepped, row⟩ := row
    have at_ : Reached entry dep d.c := reached_after reached path
    obtain ⟨ok, listed⟩ := all d List.mem_cons_self
    have next : Reached entry dep d.committed := reached_after at_ (.entry stepped.2 (.nil _))
    obtain ⟨last, sums, pools⟩ := row_counted L nodup rest d.committed next row
      fun x h => all x (List.mem_cons_of_mem _ h)
    obtain ⟨was, is, counted⟩ := claim_counted at_ stepped ok
    have one : HistoryPath (EntryStep dep) d.c [.ours d.metas d.sg d.ix d.calls] d.committed :=
      .entry stepped.2 (.nil _)
    have before := sum_le_sum L fun k _ => minted_grows reached path k
    have here := sum_more (fun k => minted_grows at_ one k) counted nodup listed
    refine ⟨last, ?_, fun x h => ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    rcases List.mem_cons.mp h with h | h
    · subst h
      have tail : ∀ (ds : List Claim) (c : Chain), InRow dep c ds c' → ∃ es, HistoryPath (EntryStep dep) c es c' := by
        intro ds
        induction ds with
        | nil => exact fun _ row => row
        | cons y more ih =>
          intro c ⟨⟨_, path⟩, stepped, row⟩
          obtain ⟨es, rest⟩ := ih _ row
          exact ⟨_, path_append path (.entry stepped.2 rest)⟩
      obtain ⟨es, after⟩ := tail rest _ row
      exact poolsKept dep x.c c' _ x.pool.key at_ (.entry stepped.2 after) was
    · exact pools x h

theorem claimsWithinSchedule : ClaimsWithinSchedule := by
  intro dep c₀ c' ds cfg epoch same notSystem fresh row all
  obtain ⟨L, nodup, members, only⟩ := keys_once (fun d : Claim => d.pool.key) ds
  have start : Reached entry dep c₀ := ⟨same, notSystem, c₀, [], fresh, .nil c₀⟩
  obtain ⟨last, sums, pools⟩ := row_counted L nodup ds c₀ start row fun d h => ⟨(all d h).1, members d h⟩
  have final : ∀ k ∈ L, PoolIn c' dep.progId k ∧ (poolAt c' k).cfg = cfg ∧ (poolAt c' k).epoch = epoch := by
    intro k listed
    obtain ⟨d, member, key⟩ := only k listed
    subst key
    obtain ⟨ok, mine, when_⟩ := all d member
    obtain ⟨is, sameCfg, -, sameEpoch, -, -⟩ := pools d member
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, poolCfg, -, -, -, -, -, -, -⟩,
      -, -, -, -, -⟩ := claim_onlyIf d ok
    exact ⟨is, sameCfg.trans (poolCfg.trans mine), sameEpoch.trans when_⟩
  have totals : (L.map (mintedAt dep.progId c')) = L.map fun k => (poolAt c' k).totalMinted.toNat :=
    List.map_congr_left fun k listed => by
      unfold mintedAt
      exact ite_eq_left (final k listed).1
  have within := (epochWithinSchedule dep c' cfg epoch L last nodup final).2
  rw [totals] at sums
  omega

theorem claimsWithinPool : ClaimsWithinPool := by
  intro dep c₀ c' ds pool same notSystem fresh row all
  have start : Reached entry dep c₀ := ⟨same, notSystem, c₀, [], fresh, .nil c₀⟩
  obtain ⟨-, sums, pools⟩ := row_counted [pool] (by simp) ds c₀ start row
    fun d h => ⟨(all d h).1, List.mem_singleton.mpr (all d h).2⟩
  cases ds with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    have is := (pools first List.mem_cons_self).1
    rw [(all first List.mem_cons_self).2] at is
    have total : mintedAt dep.progId c' pool = (poolAt c' pool).totalMinted.toNat := by
      unfold mintedAt
      exact ite_eq_left is
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, total] at sums ⊢
    omega

#print axioms claimsWithinSchedule
#print axioms claimsWithinPool

end Percolator.Incentives
