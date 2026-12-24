import Percolator.Core.Proofs.HistoryMoney

/-!
The old promise about money over a whole history (`vault_never_insolvent`, `bounty_not_claimable`): the unbacked part
of the vault never shrinks, so what has left it is at most what has arrived plus what the records have given up.
`(owed after) + (tokens before) ≤ (owed before) + (tokens after)`, from the start to the end of any history.

By induction over the history from the step fact. It takes `ops` and `each`, which close when the table has all rows.
For the steps that are not calls (empty accounts removed, time) it uses the same lemmas as `staysSane`.
-/
set_option autoImplicit false

namespace OldHistoryEver
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Audit.Headline (OnlyItSigns)
open Percolator.Core.Proofs.Never

/-- What a step books on its own records holds for every list that contains them. -/
theorem coversAll {pid dex v : Pubkey} {c c' : Chain} (booked : Booked pid dex v c c') :
    ∃ mine : List Pubkey, ∀ all : List Pubkey, all.Nodup → mine ⊆ all →
      owedByAll c' pid dex all + tokens c v ≤ owedByAll c pid dex all + tokens c' v := by
  obtain ⟨mine, once, sum, rest, -⟩ := booked
  refine ⟨mine, fun all nodup has => ?_⟩
  have split (f : Pubkey → Nat) :
      (all.map f).sum = (mine.map f).sum + ((all.filter fun k => k ∉ mine).map f).sum := by
    have perm : all.Perm (mine ++ all.filter fun k => k ∉ mine) := by
      refine (List.perm_ext_iff_of_nodup nodup ?_).mpr fun k => ?_
      · refine List.nodup_append.mpr ⟨once, nodup.filter _, fun a ha b hb same => ?_⟩
        exact of_decide_eq_true (List.mem_filter.mp hb).2 (same ▸ ha)
      · rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
        constructor
        · intro h
          by_cases m : k ∈ mine
          · exact .inl m
          · exact .inr ⟨h, m⟩
        · rintro (h | h)
          · exact has h
          · exact h.1
    rw [(perm.map f).sum_nat, List.map_append, List.sum_append]
  have others : ((all.filter fun k => k ∉ mine).map (owedBy c' pid dex)).sum ≤
      ((all.filter fun k => k ∉ mine).map (owedBy c pid dex)).sum := by
    have le : ∀ l : List Pubkey, (∀ k ∈ l, k ∉ mine) →
        (l.map (owedBy c' pid dex)).sum ≤ (l.map (owedBy c pid dex)).sum := by
      intro l
      induction l with
      | nil => intro _; exact Nat.le_refl _
      | cons a l ih =>
        intro out
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact Nat.add_le_add (rest a (out a List.mem_cons_self)) (ih fun k h => out k (List.mem_cons_of_mem _ h))
    exact le _ fun k h => of_decide_eq_true (List.mem_filter.mp h).2
  unfold owedByAll at sum ⊢
  rw [split (owedBy c' pid dex), split (owedBy c pid dex)]
  omega

/-- Over every history: the records of the DEX, against the tokens of its vault. -/
theorem neverLessCoveredEver (ops : Percolator.Core.Proofs.Never.OpsStep) (each : ∀ op, OpMoney op) {dep : Deployment}
    {dex : Pubkey} {c c' : Chain} {es : List TxEntry} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (signs : OnlyItSigns dep (vaultOf c dex))
    (path : HistoryPath (EntryStep dep) c es c') :
    ∃ mine : List Pubkey, ∀ all : List Pubkey, all.Nodup → mine ⊆ all →
      owedByAll c' dep.progId dex all + tokens c (vaultOf c dex) ≤
        owedByAll c dep.progId dex all + tokens c' (vaultOf c dex) := by
  induction path with
  | nil => exact ⟨[], fun _ _ _ => Nat.le_refl _⟩
  | @entry a b _ e rest one _ ih =>
    have numbered := reached_numbered ops reached
    have money := money_reached ops each reached
    have both := money_entry ops each reached money one
    have vault := vault_step both.1 numbered is
    have after : Reached Percolator.Core.program dep b := by
      obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩
    obtain ⟨m, first⟩ := coversAll (both.2.books dex is signs (money.safe dex is signs))
    obtain ⟨n, later⟩ := ih after vault.1 (vault.2.1 ▸ signs)
    refine ⟨m ++ n, fun all nodup has => ?_⟩
    have h := first all nodup fun k x => has (List.mem_append_left _ x)
    have l := later all nodup fun k x => has (List.mem_append_right _ x)
    rw [vault.2.1] at l
    omega
  | @reap a _ _ _ ih =>
    have numbered := reached_numbered ops reached
    have money := money_reached ops each reached
    have ours : dep.progId ≠ Pubkey.zero := reached.2.1
    have vault := vault_step (step_reap (c := a) ours) numbered is
    have after : Reached Percolator.Core.program dep (reapZeroLamportAccounts a) := by
      obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩
    obtain ⟨m, first⟩ := coversAll ((moneyStep_reap ours numbered).books dex is signs (money.safe dex is signs))
    obtain ⟨n, later⟩ := ih after vault.1 (vault.2.1 ▸ signs)
    refine ⟨m ++ n, fun all nodup has => ?_⟩
    have h := first all nodup fun k x => has (List.mem_append_left _ x)
    have l := later all nodup fun k x => has (List.mem_append_right _ x)
    rw [vault.2.1] at l
    omega
  | @time a b _ _ slot accts _ ih =>
    have numbered := reached_numbered ops reached
    have money := money_reached ops each reached
    have vault := vault_step (step_time (pid := dep.progId) accts) numbered is
    have after : Reached Percolator.Core.program dep b := by
      obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
      exact ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩
    obtain ⟨m, first⟩ := coversAll ((moneyStep_time numbered accts).books dex is signs (money.safe dex is signs))
    obtain ⟨n, later⟩ := ih after vault.1 (vault.2.1 ▸ signs)
    refine ⟨m ++ n, fun all nodup has => ?_⟩
    have h := first all nodup fun k x => has (List.mem_append_left _ x)
    have l := later all nodup fun k x => has (List.mem_append_right _ x)
    rw [vault.2.1] at l
    omega

end OldHistoryEver

#print axioms OldHistoryEver.neverLessCoveredEver
