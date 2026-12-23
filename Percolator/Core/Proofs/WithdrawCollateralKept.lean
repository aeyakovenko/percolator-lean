import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.WithdrawCollateral

/-! # Op 7: what a withdrawal does to the records -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit.Withdraw Percolator.Core.Proofs.Never

theorem withdraw_kept (d : Call) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    Kept d.pid d.dex.key d.sg d.c d.after := by
  intro k
  have p := did ok
  obtain ⟨pays, stays, -⟩ := yourFreeMoneyPays d ok
  obtain ⟨live, owned, size, marker⟩ := p.isPortfolio
  have moved := tokensArrive d ok funded
  by_cases pfl : k = d.pfl.key
  · subst pfl
    refine .portfolio ⟨live, owned, size, marker⟩
      ⟨?_, ?_, stays.2.2.trans size, capital_marker (p.pflAfter ok) marker⟩ p.linked.dexIs ?_
    · change d.pfl.new.lamports ≠ 0
      rw [stays.2.1]
      exact live
    · change d.pfl.new.owner = d.pid
      rw [stays.2.1]
      exact owned
    · change d.pfl.after.dex = d.dex.key
      rw [pays]
      exact p.linked.dexIs
  by_cases vault : k = d.vault.key
  · subst vault
    exact paid_token moved (.inl rfl) fun _ => .inl p.linked.vaultIs.symm
  by_cases dest : k = d.dest.key
  · subst dest
    exact paid_token moved (.inr rfl) fun same => absurd same vault
  exact .same (d.after_of_onlyChanges ok p.only (by simp [pfl, vault, dest]))

/-- A dex account that the call accepted is a real one, with lamports. -/
theorem withdraw_named (d : Call) (ok : d.ok) : LiveDex d.c d.pid d.dex.key :=
  have is := (did ok).isDex
  ⟨is.2, is.1⟩

theorem withdraw_step (d : Call) (ok : d.ok) (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    Step d.pid d.c d.committed := by
  have p := did ok
  obtain ⟨-, stays, -⟩ := yourFreeMoneyPays d ok
  have moved := p.paid
  refine step_of_call d ok (withdraw_kept d ok funded) (noRemains_of d ok p.only fun k member => .inl ?_)
    (withdraw_named d ok)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨source, destination, enough⟩ := funded
  have after := tokensArrive d ok ⟨source, destination, enough⟩
  rcases member with rfl | rfl | rfl
  · change d.pfl.new.lamports ≠ 0
    rw [stays.2.1]
    exact stays.1
  · by_cases native : d.vault.old.splIsNative = 0
    · rw [after.unwrapped native]
      exact destination
    · intro none
      have more := (after.wrapped native).2
      rw [none] at more
      have some_ := p.some_
      change 0 = _ + d.amount.toNat at more
      omega
  · by_cases native : d.vault.old.splIsNative = 0
    · rw [after.sourceBytes.2.2.1 native]
      exact source
    · intro none
      have less := (after.wrapped native).1
      rw [none] at less
      have room := enough native
      change 0 + d.amount.toNat = d.vault.old.lamports.toNat at less
      omega

end Percolator.Core.Proofs.Withdraw
