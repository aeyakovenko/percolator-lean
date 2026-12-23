import Percolator.Core.Audit.InitDex
import LeanSVM.Verify.PromiseHandler

/-! The promises of the old Core Op 0 (`InitDexGenesisAndVault`, `InitDexRejectsAlreadyInitOrUnsigned`) derived from
the sentences of the new one. w185's file; the new sentences are hypotheses now. Scratch: not part of the library. -/
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.InitDex

theorem old_success (works : Works) (asked : ExactlyThisDex) (vault : ExactlyAnEmptyVault)
    (nothing : NothingElseChanges) (d : Call) (ok : d.ok) (onChain : d.OnChain) :
    d.payer.signed ∧ d.dex.writable ∧ d.vault.writable ∧
    IsRecord d.dex.old d.pid Rec.Dex.size 0 ∧ IsRecord d.dex.new d.pid Rec.Dex.size Rec.Dex.marker ∧
    (∃ b : Rec.Dex, d.dex.after = b ∧ b.quoteMint = d.mint.key ∧ b.vaultPda = d.vault.key ∧ b.nextMarketId = 1) ∧
    d.token.key = splTokenProgId ∧
    d.vault.committed.owner = splTokenProgId ∧ d.vault.committed.data.size = 165 ∧
    rentExemptMinBalance d.c.rent 165 ≤ d.vault.committed.lamports.toNat ∧
    d.vault.committed.data = tokenAccountData d.mint.key d.vault.key ∧
    d.OnlyChanges [d.dex.key, d.payer.key, d.vault.key] := by
  have allowed := (works d onChain).mp ok
  obtain ⟨-, -, -, dexW, -, fresh, -, paySigned, -, token, -, -, -, -, -, vaultW, -⟩ := allowed
  obtain ⟨-, record, bump, -, after⟩ := asked d ok
  obtain ⟨made, -, -⟩ := vault d ok
  have frame := (nothing d ok).1
  refine ⟨paySigned, dexW, vaultW, fresh, record, ⟨_, rfl, ?_, ?_, ?_⟩, token, ?_, ?_, ?_, ?_, frame⟩
  · rw [after]
  · rw [after]
  · rw [after]
  · change (d.committed.acctOrEmpty d.vault.key).owner = _
    have there := made.there; unfold Chain.acctOrEmpty; rw [there]
  · change (d.committed.acctOrEmpty d.vault.key).data.size = _
    have there := made.there; unfold Chain.acctOrEmpty; rw [there]
    change (tokenAccountData _ _).size = 165; rfl
  · change _ ≤ (d.committed.acctOrEmpty d.vault.key).lamports.toNat
    rw [made.rent]; exact Nat.le_max_right _ _
  · change (d.committed.acctOrEmpty d.vault.key).data = _
    have there := made.there; unfold Chain.acctOrEmpty; rw [there]

theorem old_rejects (works : Works) (d : Call) (onChain : d.OnChain)
    (bad : ¬ IsRecord d.dex.old d.pid Rec.Dex.size 0 ∨ ¬ d.payer.signed) : ¬ d.ok := fun ok => by
  obtain ⟨-, -, -, -, -, fresh, -, paySigned, -⟩ := (works d onChain).mp ok
  exact bad.elim (· fresh) (· paySigned)

#print axioms old_success
#print axioms old_rejects
