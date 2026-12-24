import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.InitDex
import LeanSVM.Verify.PromiseHandler

/-! The promises of the old Core Op 0 (`InitDexGenesisAndVault`, `InitDexRejectsAlreadyInitOrUnsigned`) derived from
the sentences of the new one. w185's file; the new sentences are hypotheses now. Scratch: not part of the library. -/
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit.InitDex

theorem old_success (works : Works) (asked : ExactlyThisDex) (vault : ExactlyAnEmptyVault)
    (nothing : NothingElseChanges) (d : Call) (ok : d.ok) :
    d.payer.signed ∧ d.dex.writable ∧ d.vault.writable ∧
    IsRecord d.dex.old d.pid Rec.Dex.size 0 ∧ IsRecord d.dex.new d.pid Rec.Dex.size Rec.Dex.marker ∧
    (∃ b : Rec.Dex, d.dex.after = b ∧ b.quoteMint = d.mint.key ∧ b.vaultPda = d.vault.key ∧ b.nextMarketId = 1) ∧
    d.token.key = splTokenProgId ∧
    d.vault.committed.owner = splTokenProgId ∧ d.vault.committed.data.size = 165 ∧
    rentExemptMinBalance d.c.rent 165 ≤ d.vault.committed.lamports.toNat ∧
    d.vault.committed.data = tokenAccountData d.mint.key d.vault.key ∧
    d.OnlyChanges [d.dex.key, d.payer.key, d.vault.key] := by
  have allowed := (works d).1 ok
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

theorem old_rejects (works : Works) (d : Call)
    (bad : ¬ IsRecord d.dex.old d.pid Rec.Dex.size 0 ∨ ¬ d.payer.signed) : ¬ d.ok := fun ok => by
  obtain ⟨-, -, -, -, -, fresh, -, paySigned, -⟩ := (works d).1 ok
  exact bad.elim (· fresh) (· paySigned)

/-- `initDex_establishes_globalInv`: a DEX that nothing names yet starts in order, covered by its vault, which is locked
and holds nothing. The old premise that its account has SOL is not needed. -/
theorem old_genesis (starts : StartsBacked) (vault : ExactlyAnEmptyVault) (locked : VaultIsLocked) (d : Call)
    (ok : d.ok) (onChain : d.OnChain) (noMarket : ∀ k, ¬ Percolator.Core.Audit.MarketOf d.c d.pid d.dex.key k)
    (noPortfolio : ∀ k, ¬ Percolator.Core.Audit.PortfolioOf d.c d.pid d.dex.key k) :
    Percolator.Core.Audit.Positions.Sane d.after d.pid d.dex.key ∧
    Percolator.Core.Audit.VaultCovers d.after d.pid d.dex.key d.vault.key ∧
    Percolator.Core.Audit.Locked d.after d.pid d.sg d.vault.key ∧ d.vault.new.data = tokenAccountData d.mint.key d.vault.key := by
  obtain ⟨sane, covers⟩ := starts d ok fun k => ⟨noMarket k, noPortfolio k⟩
  obtain ⟨made, same, -⟩ := vault d ok
  refine ⟨sane, covers, locked d ok onChain, ?_⟩
  rw [same]
  change (d.committed.acctOrEmpty d.vault.key).data = _
  have there := made.there
  unfold Chain.acctOrEmpty
  rw [there]

#print axioms old_genesis
#print axioms old_success
#print axioms old_rejects

/-- `collateral_mint_freeze_guard`: without `allowFreeze` the program takes only a mint that nobody can freeze. -/
theorem freeze_guard (works : Works) (d : Call) (ok : d.ok) (no : d.allowFreeze = 0) :
    byteArrayReadU32 d.mint.old.data 46 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, freeze, -⟩ := (works d).1 ok
  exact (freeze no).2.2.2
#print axioms freeze_guard

/-- `genesis_initDex_concrete_witness`: a DEX really can be made. The address of the vault is computed here. -/
def exampleVault : Pubkey := ⟨0x5cfb42bad7871f6f, 0x3c3672460f88466c, 0x8f4f18881e9132c7, 0xabc7e4e5ac04c6e7⟩
theorem exampleVault_canonical : AtCanonical (vaultSeeds exampleDex) exampleProgram exampleVault :=
  ⟨254, show tryFindPda _ _ = _ by decide +kernel⟩
theorem one_is_made : ∃ d : Call, d.OnChain ∧ d.ok ∧ d.vault.key = exampleVault :=
  Percolator.Core.Proofs.InitDex.exampleExists exampleVault exampleVault_canonical (by decide +kernel)
#print axioms one_is_made
