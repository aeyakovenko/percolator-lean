import Percolator.Insurance.Proofs.EarningPromises

/-! `EarningStartsNow` (Insurance/Audit/InsuranceStart at e5372d76) from `NobodyEarnsEarlier` alone, for every
instruction, also a refused one. The old premises are gone: accounts listed twice, a pool that names this program as its
Core, a Core that hands accounts over, and which programs `InitPool` calls. A receipt without lamports is not one: Solana
removes it. -/
set_option autoImplicit false
namespace DeriveEarning
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Insurance.Proofs.EarningPromises (NobodyEarnsEarlier HoldsReceipt earning)

theorem earning_starts_now (all : NobodyEarnsEarlier) (op : UInt8) (d : Attempt Percolator.InsuranceModule.dispatch op 0)
    (k : Pubkey) (there : IsReceipt d.after d.pid k) :
    let new := receiptAt d.after k
    let old := receiptAt d.c k
    (new.startSlot = d.c.slot ∨
      HoldsReceipt (d.c.acctOrEmpty k) d.pid ∧ new.startSlot = old.startSlot ∧ earning new ≤ earning old) ∧
    (HoldsReceipt (d.c.acctOrEmpty k) d.pid → new.pool = old.pool) := by
  by_cases ok : d.ok
  · obtain ⟨was, fresh⟩ := all op d ok k there
    by_cases held : HoldsReceipt (d.c.acctOrEmpty k) d.pid
    · obtain ⟨pool, starts⟩ := was held
      exact ⟨starts.imp id fun same => ⟨held, same⟩, fun _ => pool⟩
    · exact ⟨.inl (fresh held), fun is => absurd is held⟩
  · have same := d.refused ok
    unfold IsReceipt at there
    rw [same] at there ⊢
    exact ⟨.inr ⟨there.2, rfl, Nat.le_refl _⟩, fun _ => rfl⟩

#print axioms earning_starts_now
end DeriveEarning
