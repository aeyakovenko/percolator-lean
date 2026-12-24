import Percolator.Incentives.Proofs.TargetsKept
import Percolator.Insurance.Audit.InsuranceHistory

/-! Old statements of pages that are still there, where today's page says something else.

- `Incentives/Audit/History.OneTargetPerProposal`: `one_target`, for any governance program, from three sentences of the
  Incentives pages. Today's sentence of that name is about Percolator's Governance only, and says more there.
- `Insurance/Audit/InsuranceCpi.ShareLedgerGenesis`: `receipts_fit`. Today it is said of every history, the old one of
  single calls that start from a sound chain. The old statement also said that a list of all receipts exists. -/
set_option autoImplicit false

namespace OldFromNewKeptPages
open LeanSVM LeanSVM.Verify

section Targets
open Percolator.Incentives

/-- With any governance program: if one distributor adds a target for the same key twice, the first was vetoed in
between. The old text also asked that the proposal is the same account; that is not needed. -/
theorem one_target (onlyIf : AddTarget.OnlyIf) (effect : AddTarget.Effect) (closed : TargetClosedOnlyByVeto)
    (dep : Deployment) (d₁ d₂ : AddTarget) (between : List TxEntry) (reached : Reached entry dep d₁.c)
    (first : Stepped dep d₁) (second : Stepped dep d₂)
    (path : HistoryPath (EntryStep dep) d₁.committed between d₂.c) (config : d₁.cfg.key = d₂.cfg.key)
    (names : d₂.prop.before.targetKey = d₁.prop.before.targetKey) :
    ∃ e ∈ between, VetoesTarget d₁.target.key e := by
  obtain ⟨_, _, _, _, _, ok₁, after, -⟩ := stepped_ran reached.1 first
  obtain ⟨_, _, _, _, _, ok₂, -, -⟩ := stepped_ran reached.1 second
  obtain ⟨new, survives, marker, -⟩ := effect _ ok₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rewarded₁, at₁, -⟩ := onlyIf _ ok₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rewarded₂, at₂, unused, -⟩ := onlyIf _ ok₂
  have key : d₂.target.key = d₁.target.key := by
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₁.cfg.key ++ pubkeyToBytes d₁.rewarded.key)
      d₁.pid d₁.target.key at at₁
    change AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes d₂.cfg.key ++ pubkeyToBytes d₂.rewarded.key)
      d₂.pid d₂.target.key at at₂
    change d₁.rewarded.key = d₁.prop.before.targetKey at rewarded₁
    change d₂.rewarded.key = d₂.prop.before.targetKey at rewarded₂
    rw [← config, rewarded₂, names, ← rewarded₁, second.1, ← first.1] at at₂
    exact AtCanonical.unique at₂ at₁
  refine Classical.byContradiction fun none => ?_
  have next : Reached entry dep d₁.committed := reached_after reached (.entry first.2 (.nil _))
  have there : TargetIn d₁.committed dep.progId d₁.target.key := by
    have made := rec_new ok₁ new survives marker
    rw [after] at made
    exact ⟨made.2, first.1 ▸ made.1⟩
  have still := closed dep d₁.committed d₂.c between d₁.target.key next path there
    fun e listed veto => none ⟨e, listed, veto⟩
  rw [← key] at still
  have owner : (d₂.c.acctOrEmpty d₂.target.key).owner = systemProgId := unused.1
  exact reached.2.1 (still.2.1.symm.trans owner)
end Targets

section Shares
open Percolator.Insurance.Audit Percolator.InsuranceModule

/-- Over any history all receipts of a pool together hold at most its shares. -/
theorem receipts_fit (covered : SharesAreCovered) {dep : Deployment} {c : Chain} {pool : Pubkey}
    {receipts : List Pubkey} (reached : Reached dispatch dep c) (is : IsPool c dep.progId pool) (once : receipts.Nodup)
    (all : ∀ k ∈ receipts, IsReceipt c dep.progId k ∧ (receiptAt c k).pool = pool) :
    (receipts.map fun k => (receiptAt c k).shares.toNat).sum ≤ (poolAt c pool).totalShares.toNat := by
  have := (covered dep c pool receipts reached is once all).1
  omega
end Shares

end OldFromNewKeptPages
