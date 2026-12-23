import Percolator.Incentives.Proofs.CloseApplied
import Percolator.Incentives.Proofs.CloseCheckpoint
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect
import Percolator.Incentives.Proofs.VetoAddEffect

/-!
# Percolator.Incentives.Proofs.Names

Not yet part of the deployed program: the Incentives module still runs the old handlers.

The step of each op toward `RecordsAtTheirAddress`: no record is renamed.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open ConstructiveChainAuto TxForward

theorem cfg_named {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (h : d.ok)
    {k : Pubkey} {a b : ChainAcct} (isA : d.after.acctOrEmpty k = a) (_isB : d.c.acctOrEmpty k = b)
    (live : b.lamports ≠ 0) (only : a = { b with data := a.data }) (len : a.data.size = b.data.size)
    (config : b.data.size = 208) : (d.committed.acctOrEmpty k).data.size = 208 := by
  have alive : (d.after.acctOrEmpty k).lamports ≠ 0 := by
    have l : a.lamports = b.lamports := by rw [only]
    rw [isA, l]
    exact live
  rw [(d.after_survivor h alive).symm, isA]
  exact len.trans config

theorem rate_names (d : VetoRate) (h : d.ok) : NameKept d.pid d.c d.committed := by
  intro k own
  obtain ⟨_, _, _, _, record, _⟩ := rate_onlyIf d h
  obtain ⟨_, data, only⟩ := rate_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    exact .inl (cfg_named d h rfl rfl data.1 data.2.1 data.2.2 record.2.2.1)
  · have is := only k (by simp [cfg])
    rw [is] at own ⊢
    exact .inr (.inl ⟨own, rfl⟩)

theorem weight_names (d : VetoWeight) (h : d.ok) : NameKept d.pid d.c d.committed := by
  intro k own
  obtain ⟨_, _, _, _, _, cfgRecord, targetRecord, _⟩ := weight_onlyIf d h
  obtain ⟨words, _, _, cfgData, targetData, only⟩ := weight_effect d h
  by_cases cfg : k = d.cfg.key
  · subst cfg
    exact .inl (cfg_named d h rfl rfl cfgData.1 cfgData.2.1 cfgData.2.2 cfgRecord.2.2.1)
  by_cases target : k = d.target.key
  · subst target
    have live : (d.after.acctOrEmpty d.target.key).lamports ≠ 0 := by
      have l : d.target.new.lamports = d.target.old.lamports := by rw [targetData.2.1]
      change d.target.new.lamports ≠ 0
      rw [l]
      exact targetData.1
    have is : d.committed.acctOrEmpty d.target.key = d.target.new := (d.after_survivor h live).symm
    rw [is]
    exact .inr (.inr ⟨targetRecord, targetData.2.2, congrArg (·.cfg) words, congrArg (·.targetKey) words⟩)
  · have is := only k (by simp [cfg, target])
    rw [is] at own ⊢
    exact .inr (.inl ⟨own, rfl⟩)

theorem add_names (d : VetoAdd) (h : d.ok) (other : d.pid ≠ systemProgId) :
    NameKept d.pid d.c d.committed := by
  intro k own
  have record := (add_onlyIf d h).2.2.2.2.2.2
  obtain ⟨closed, sum, paid, _, _, _, cfgData, only⟩ := add_effect d h
  by_cases gone : k = d.target.key
  · have c : (d.committed.acctOrEmpty d.target.key).owner = systemProgId := closed.2.2
    rw [gone, c] at own
    exact absurd own.symm other
  by_cases cfg : k = d.cfg.key
  · subst cfg
    exact .inl (cfg_named d h rfl rfl cfgData.1 cfgData.2.1 cfgData.2.2 record.1.2.2.1)
  by_cases payer : k = d.payer.key
  · subst payer
    have some_ : d.target.old.lamports ≠ 0 := record.2.1.1
    have alive : d.payer.new.lamports ≠ 0 := by
      intro zero
      refine some_ (UInt64.toNat_inj.mp ?_)
      have : d.payer.new.lamports.toNat = 0 := by rw [zero]; rfl
      have z : (0 : UInt64).toNat = 0 := rfl
      omega
    have is : d.committed.acctOrEmpty d.payer.key = d.payer.new := (d.after_survivor h alive).symm
    rw [is] at own ⊢
    have o : d.payer.new.owner = d.payer.old.owner := by rw [paid]
    have da : d.payer.new.data = d.payer.old.data := by rw [paid]
    exact .inr (.inl ⟨o.symm.trans own, da⟩)
  · have is := only k (by simp [cfg, gone, payer])
    rw [is] at own ⊢
    exact .inr (.inl ⟨own, rfl⟩)

#print axioms rate_names
#print axioms weight_names
#print axioms add_names


theorem applied_names (d : CloseApplied) (h : d.ok) (other : d.pid ≠ systemProgId) :
    NameKept d.pid d.c d.committed := by
  obtain ⟨⟨_, _, _, _, _, record, _⟩, closed, sum, paid, only⟩ := applied_both d h
  exact names_close d h other closed.2.2 rfl rfl paid (alive_of_sum sum record.1) only

theorem checkpoint_names (d : CloseCheckpoint) (h : d.ok) (other : d.pid ≠ systemProgId) :
    NameKept d.pid d.c d.committed := by
  obtain ⟨⟨_, _, _, _, _, _, _, record, _⟩, closed, sum, paid, only⟩ := checkpoint_both d h
  exact names_close d h other closed.2.2 rfl rfl paid (alive_of_sum sum record.1) only

#print axioms applied_names
#print axioms checkpoint_names

end Percolator.Incentives
