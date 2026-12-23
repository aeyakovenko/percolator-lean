import Percolator.Core.Proofs.InitDex

/-! The assumption of the page of what never happens can hold: a deployment where anybody may sign, and a history that
creates a DEX there. As in InitDex's example, one thing is assumed: that `vault` is the address of its seeds. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit.Headline (OnlyItSigns)
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.InitDex
open Percolator.Core.Proofs.InitDex

/-- Before the history: the account of the DEX is empty and still belongs to the System program. -/
private def before : Chain where
  accts k := if k = exampleDex then some { dexAccount with owner := systemProgId } else InitDex.chain.accts k
  keysConsistent k a found := by
    split at found
    · next same =>
      cases found
      exact same.symm
    exact InitDex.chain.keysConsistent k a found

/-- The chain of the call differs only in the owner of the account of the DEX. -/
private theorem differs (k : Pubkey) : (k = exampleDex ∧ InitDex.chain.accts k = some dexAccount ∧
      before.accts k = some { dexAccount with owner := systemProgId }) ∨
    (k ≠ exampleDex ∧ before.accts k = InitDex.chain.accts k) := by
  by_cases same : k = exampleDex
  · refine .inl ⟨same, ?_, ite_eq_left same⟩
    exact ite_eq_left same
  · exact .inr ⟨same, ite_eq_right same⟩

private theorem handOver (dep : Deployment) (pid : dep.progId = exampleProgram) :
    EntryStep dep before (.other systemProgId) InitDex.chain := by
  refine .other (by rw [pid]; decide) ?_ rfl
  refine ⟨Nat.le_refl _, ?_, ?_, fun no => absurd no (by decide)⟩
  · intro k a found other
    refine ⟨a.lamports, Nat.le_refl _, ?_⟩
    rcases differs k with ⟨_, _, old⟩ | ⟨_, same⟩
    · rw [old] at found
      cases found
      exact absurd rfl other
    · rw [← same]
      exact found
  · intro target k a foreign changed found owned i inside
    rcases differs k with ⟨_, new, _⟩ | ⟨_, same⟩
    · rw [new] at found
      cases found
      have zero : ∀ n off, byteArrayRead ⟨(List.replicate n 0).toArray⟩ off = 0 := by
        intro n off
        unfold byteArrayRead
        split
        · change (List.replicate n (0 : UInt8)).toArray[off]'(by assumption) = 0
          rw [List.getElem_toArray]
          exact List.getElem_replicate _
        · rfl
      exact zero _ _
    · rcases changed with gone | ⟨old, was, moved⟩
      · rw [← same, gone] at found
        cases found
      · rw [← same, was] at found
        cases found
        exact absurd owned moved

/-- `OnlyItSigns` is not empty: there is a DEX in a history for which it holds. -/
theorem onlyItSigns_holds (vault : Pubkey) (atSeeds : AtCanonical (vaultSeeds exampleDex) exampleProgram vault)
    (apart : vault ∉ [exampleDex, examplePayer, exampleMint, splTokenProgId, systemProgId]) :
    ∃ (dep : Deployment) (dex : Pubkey) (c : Chain),
      Reached Percolator.Core.program dep c ∧ DexOf c dep.progId dex ∧ OnlyItSigns dep (vaultOf c dex) := by
  obtain ⟨d, -, ok, vaultIs, chainIs, pidIs, signersAre, metasAre⟩ := exampleCall vault atSeeds apart
  have notSigner : ∀ k ∈ signers, k ≠ vault := by
    intro k member same
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
    simp only [signers, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact apart.1 same.symm
    · exact apart.2.1 same.symm
  let dep : Deployment := .anyone d.pid Percolator.Core.program (· = vault) (· = vault)
  have routed : Attempt.Routes Percolator.Core.program IxOp.initDex initDexEntry :=
    routes (by simp [rows] : (IxOp.initDex, initDexEntry) ∈ rows)
  have dexKey : d.dex.key = exampleDex := by
    change (d.metas[0]'_).key = exampleDex
    simp only [metasAre]
    rfl
  obtain ⟨post, done⟩ := ok
  have done' : Percolator.Core.program ACC_MEM_LO d.start = .ok () post := by
    exact (routed _ _ _ _ _ d.start d.fits rfl d.opcode.1 d.opcode.2).trans done
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [done]
  have create : EntryStep dep InitDex.chain (.ours d.metas d.sg d.ix post.cpiCalls) d.committed := by
    rw [committed, ← chainIs]
    refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) d.policy ?_ d.fits d.unlinked
      done' rfl
    intro k signs
    exact .inl ⟨trivial, notSigner k (signersAre ▸ signs)⟩
  obtain ⟨-, record, bump, -, data⟩ := dexAsAsked d ⟨post, done⟩
  -- The dex has SOL afterwards, so it is not removed when the transaction ends.
  have dexNow_ : d.committed.acctOrEmpty exampleDex = d.dex.new := by
    have shown : d.dex.new = d.after.acctOrEmpty exampleDex := by
      rw [← dexKey]
      rfl
    have funded := record.1
    rw [shown, d.after_eq ⟨post, done⟩] at funded ⊢
    cases get : d.committed.accts exampleDex with
    | none => exact absurd (by simp [removeEmptied, Chain.acctOrEmpty, get]) funded
    | some a =>
      by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty exampleDex) (d.c.acctOrEmpty exampleDex)
      · refine absurd ?_ funded
        simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
        rw [ite_eq_left gone]
      · simp only [removeEmptied, Chain.acctOrEmpty, get] at gone ⊢
        rw [ite_eq_right gone]
  refine ⟨dep, exampleDex, d.committed, ⟨rfl, show d.pid ≠ Pubkey.zero by rw [pidIs]; decide, before, _, ?_,
    .entry (handOver dep pidIs)
    (.entry create (.nil _))⟩, ?_, ?_⟩
  · intro k owned
    have pid : exampleProgram ≠ systemProgId := by decide
    have zero : exampleProgram ≠ Pubkey.zero := by decide
    have token : splTokenProgId ≠ exampleProgram := by decide
    replace owned : (before.acctOrEmpty k).owner = exampleProgram := owned.trans pidIs
    unfold Chain.acctOrEmpty before InitDex.chain at owned
    simp only at owned
    split at owned
    · next a found =>
      split at found
      · cases found
        exact pid owned.symm
      split at found
      · cases found
        exact pid owned.symm
      split at found
      · cases found
        exact token owned
      cases found
    · exact zero owned.symm
  · unfold DexOf
    rw [dexNow_]
    exact ⟨record.2.1, record.2.2.1, record.2.2.2⟩
  · have at_ : vaultOf d.committed exampleDex = vault := by
      unfold vaultOf Audit.Never.dexNow
      rw [dexNow_]
      have read : Rec.Dex.readBytes d.dex.new.data = d.dex.after := rfl
      rw [read, data, ← vaultIs]
    rw [at_]
    exact ⟨rfl, rfl, fun signs => signs rfl⟩

end Percolator.Core.Proofs.Never
