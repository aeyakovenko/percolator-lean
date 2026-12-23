import LeanSVM.Verify.TransactionRunCore
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.AdminAndOracle

/-! The assumption of the page of what never happens can hold: a deployment where anybody may sign, and a history that
creates a DEX there. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Abi

private abbrev dep : Deployment :=
  .anyone abiVaultPid Percolator.Core.dispatch (· = abiVaultKey) (· = abiVaultKey)

/-- Before the history: the account of the DEX is empty and still belongs to the System program. -/
private abbrev before : Chain :=
  WitnessAuto.mkChain 1 [{ freshDexAcct with owner := systemProgId }, initAdminAcct, abiMintAcct]

/-- The chain afterwards differs only in the owner of the account of the DEX. -/
private theorem differs (k : Pubkey) : (abiDexKey = k ∧ initDexChain.accts k = some freshDexAcct ∧
      before.accts k = some { freshDexAcct with owner := systemProgId }) ∨
    (abiDexKey ≠ k ∧ before.accts k = initDexChain.accts k) := by
  change (abiDexKey = k ∧ List.find? (fun a => a.key == k) [freshDexAcct, initAdminAcct, abiMintAcct] = _ ∧
      List.find? (fun a => a.key == k) [{ freshDexAcct with owner := systemProgId }, initAdminAcct, abiMintAcct] = _) ∨
    (_ ∧ List.find? (fun a => a.key == k) [{ freshDexAcct with owner := systemProgId }, initAdminAcct, abiMintAcct] =
      List.find? (fun a => a.key == k) [freshDexAcct, initAdminAcct, abiMintAcct])
  by_cases same : abiDexKey = k
  · subst same
    have yes : (freshDexAcct.key == abiDexKey) = true := beq_self_eq_true _
    refine Or.inl ⟨rfl, ?_, ?_⟩ <;> simp only [List.find?_cons, yes]
  · have no : (abiDexKey == k) = false := beq_false_of_ne same
    refine Or.inr ⟨same, ?_⟩
    simp only [List.find?_cons, show (freshDexAcct.key == k) = false from no]

private theorem handOver : EntryStep dep before (.other systemProgId) initDexChain := by
  refine .other (by decide) ?_ rfl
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
      have zero : ∀ n off, byteArrayRead ⟨Array.replicate n 0⟩ off = 0 := by
        intro n off
        unfold byteArrayRead
        split
        · exact Array.getElem_replicate _
        · rfl
      exact zero _ _
    · rcases changed with gone | ⟨old, was, moved⟩
      · rw [← same, gone] at found
        cases found
      · rw [← same, was] at found
        cases found
        exact absurd owned moved

/-- `OnlyItSigns` is not empty: there is a DEX in a history for which it holds. -/
theorem onlyItSigns_holds : ∃ (dep : Deployment) (dex : Pubkey) (c : Chain),
    Reached Percolator.Core.dispatch dep c ∧ IsDex c dep.progId dex ∧ OnlyItSigns dep (vaultOf c dex) := by
  obtain ⟨post, ran⟩ : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx initDexChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid) = .ok () post := by
    have ok : LeanSVM.Verify.HandlerContract.Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx initDexChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid)) = true := initDex_dispatch_ok
    unfold LeanSVM.Verify.HandlerContract.Contract.succeeded at ok
    split at ok
    · rename_i post ran
      exact ⟨post, ran⟩
    · cases ok
  obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, old, d', v', metas, _, _, writable, _, _, _, _, found,
    owned, size, magic, _, vaultIs, _⟩ :=
    initDexGenesisAndVault_proved initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx
      (initDex_setup [abiWOwnerKey]) initDex_live (by decide) (by decide) initDex_dispatch_ok
  have keys := metas
  simp only [initDexMs, initDexMetas, List.cons.injEq] at keys
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := keys
  have now : (commitIx initDexChain initDexMs [abiWOwnerKey] post).accts abiDexKey = some d' := by
    have done : runCore initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx =
        commitTx initDexChain initDexMs [abiWOwnerKey] post := by simp only [runCore, executeChainTxn, ran]
    rw [done, commitTx_writable_eq post (by decide)] at found
    simp only [reapZeroLamportAccounts] at found
    split at found
    · rename_i a at_
      split at found
      · cases found
      · cases found
        exact at_
    · cases found
  have create : EntryStep dep initDexChain (.ours initDexMs [abiWOwnerKey] validInitDexIx post.cpiCalls)
      (commitIx initDexChain initDexMs [abiWOwnerKey] post) := by
    refine .ours (cpi := defaultCpiHandler) (linked := []) (returns := fun _ _ => none)
      (defaultCpiHandler_satisfies_cpiPolicyNested _) ?_ (initDex_setup [abiWOwnerKey]).bounds unlinked_nil ?_ rfl
    · intro k signs
      cases List.mem_singleton.mp signs
      exact Or.inl ⟨trivial, show abiWOwnerKey ≠ abiVaultKey by decide⟩
    · exact ran
  have account : (commitIx initDexChain initDexMs [abiWOwnerKey] post).acctOrEmpty abiDexKey = d' :=
    AgaveAuto.acctOrEmpty_eq_of_lookup now
  refine ⟨dep, abiDexKey, commitIx initDexChain initDexMs [abiWOwnerKey] post,
    ⟨rfl, by decide, before, _, ?_, .entry handOver (.entry create (.nil _))⟩, ?_, ?_⟩
  · intro k owned
    have pid : abiVaultPid ≠ systemProgId := by decide
    have token : splTokenProgId ≠ abiVaultPid := by decide
    unfold Chain.acctOrEmpty at owned
    simp only [before, WitnessAuto.mkChain, List.find?_cons, List.find?_nil] at owned
    split at owned
    · rename_i a at_
      split at at_
      · cases at_
        exact pid owned.symm
      · split at at_
        · cases at_
          exact pid owned.symm
        · split at at_
          · cases at_
            exact token owned
          · cases at_
    · exact pid owned.symm
  · unfold IsDex dexRec
    rw [account]
    exact ⟨owned, size, magic⟩
  · have at_ : vaultOf (commitIx initDexChain initDexMs [abiWOwnerKey] post) abiDexKey = abiVaultKey := by
      unfold vaultOf dexNow
      rw [account]
      exact vaultIs
    rw [at_]
    exact ⟨rfl, rfl, fun signs => signs rfl⟩

end Percolator.Core.Proofs.Never
