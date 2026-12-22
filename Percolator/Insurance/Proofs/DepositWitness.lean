import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.DepositWorks

/-!
# Percolator.Insurance.Proofs.DepositWitness

Op 1 `Deposit`: 1,000 units into a pool with 2,000 shares and 10,000 units of cash (`DepositNV`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Svm.WitnessKit
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit
open DepositRun DepositStages DepositPayment DepositWorks CallForward
open Percolator.Insurance.Audit Percolator.Insurance.Abi

abbrev chain : Chain := cpiDepositZeroChain
abbrev ix : ByteArray := depositIxMin 1000 1
/-- Same accounts, but the vault pays itself. -/
abbrev selfPay : List TxAccMeta :=
  depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey insVaultKey insMintKey insVaultKey
    splTokenProgId insCoreProgKey

/-- Every account of the chain is small and has lamports. -/
theorem small {k : Pubkey} {r : ChainAcct} (h : chain.accts k = some r) :
    r.data.size ≤ 10000 ∧ r.lamports ≠ 0 := by
  simp only [chain, cpiDepositZeroChain, mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, rfl⟩ := h
  obtain ⟨orig, hOrig, hPair⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hFind)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hOrig
  rcases hOrig with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct, mkSplTokAcct, mkSplMintAcct,
      mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

theorem bounds (ms : List TxAccMeta) (hLen : ms.length ≤ 10) : AgaveTxBounds chain ms [insOwnerKey] ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes (Nat.le_trans hLen (by decide)) (by decide) fun m _ => by
    unfold Chain.acctOrEmpty
    cases h : chain.accts m.key with
    | none => exact Nat.zero_le _
    | some r => exact Nat.le_trans (small h).1 (by decide)

theorem live (ms : List TxAccMeta) : InsLive chain ms := fun _ _ _ h => (small h).2

theorem names : Named (bounds cpiDepMs (by decide)) insPid := named_of_distinct (by decide) (by decide)

abbrev view : Query.Inputs (Fin 10) := named names

deriving instance DecidableEq for DepositRead
deriving instance DecidableEq for DepositPlan
deriving instance DecidableEq for Except

def seen : DepositRead :=
  { amount := 1000, minShares := 1, nav := 10_000, total := 2_000, shares := 1_000, oldMin := 1_000
    op := poolDepositOp 0, poolKey := insInstantPoolKey, ownerKey := insOwnerKey }

theorem read : depositRead.eval view = .ok seen := by
  decide +kernel

theorem price : (depositPrice seen chain.slot).eval = .ok { minted := 200, newTotal := 2_200, newShares := 1_200 } := by
  decide +kernel

theorem checks : ∀ q ∈ deposit.specs, q.2.Sat view q.1 := by
  refine (checkSpecs_eval_ok_iff (l := 17) deposit.specs view).mp ?_
  decide +kernel

theorem granted : ∀ e ∈ (depositCpi.entries seen chain.slot
      { minted := 200, newTotal := 2_200, newShares := 1_200 }).list,
    Granted (slots (bounds cpiDepMs (by decide)) insPid) (LeanSVM.Verify.VerifiedHandler.prefixIndex 10 names.len e.1)
      e.2.1 e.2.2 := by
  have all : ∀ e ∈ [(dex, true, false), (mkt, true, false), (owner, false, true), (src, true, false),
      (mint, false, false), (vault, true, false), (token, false, false)],
      (view.acct e.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
        (e.2.1 = true → view.writable e.1 = true ∧ (view.acct e.1).executable = false) ∧
        (e.2.2 = true → view.key e.1 ∈ [insOwnerKey]) := by
    decide +kernel
  intro e he
  obtain ⟨size, write, sign⟩ := all e he
  exact ⟨names.full _, size, write, sign⟩

theorem depositNV : DepositNV := by
  obtain ⟨post, hOk⟩ := deposit_works (by decide) (by decide +kernel) names (by decide) checks read price
    (by decide +kernel) granted
  refine ⟨chain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey, insDexKey, insMktKey, insUserTokKey, insMintKey,
    insVaultKey, insCoreProgKey, acceptAll, bounds _ (by decide), live _,
    bounds _ (by decide), by decide +kernel, ?_, ?_⟩
  · exact congrArg HandlerContract.Contract.succeeded hOk
  · unfold insCpiOk HandlerContract.Contract.succeeded
    split
    · next hBad =>
      rw [dispatch_eq (bounds selfPay (by decide)) (by decide) (by decide +kernel)] at hBad
      exact absurd (named_of_tx (bounds selfPay (by decide)) hBad).distinct (by decide)
    · rfl

end Percolator.Insurance.Proofs.DepositWitness
