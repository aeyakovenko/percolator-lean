import Percolator.Governance.Proofs.GovDslEq
import Percolator.Governance.Proofs.Helpers

/-!
# Percolator.Governance.Proofs.Governance

`GovernanceRejectsUnknownOpcode`: an instruction without data or with an unknown opcode is refused.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslLedger
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

theorem governanceRejectsUnknownOpcode_proved : GovernanceRejectsUnknownOpcode := by
  intro c pid ms sg ix hB hBad
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  rcases hBad with hZero | hGe11
  · have hErr : GovernanceModule.dispatch ACC_MEM_LO b.sPre =
        .err Err.invalidInstructionData b.sPre := by
      have hParse := (TxForward.fwd_parseIxOnly b).run
      have hLen : (TxBuilderAuto.ixSlice b).len.toNat = 0 := by
        have h := b.ixSlice_len_toNat
        rw [hZero] at h
        exact h
      have hLt : decide ((TxBuilderAuto.ixSlice b).len ≥ 1) = false := by
        rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, hLen]
        decide
      unfold GovernanceModule.dispatch
      simp [DslEvent.verifiedBody, Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLt, SolanaM.fail]
    dsimp only [govOk, runGov, executeChainTxn]
    rw [← hS, hErr]
    exact ⟨rfl, rfl⟩
  · have hPos : 0 < ix.size := by
      cases hSz : ix.size with
      | zero =>
        have hRd : byteArrayRead ix 0 = 0 := by simp [byteArrayRead, hSz]
        rw [hRd] at hGe11
        exact absurd hGe11 (by decide)
      | succ k => exact Nat.succ_pos k
    have hErr : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .err GErr.badOp b.sPre := by
      rw [dispatch_eq_of_tag hB.1 hPos]
      have hNe : ∀ k : UInt8, k.toNat < 11 → (byteArrayRead ix 0 == k) = false := by
        intro k hk
        rw [beq_eq_false_iff_ne]
        intro hEq
        rw [hEq] at hGe11
        omega
      simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
        hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
        hNe 8 (by decide), hNe 9 (by decide), hNe 10 (by decide)]
      rfl
    dsimp only [govOk, runGov, executeChainTxn]
    rw [← hS, hErr]
    exact ⟨rfl, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
