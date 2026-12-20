import Percolator.Governance.Proofs.Governance
import Percolator.Governance.Abi.Governance
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.GovernanceNV

Concrete outer-existential (`∃`) 1-to-1 non-vacuity witnesses (`*NV`) for every universal
promise in `Percolator.Governance.Audit.AllPromises`, reusing the exact real-entrypoint
fixtures from `Percolator.Governance.Abi.Governance` via kernel-checked `decide +kernel` +
the universal proofs in `Percolator.Governance.Proofs.Governance`.
Assembles `audit_complete : Percolator.Governance.Audit.AllPromises` and runs full namespace
hygiene & axiom audits (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Svm.WitnessKit
open LeanSVM.Verify
open LeanSVM.Verify.DslLedger
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit
open Percolator.Governance.Abi

/-! ### 1. Concrete `GovTxBounds` & Real-Dispatch `govOk` Certificates (`decide +kernel`) -/

private theorem finPass_bounds :
    GovTxBounds finalizePassChain finMs [] finalizeProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem finNoMaj_bounds :
    GovTxBounds finalizeNoMajChain finMs [] finalizeProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem vetoPass_bounds :
    GovTxBounds vetoPassChain vetoMs [] vetoProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem vetoLow_bounds :
    GovTxBounds vetoLowVotesChain vetoMs [] vetoProposalIx :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem badOp_bounds :
    GovTxBounds finalizePassChain finMs [] (ByteArray.mk #[11]) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem unlockNoSig_bounds :
    GovTxBounds unlockPassChain unlockMs [] (unlockVoteIx 200) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem unlockSig_bounds :
    GovTxBounds unlockPassChain unlockMs [abiOwnerKey] (unlockVoteIx 200) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem finPass_ok :
    govOk finalizePassChain abiGovPid finMs [] finalizeProposalIx = true := by
  decide +kernel

private theorem vetoPass_ok :
    govOk vetoPassChain abiGovPid vetoMs [] vetoProposalIx = true := by
  decide +kernel

private theorem unlockSig_ok :
    govOk unlockPassChain abiGovPid unlockMs [abiOwnerKey] (unlockVoteIx 200) = true := by
  decide +kernel

/-! ### 2. Paired 1-to-1 Outer-Existential `*NV` Witnesses -/

theorem finalizeProposalStrictMajorityNV_proved : FinalizeProposalStrictMajorityNV := by
  have hB := finPass_bounds
  have hOk := finPass_ok
  have hPost := finalizeProposalStrictMajority_proved finalizePassChain abiGovPid
    ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] [] finalizeProposalIx
    hB (by decide +kernel) (by decide) (by decide) hOk
  obtain ⟨_, _, _, _, _, _, _, ⟨p', hAt, hCon, _⟩, hOther⟩ := hPost
  have hO := hOther abiOtherKey abiOtherAcct (by decide) rfl (by decide)
  exact ⟨finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey, abiOtherKey,
    mkProposalAcct abiPropKey 0 0 0 1 abiOtherKey 100 1000 600, p', abiOtherAcct,
    hB, rfl, rfl, by decide, by decide, by decide +kernel,
    hOk, hAt, hCon, hO⟩

theorem finalizeProposalRejectsNoMajorityOrLateNV_proved :
    FinalizeProposalRejectsNoMajorityOrLateNV := by
  have hRej := finalizeProposalRejectsNoMajorityOrLate_proved finalizeNoMajChain abiGovPid
    ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] [] finalizeProposalIx
    finNoMaj_bounds (by decide) (by decide) (.inl (by decide +kernel))
  exact ⟨finalizeNoMajChain, finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey,
    finNoMaj_bounds, finPass_bounds, hRej.1, hRej.2, finPass_ok⟩

theorem vetoProposalAtomicFlipNV_proved : VetoProposalAtomicFlipNV := by
  have hB := vetoPass_bounds
  have hOk := vetoPass_ok
  have hPost := vetoProposalAtomicFlip_proved vetoPassChain abiGovPid
    ⟨abiVetoKey, true⟩ ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] []
    vetoProposalIx hB (by decide +kernel) (by decide +kernel) (by decide) (by decide) hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨vp', op', hAtVp, hAtOp, hConVp, hConOp, _, _⟩, hOther⟩ :=
    hPost
  have hO := hOther abiOtherKey abiOtherAcct (by decide) (by decide) rfl (by decide)
  have hOpCon : ProposalPassedContract abiGovPid abiRealmKey
      (mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600) := by
    refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact ⟨vetoPassChain, abiGovPid, abiVetoKey, abiPropKey, abiRealmKey, abiMintKey, abiOtherKey,
    mkProposalAcct abiVetoKey 0 3 0 2 abiPropKey 110 1000 700,
    mkProposalAcct abiPropKey 1 0 0 1 abiOtherKey 100 1000 600,
    vp', op', abiOtherAcct,
    hB, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide +kernel, hOpCon, hOk, hAtVp, hAtOp, hConVp, hConOp, hO⟩

theorem vetoProposalRejectsInsufficientOrUnpassedNV_proved :
    VetoProposalRejectsInsufficientOrUnpassedNV := by
  have hRej := vetoProposalRejectsInsufficientOrUnpassed_proved vetoLowVotesChain abiGovPid
    ⟨abiVetoKey, true⟩ ⟨abiPropKey, true⟩ ⟨abiRealmKey, false⟩ ⟨abiMintKey, false⟩ [] []
    vetoProposalIx vetoLow_bounds (by decide) (by decide) (.inl (by decide +kernel))
  exact ⟨vetoLowVotesChain, vetoPassChain, abiGovPid, abiVetoKey, abiPropKey, abiRealmKey,
    abiMintKey, vetoLow_bounds, vetoPass_bounds, hRej.1, hRej.2, vetoPass_ok⟩

theorem escrowLedgerPreservedAcrossLocalOpsNV_proved : EscrowLedgerPreservedAcrossLocalOpsNV := by
  have hNd : [abiEscrowKey].Nodup := by decide
  have hLive : LiveKeys finalizePassChain [abiVaultKey, abiEscrowKey] := by
    intro k hk a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · have hEq : finalizePassChain.accts abiVaultKey =
          some (mkSplTokAcct abiVaultKey abiEscAuthKey 500) := rfl
      rw [hEq] at ha
      cases ha
      decide
    · have hEq : finalizePassChain.accts abiEscrowKey =
          some (mkEscrowAcct abiOwnerKey 500 100) := rfl
      rw [hEq] at ha
      cases ha
      decide
  have hSolv : (escrowLedger abiGovPid abiRealmKey [abiEscrowKey] hNd).Solvent abiVaultKey
      finalizePassChain.accts := by
    unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger sumKeys
    dsimp only
    decide +kernel
  have hPres := escrowLedgerPreservedAcrossLocalOps_proved finalizePassChain abiGovPid abiRealmKey
    abiVaultKey [abiEscrowKey] hNd finMs [] finalizeProposalIx finPass_bounds hLive
    (by decide) (.inl (by decide)) hSolv
  exact ⟨finalizePassChain, abiGovPid, abiRealmKey, abiVaultKey, abiEscrowKey, abiPropKey,
    abiMintKey, hNd, finPass_bounds, hLive, hSolv, finPass_ok, hPres⟩

theorem governanceRejectsUnknownOpcodeNV_proved : GovernanceRejectsUnknownOpcodeNV := by
  have hRej := governanceRejectsUnknownOpcode_proved finalizePassChain abiGovPid finMs []
    (ByteArray.mk #[11]) badOp_bounds (.inr (by decide))
  exact ⟨finalizePassChain, abiGovPid, abiPropKey, abiRealmKey, abiMintKey,
    badOp_bounds, finPass_bounds, hRej.1, hRej.2, finPass_ok⟩

theorem unlockVoteCoinsRejectsUnsignedOrLockedNV_proved :
    UnlockVoteCoinsRejectsUnsignedOrLockedNV := by
  have hRej := unlockVoteCoinsRejectsUnsignedOrLocked_proved unlockPassChain abiGovPid
    ⟨abiRealmKey, false⟩ ⟨abiEscrowKey, true⟩ ⟨abiOwnerKey, false⟩ ⟨abiOwnTokKey, true⟩
    ⟨abiMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨abiEscAuthKey, false⟩ ⟨splTokenProgId, false⟩
    [] [] (unlockVoteIx 200) unlockNoSig_bounds (by decide) (by decide) (.inl (by simp))
  exact ⟨unlockPassChain, abiGovPid, abiRealmKey, abiEscrowKey, abiOwnerKey, abiOwnTokKey,
    abiMintKey, abiVaultKey, abiEscAuthKey, 200,
    unlockNoSig_bounds, unlockSig_bounds, by decide, hRej.1, hRej.2, unlockSig_ok⟩

/-! ### 3. Master Audited Theorem (`audit_complete`) & Strict Hygiene/Axiom Audits -/

/-- Master kernel-checked proof of all 7 universal governance promises + all 7 paired 1-to-1
    concrete outer-existential `*NV` witnesses. -/
theorem audit_complete : Percolator.Governance.Audit.AllPromises := by
  unfold Percolator.Governance.Audit.AllPromises
  exact ⟨finalizeProposalStrictMajority_proved, finalizeProposalStrictMajorityNV_proved,
    finalizeProposalRejectsNoMajorityOrLate_proved, finalizeProposalRejectsNoMajorityOrLateNV_proved,
    vetoProposalAtomicFlip_proved, vetoProposalAtomicFlipNV_proved,
    vetoProposalRejectsInsufficientOrUnpassed_proved, vetoProposalRejectsInsufficientOrUnpassedNV_proved,
    escrowLedgerPreservedAcrossLocalOps_proved, escrowLedgerPreservedAcrossLocalOpsNV_proved,
    governanceRejectsUnknownOpcode_proved, governanceRejectsUnknownOpcodeNV_proved,
    unlockVoteCoinsRejectsUnsignedOrLocked_proved, unlockVoteCoinsRejectsUnsignedOrLockedNV_proved⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."
#print axioms Percolator.Governance.Proofs.audit_complete

end Percolator.Governance.Proofs
