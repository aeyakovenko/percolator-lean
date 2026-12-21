import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesOp5Step1

/-!
# Percolator.Incentives.Proofs.IncentivesOp5NV

Constructive non-vacuity witness for Op 5 (`Op5AllocRecordNV`):
composes `allocRecPrefix_spec` + `op5_step_alloc` (Step 1: `systemAllocateWithSeeds`)
with Step 2 (`Token2022.systemAssignWithSeeds`) on `ixOp5Zero` (`kind = 2`, `lamports = 0`,
`size = AppliedProposal.size = 80`).
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private def ixOp5Zero : ByteArray := ixOp5 2 0 incCfgKey incPropKey

private theorem op5_prefix_eval :
    (match allocRecPrefix ACC_MEM_LO
        (serializeTx cOp5 (op5Ms incPayerKey incAppliedKey) [incPayerKey] ixOp5Zero incPid) with
      | .ok _ _ => true | .err _ _ => false) = true := by decide +kernel

private theorem pubkeyCopy_fields {dst src : Ptr} {s t : SvmState}
    (h : pubkeyCopy dst src s = .ok () t) :
    t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨rfl, rfl⟩

private theorem sc_step_pre2 {b2 sp buf progId : Ptr} {t1 s2a s2b : SvmState}
    (hSc : CpiScratchFrame b2 sp t1 s2a)
    (h152 : b2.toNat ≤ (b2 + 152 + 0).toNat ∧ (b2 + 152 + 0).toNat + 8 ≤ sp.toNat)
    (h160 : b2.toNat ≤ (b2 + 152 + 8).toNat ∧ (b2 + 152 + 8).toNat + 8 ≤ sp.toNat)
    (h112 : b2.toNat ≤ (b2 + 112 + 0).toNat ∧ (b2 + 112 + 0).toNat + 4 ≤ sp.toNat)
    (h116 : b2.toNat ≤ (b2 + 112 + 4).toNat ∧ (b2 + 112 + 4).toNat + 32 ≤ sp.toNat)
    (hPk : pubkeyCopy (b2 + 112 + 4) progId
      (((s2a.writeU64 (b2 + 152 + 0) (buf + 8)).writeU64 (b2 + 152 + 8) 4).writeU32
        (b2 + 112 + 0) 1) = .ok () s2b) :
    CpiScratchFrame b2 sp t1 s2b :=
  CpiScratchFrame.step_pubkeyCopy
    (CpiScratchFrame.step_storeU32
      (CpiScratchFrame.step_storeU64
        (CpiScratchFrame.step_storeU64 hSc h152 (storeU64_eq _ _ _ _))
        h160 (storeU64_eq _ _ _ _))
      h112 (storeU32_eq _ _ _ _))
    h116 hPk

private theorem b2_bounds {buf : Ptr} {t1 : SvmState}
    (hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104) (hT1Sp : t1.stackSp = buf - 144)
    (hStackBig : 512 ≤ STACK_MEM_HI.toNat) :
    let b2 := t1.stackSp - 168
    b2.toNat + 168 < 2 ^ 64 ∧
    t1.stackSp.toNat ≤ buf.toNat ∧
    t1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ((4 : UInt64) ≠ 0 → buf + 8 ≠ 0) ∧
    CpiScratchBudget t1 168 b2 ∧
    (b2 + 40).toNat = b2.toNat + 40 ∧
    (b2 + 56).toNat = b2.toNat + 56 ∧
    (b2 + 72).toNat = b2.toNat + 72 ∧
    (b2 + 112 + 4).toNat + 32 ≤ 2 ^ 64 ∧
    (b2 + 152).toNat = b2.toNat + 152 ∧
    (b2.toNat ≤ (b2 + 152 + 0).toNat ∧ (b2 + 152 + 0).toNat + 8 ≤ t1.stackSp.toNat) ∧
    (b2.toNat ≤ (b2 + 152 + 8).toNat ∧ (b2 + 152 + 8).toNat + 8 ≤ t1.stackSp.toNat) ∧
    (b2.toNat ≤ (b2 + 112 + 0).toNat ∧ (b2 + 112 + 0).toNat + 4 ≤ t1.stackSp.toNat) ∧
    (b2.toNat ≤ (b2 + 112 + 4).toNat ∧ (b2 + 112 + 4).toNat + 32 ≤ t1.stackSp.toNat) ∧
    b2.toNat + 40 + 16 * 1 + 56 * 1 ≤ t1.stackSp.toNat ∧
    (b2 + 72).toNat + 8 ≤ STACK_MEM_HI.toNat := by
  let b2 := t1.stackSp - 168
  have hlt := STACK_MEM_HI.toNat_lt
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h168 : (168 : UInt64).toNat = 168 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hSub1 : (144 : UInt64).toNat ≤ buf.toNat := by
    rw [h144, hBufNat]
    omega
  have hT1SpNat : t1.stackSp.toNat = buf.toNat - 144 := by
    rw [hT1Sp, u64_sub_toNat_noWrap hSub1, h144]
  have hSub2 : (168 : UInt64).toNat ≤ t1.stackSp.toNat := by
    rw [h168, hT1SpNat, hBufNat]
    omega
  have hb2Nat : b2.toNat = t1.stackSp.toNat - 168 := by
    change (t1.stackSp - 168).toNat = _
    rw [u64_sub_toNat_noWrap hSub2, h168]
  have hBuf8NW : buf.toNat + (8 : UInt64).toNat < 2 ^ 64 := by
    rw [h8Off, hBufNat]
    omega
  have hBuf8Nz : (4 : UInt64) ≠ 0 → buf + 8 ≠ 0 := fun _ h => by
    have h0 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap hBuf8NW, h8Off, hZ0] at h0
    omega
  have hb2Hi : b2.toNat + 168 < 2 ^ 64 := by
    rw [hb2Nat, hT1SpNat, hBufNat]
    omega
  have hSpLeBuf : t1.stackSp.toNat ≤ buf.toNat := by
    rw [hT1SpNat]
    exact Nat.sub_le _ _
  have hSpLeStack : t1.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hT1SpNat, hBufNat]
    omega
  have hAdd (k : Nat) (hk : k ≤ 168) : (b2 + UInt64.ofNat k).toNat = b2.toNat + k :=
    u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hb2Hi)
  have hB2_40 : (b2 + 40).toNat = b2.toNat + 40 := hAdd 40 (by decide)
  have hB2_56 : (b2 + 56).toNat = b2.toNat + 56 := hAdd 56 (by decide)
  have hB2_72 : (b2 + 72).toNat = b2.toNat + 72 := hAdd 72 (by decide)
  have hB2_112 : (b2 + 112).toNat = b2.toNat + 112 := hAdd 112 (by decide)
  have hB2_116 : (b2 + 116).toNat = b2.toNat + 116 := hAdd 116 (by decide)
  have hB2_152 : (b2 + 152).toNat = b2.toNat + 152 := hAdd 152 (by decide)
  have hB2_160 : (b2 + 160).toNat = b2.toNat + 160 := hAdd 160 (by decide)
  have hB2EqSp : b2.toNat + 168 = t1.stackSp.toNat := by
    rw [hb2Nat, hT1SpNat, hBufNat]
    omega
  have h116NW : (b2 + 112 + 4).toNat + 32 ≤ 2 ^ 64 := by
    rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hB2_116]
    omega
  have h152 : b2.toNat ≤ (b2 + 152 + 0).toNat ∧ (b2 + 152 + 0).toNat + 8 ≤ t1.stackSp.toNat := by
    rw [u64_add_0, hB2_152, ← hB2EqSp]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h160 : b2.toNat ≤ (b2 + 152 + 8).toNat ∧ (b2 + 152 + 8).toNat + 8 ≤ t1.stackSp.toNat := by
    rw [u64_add_assoc, show (152 : UInt64) + 8 = 160 from rfl, hB2_160, ← hB2EqSp]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h112 : b2.toNat ≤ (b2 + 112 + 0).toNat ∧ (b2 + 112 + 0).toNat + 4 ≤ t1.stackSp.toNat := by
    rw [u64_add_0, hB2_112, ← hB2EqSp]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h116 : b2.toNat ≤ (b2 + 112 + 4).toNat ∧ (b2 + 112 + 4).toNat + 32 ≤ t1.stackSp.toNat := by
    rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hB2_116, ← hB2EqSp]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hFitHi : b2.toNat + 40 + 16 * 1 + 56 * 1 ≤ t1.stackSp.toNat := by
    rw [← hB2EqSp]
    omega
  have h72Stack : (b2 + 72).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    rw [hB2_72]
    omega
  have hBud2 : CpiScratchBudget t1 168 b2 :=
    ⟨⟨by
        rw [hT1SpNat, hBufNat]
        omega, hSpLeStack⟩,
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [h168, hT1SpNat, hBufNat]
        omega), rfl⟩
  exact ⟨hb2Hi, hSpLeBuf, hSpLeStack, hBuf8Nz, hBud2, hB2_40, hB2_56, hB2_72, h116NW, hB2_152,
    h152, h160, h112, h116, hFitHi, h72Stack⟩

private theorem op5_step2_reads {b2 buf : Ptr} {s2a s2b u2 : SvmState}
    (hb2Hi : b2.toNat + 168 < 2 ^ 64)
    (hS2bOut : ∀ x, ¬ inSpan (b2 + 112 + 4) 32 x →
      s2b.mem x = (((s2a.writeU64 (b2 + 152 + 0) (buf + 8)).writeU64 (b2 + 152 + 8) 4).writeU32
        (b2 + 112 + 0) 1).mem x)
    (hOut2 : ∀ x, ¬ inSpanNat (b2 + 0) 112 x → u2.mem x = s2b.mem x) :
    memReadU64 u2.mem (b2 + 152) = buf + 8 ∧
    memReadU64 u2.mem (b2 + 152 + 8) = 4 ∧
    memReadU32 u2.mem (b2 + 112) = 1 := by
  let s2b1 := s2a.writeU64 (b2 + 152 + 0) (buf + 8)
  let s2b2 := s2b1.writeU64 (b2 + 152 + 8) 4
  let s2b0 := s2b2.writeU32 (b2 + 112 + 0) 1
  have h4Off : (4 : UInt64).toNat = 4 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have h152Off : (152 : UInt64).toNat = 152 := rfl
  have hAdd (k : Nat) (hk : k ≤ 168) : (b2 + UInt64.ofNat k).toNat = b2.toNat + k :=
    u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hb2Hi)
  have hB2_112 : (b2 + 112).toNat = b2.toNat + 112 := hAdd 112 (by decide)
  have hB2_116 : (b2 + 116).toNat = b2.toNat + 116 := hAdd 116 (by decide)
  have hB2_152 : (b2 + 152).toNat = b2.toNat + 152 := hAdd 152 (by decide)
  have hB2_160 : (b2 + 160).toNat = b2.toNat + 160 := hAdd 160 (by decide)
  have hA116 : b2 + 112 + 4 = b2 + 116 := by
    rw [u64_add_assoc]
    rfl
  have hA160 : b2 + 152 + 8 = b2 + 160 := by
    rw [u64_add_assoc]
    rfl
  have h112_0 : (b2 + 112 + 0).toNat = b2.toNat + 112 := by
    rw [u64_add_0]
    exact hB2_112
  have h160_0 : (b2 + 152 + 8).toNat = b2.toNat + 160 := by
    rw [hA160]
    exact hB2_160
  refine ⟨?_, ?_, ?_⟩
  · have hEq : memReadU64 u2.mem (b2 + 152) = s2b0.readU64 (b2 + 152) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
        have hA : b2 + 152 + UInt64.ofNat k = b2 + UInt64.ofNat (152 + k) := by
          rw [u64_add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
          omega
        rw [hA]
        have h1 := hOut2 _ fun hIn => by
          unfold inSpanNat at hIn
          rw [u64_add_0, hAdd (152 + k) (by omega)] at hIn
          omega
        have h2 := hS2bOut (b2 + UInt64.ofNat (152 + k)) fun hIn => by
          unfold inSpan at hIn
          rw [hA116, hB2_116, hAdd (152 + k) (by omega)] at hIn
          omega
        exact h1.trans h2
    rw [hEq]
    have hEq2 : s2b0.readU64 (b2 + 152) = s2b1.readU64 (b2 + 152) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hN1 : ¬ inSpan (b2 + 112 + 0) 4 x := fun hIn => by
          unfold inSpan at hIn
          omega
        have hN2 : ¬ inSpan (b2 + 152 + 8) 8 x := fun hIn => by
          unfold inSpan at hIn
          omega
        have h1 := mem_writeU32_outside s2b2 (b2 + 112 + 0) x 1 (by omega) hN1
        have h2 := mem_writeU64_outside_span s2b1 (b2 + 152 + 8) x 4 (by omega) hN2
        exact h1.trans h2
    rw [hEq2]
    dsimp only [s2b1]
    rw [u64_add_0]
    exact readU64_writeU64_same' s2a (b2 + 152) (buf + 8)
  · have hEq : memReadU64 u2.mem (b2 + 152 + 8) = s2b0.readU64 (b2 + 152 + 8) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
        have hA : b2 + 152 + 8 + UInt64.ofNat k = b2 + UInt64.ofNat (160 + k) := by
          rw [u64_add_assoc, u64_add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
          omega
        rw [hA]
        have h1 := hOut2 _ fun hIn => by
          unfold inSpanNat at hIn
          rw [u64_add_0, hAdd (160 + k) (by omega)] at hIn
          omega
        have h2 := hS2bOut (b2 + UInt64.ofNat (160 + k)) fun hIn => by
          unfold inSpan at hIn
          rw [hA116, hB2_116, hAdd (160 + k) (by omega)] at hIn
          omega
        exact h1.trans h2
    rw [hEq]
    have hEq2 : s2b0.readU64 (b2 + 152 + 8) = s2b2.readU64 (b2 + 152 + 8) := by
      refine readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        have hN1 : ¬ inSpan (b2 + 112 + 0) 4 x := fun hIn => by
          unfold inSpan at hIn
          omega
        exact mem_writeU32_outside s2b2 (b2 + 112 + 0) x 1 (by omega) hN1
    rw [hEq2]
    exact readU64_writeU64_same' s2b1 (b2 + 152 + 8) 4
  · have hEq : memReadU32 u2.mem (b2 + 112) = s2b0.readU32 (b2 + 112) :=
      readU32_eq_of_memEqRange (s1 := u2) (s2 := s2b0) (by omega) fun x hx => by
        have h1 := hOut2 x fun hIn => by
          unfold inSpanNat at hIn
          unfold inSpan at hx
          rw [u64_add_0] at hIn
          omega
        have h2 := hS2bOut x fun hIn => by
          unfold inSpan at hIn hx
          rw [hA116, hB2_116] at hIn
          omega
        exact h1.trans h2
    rw [hEq]
    dsimp only [s2b0]
    rw [u64_add_0]
    exact readU32_writeU32_same s2b2 (b2 + 112) 1

private theorem sysAssign_compose {sysProg record : AccountView}
    {newOwner seeds seedCount b2 : Ptr} {t1 s2a s2b s2M s2I u2 t2 : SvmState}
    (hSC : (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS)) = true)
    (hSys : CPI.checkSystemProg sysProg t1 = .ok () t1)
    (hAlloc : stackAlloc 168 t1 = .ok b2 s2a)
    (hPk : pubkeyCopy (b2 + 112 + 4) newOwner
      (((s2a.writeU64 (b2 + 152 + 0) seeds).writeU64 (b2 + 152 + 8) seedCount).writeU32
        (b2 + 112 + 0) 1) = .ok () s2b)
    (hM : writeMetasList (b2 + 40) [(record, 1, 1)] s2b = .ok () s2M)
    (hI : writeInfosList (b2 + 56) [record] s2M = .ok () s2I)
    (hX : CPI.writeInstruction b2 (AccountView.keyPtr sysProg) (b2 + 40) 1 (b2 + 112) 36 s2I =
      .ok () u2)
    (hCall : (do let rc ← sysInvokeSignedC b2 (b2 + 56) 1 (b2 + 152) 1
                 SolanaM.require (rc == 0) rc) u2 = .ok () t2) :
    Token2022.systemAssignWithSeeds sysProg record newOwner seeds seedCount t1 = .ok () t2 := by
  unfold Token2022.systemAssignWithSeeds Token2022.writeSignerGroup
  rw [bind_ok hSys, bind_ok hAlloc]
  have hReq : SolanaM.require (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS))
      Err.invalidSeeds s2a = .ok () s2a := by
    simp [SolanaM.require, hSC, SolanaM.pure]
  have h1 := storeU64_eq s2a (b2 + 152) 0 seeds
  have h2 := storeU64_eq (s2a.writeU64 (b2 + 152 + 0) seeds) (b2 + 152) 8 seedCount
  have h3 := storeU32_eq ((s2a.writeU64 (b2 + 152 + 0) seeds).writeU64 (b2 + 152 + 8) seedCount)
    (b2 + 112) 0 1
  have hM' : CPI.writeMeta (b2 + 40) record 1 1 s2b = .ok () s2M := by
    rw [← writeMetasList_singleton (b2 + 40) record 1 1]
    exact hM
  have hI' : CPI.writeAccountInfo (b2 + 56) record s2M = .ok () s2I := by
    rw [← writeInfosList_singleton (b2 + 56) record]
    exact hI
  have h12 : (do
      SolanaM.require (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS)) Err.invalidSeeds
      storeU64 (b2 + 152) 0 seeds
      storeU64 (b2 + 152) 8 seedCount) s2a =
      .ok () ((s2a.writeU64 (b2 + 152 + 0) seeds).writeU64 (b2 + 152 + 8) seedCount) := by
    rw [bind_ok hReq, bind_ok h1]
    exact h2
  rw [bind_ok h12, bind_ok h3, bind_ok hPk, bind_ok hM', bind_ok hI', bind_ok hX]
  exact hCall

private theorem op5_cons_t1
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {t1 : SvmState}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hT1Orig : t1.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hT1Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr
        (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1)) 80 x →
      t1.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) :
    AgaveAuto.CallerSlotConsistent t1
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1) true := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let payer := accPtr ACC_MEM_LO specs 0
  let record := accPtr ACC_MEM_LO specs 1
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80u : (80 : UInt64).toNat = 80 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hv0 := hS1.bounds.valid_input pid
  have h0Lt : 0 < ms.length := by simp [ms, op5Ms]
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have hLen0 : 0 < specs.length := by
    rw [txAccSpecs_length]
    exact h0Lt
  have hLen1 : 1 < specs.length := by
    rw [txAccSpecs_length]
    exact h1Lt
  have hI0 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 0) h0Lt
    (nonDup_of_local hS1 (j := 0) h0Lt)
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have h1_0 : ACC_MEM_LO.toNat ≤ payer.toNat := hI0.1
  have h2_0 : payer.toNat + 88 + (c.acctOrEmpty payerKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have h1_1 : ACC_MEM_LO.toNat ≤ record.toNat := hI1.1
  have h2_1 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have hkp0 : (AccountView.keyPtr payer).toNat = payer.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 0) h0Lt (nonDup_of_local hS1 (j := 0) h0Lt)
  have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88 :=
    dataPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hT1Acc' : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (record + ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr record) 80 x → t1.mem x = s0.mem x := hT1Acc
  have hT1AccHdr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < record.toNat + 80 →
      t1.mem x = s0.mem x := by
    intro x hx1 hx2
    refine hT1Acc' x hx1
      (fun hIn => by
        unfold inSpan at hIn
        omega)
      (fun hIn => by
        unfold inSpan at hIn
        omega)
  have hT1Slot0 : ∀ x, inSlotFull payer (c.acctOrEmpty payerKey).data.size x →
      t1.mem x = s0.mem x := by
    intro x hx
    have hDisj := inSlotFull_disjoint_of_ne c ms [payerKey] ixGood pid hS1.bounds
      (i := 1) (j := 0) (x := x) h1Lt h0Lt (by decide)
      (nonDup_of_local hS1 (j := 1) h1Lt) (nonDup_of_local hS1 (j := 0) h0Lt)
    have hHx : payer.toNat ≤ x.toNat := hx.1
    refine hT1Acc' x (Nat.le_trans h1_0 hHx)
      (fun hIn => by
        unfold inSpan at hIn
        have hInR : inSlotFull record (c.acctOrEmpty (ms[1]'h1Lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact hDisj hx hInR)
      (fun hIn => by
        unfold inSpan at hIn
        have hInR : inSlotFull record (c.acctOrEmpty (ms[1]'h1Lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact hDisj hx hInR)
  have hNumEq : memReadU64 t1.mem ACC_MEM_LO = 3 := by
    have hPtr1 := hv0.accPtr_toNat (k := 1) (Nat.le_of_lt hLen1)
    have hEq := CpiCommitAuto.memReadU64_eq_of_8bytes (m1 := t1.mem) (m2 := s0.mem)
      (p := ACC_MEM_LO) fun k hk => by
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hX : (ACC_MEM_LO + UInt64.ofNat k).toNat = ACC_MEM_LO.toNat + k := by
          rw [u64_add_toNat_noWrap (by omega), hKVal]
        exact hT1AccHdr _ (by omega) (by omega)
    exact hEq.trans hv0.numAccsEq
  have hP0Eq : ACC_MEM_LO + 8 = payer := by
    unfold payer accPtr
    have hZ : accOffsetNat specs 0 = 0 := by
      cases specs with
      | nil => rfl
      | cons _ _ => rfl
    rw [hZ, show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
  have hSlot0 := hv0.slotsValid 0 hLen0
  unfold ValidAccSlot at hSlot0
  rw [nonDup_of_local hS1 (j := 0) h0Lt] at hSlot0
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot0
  have hSlot1 := hv0.slotsValid 1 hLen1
  unfold ValidAccSlot at hSlot1
  rw [nonDup_of_local hS1 (j := 1) h1Lt] at hSlot1
  simp only [Bool.false_eq_true, ↓reduceIte] at hSlot1
  have hOrig0 : t1.callerSlotOrigDataLens payer =
      some (UInt64.ofNat (c.acctOrEmpty payerKey).data.size) := by
    rw [hT1Orig]
    have hO := hv0.origDataLensOfSpecs_accPtr (k := 0) hLen0 (nonDup_of_local hS1 (j := 0) h0Lt)
    change origDataLensOfSpecs ACC_MEM_LO specs payer = _
    rw [hO]
    rfl
  have hNext0 : payer + ((UInt64.ofNat (c.acctOrEmpty payerKey).data.size +
      ABI.accStrideRoundAdd) &&& ABI.align8Mask) = record := by
    have hNC := hv0.nextCursor_at (k := 0) hLen0
    unfold AccountView.nextCursor at hNC
    simp only [bind_ok_iff, rawLoadU8_ok_iff] at hNC
    obtain ⟨dup, _, ⟨hDup, rfl⟩, hIf⟩ := hNC
    rw [hDup, hSlot0.1, beq_self_eq_true] at hIf
    simp only [↓reduceIte, bind_ok_iff, rawLoadU64_ok_iff, pure_ok_iff] at hIf
    obtain ⟨dl, _, ⟨hDl, rfl⟩, hRet, _⟩ := hIf
    have hDlEq : dl = UInt64.ofNat (c.acctOrEmpty payerKey).data.size := by
      have hL := slot_dataLen_toNat hS1 (j := 0) h0Lt
      have hSz : (c.acctOrEmpty payerKey).data.size < 2 ^ 64 := by
        have hB := hS1.bounds.2.1 ⟨payerKey, true⟩ (by simp [op5Ms])
        omega
      rw [hDl]
      exact UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSz]
        exact hL)
    rw [← hDlEq]
    exact hRet.symm
  have hNe01 : payerKey ≠ recKey := by
    have hNd := hS1.keys
    simp only [op5Ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact hNd.1.1
  have hStepRec (m : Ptr → UInt8) (hm : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → m x = t1.mem x) :
      (decodeCpiCallerSlots m t1.callerSlotOrigDataLens).find?
        (fun cs => memEq32 m cs.info.keyPtr (AccountView.keyPtr record)) =
      some ⟨⟨record + 64, AccountView.keyPtr record, record + ABI.accLamportsOffset,
        memReadU64 t1.mem (record + ABI.accDataLenOffset), AccountView.dataPtr record,
        AccountView.ownerPtr record,
        t1.mem (record + ABI.accIsSignerOffset) != 0, t1.mem (record + ABI.accIsWritableOffset) != 0⟩,
        t1.mem (record + ABI.accIsExecutableOffset) != 0⟩ := by
    have hN : memReadU64 m ACC_MEM_LO = 3 := by
      refine (CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hm _ ?_).trans hNumEq
      have hKVal : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hKVal]
      omega
    have hM0 : m payer = ABI.nonDupMarker :=
      (hm payer (by omega)).trans ((hT1Slot0 payer ⟨Nat.le_refl _, by omega⟩).trans hSlot0.1)
    have hM1 : m record = ABI.nonDupMarker :=
      (hm record (by omega)).trans ((hT1AccHdr record (by omega) (by omega)).trans hSlot1.1)
    have hK0 : memReadPubkey m (AccountView.keyPtr payer) = payerKey := by
      have hNW0 : (AccountView.keyPtr payer).toNat + 32 ≤ 2 ^ 64 := by
        rw [hkp0]
        omega
      have hEq : readPubkey { s0 with mem := m } (AccountView.keyPtr payer) =
          readPubkey s0 (AccountView.keyPtr payer) :=
        readPubkey_eq_of_memEqRange hNW0 fun x hx => by
          unfold inSpan at hx
          rw [hkp0] at hx
          exact (hm x (by omega)).trans (hT1Slot0 x ⟨by omega, by omega⟩)
      exact hEq.trans hI0.2.2.2.1
    have hK1 : memReadPubkey m (AccountView.keyPtr record) = recKey := by
      have hNW1 : (AccountView.keyPtr record).toNat + 32 ≤ 2 ^ 64 := by
        rw [hkp1]
        omega
      have hEq : readPubkey { s0 with mem := m } (AccountView.keyPtr record) =
          readPubkey s0 (AccountView.keyPtr record) :=
        readPubkey_eq_of_memEqRange hNW1 fun x hx => by
          unfold inSpan at hx
          rw [hkp1] at hx
          exact (hm x (by omega)).trans (hT1AccHdr x (by omega) (by omega))
      exact hEq.trans hI1.2.2.2.1
    have hKeyNe : memEq32 m (payer + ABI.accKeyOffset) (AccountView.keyPtr record) = false := by
      cases hB : memEq32 m (payer + ABI.accKeyOffset) (AccountView.keyPtr record) with
      | false => rfl
      | true =>
        have hEq := (memEq32_iff_memReadPubkey m (AccountView.keyPtr payer)
          (AccountView.keyPtr record)).mp hB
        rw [hK0, hK1] at hEq
        exact False.elim (hNe01 hEq)
    have hKeyEq : memEq32 m (record + ABI.accKeyOffset) (AccountView.keyPtr record) = true :=
      memEq32_self m (AccountView.keyPtr record)
    have hDlEqM : memReadU64 m (record + ABI.accDataLenOffset) =
        memReadU64 t1.mem (record + ABI.accDataLenOffset) :=
      CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hm _ (by
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), hR80, hKVal]
        omega)
    have h1Off : ABI.accIsSignerOffset.toNat = 1 := rfl
    have h2Off : ABI.accIsWritableOffset.toNat = 2 := rfl
    have h3Off : ABI.accIsExecutableOffset.toNat = 3 := rfl
    have hSigEqM : m (record + ABI.accIsSignerOffset) = t1.mem (record + ABI.accIsSignerOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h1Off]
        omega)
    have hWrtEqM : m (record + ABI.accIsWritableOffset) = t1.mem (record + ABI.accIsWritableOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h2Off]
        omega)
    have hExeEqM : m (record + ABI.accIsExecutableOffset) =
        t1.mem (record + ABI.accIsExecutableOffset) :=
      hm _ (by
        rw [u64_add_toNat_noWrap (by omega), h3Off]
        omega)
    unfold decodeCpiCallerSlots
    rw [hN, hP0Eq]
    simp only [show ((3 : UInt64) == 0) = false by decide,
      show decide ((3 : UInt64) > 255) = false by decide, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, show (3 : UInt64).toNat = 3 from rfl]
    unfold decodeCpiCallerSlotsLoop
    rw [hM0, beq_self_eq_true]
    simp only [↓reduceIte, hOrig0, Option.getD_some, hNext0]
    unfold decodeCpiCallerSlotsLoop
    rw [hM1, beq_self_eq_true]
    simp only [↓reduceIte, List.find?_cons]
    rw [hKeyNe, hKeyEq, hDlEqM, hSigEqM, hWrtEqM, hExeEqM]
    rfl
  refine Or.inr ⟨_, hStepRec t1.mem (fun _ _ => rfl), ?_, rfl, rfl, hStepRec⟩
  have hSpec1 := txAccSpecs_nonDup_fields c ms [payerKey] (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have h3 : ABI.accIsExecutableOffset.toNat = 3 := rfl
  have hO3 : (record + ABI.accIsExecutableOffset).toNat = record.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by omega), h3]
  have hE0 : t1.mem (record + ABI.accIsExecutableOffset) = 0 := by
    refine (hT1AccHdr _ (by omega) (by omega)).trans (hSlot1.2.2.2.1.trans ?_)
    rw [hSpec1.2.2.2.2.2.1]
    simp [ms, op5Ms, hRecExec]
  simp [hE0]

private theorem op5_step2_setup
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {t1 : SvmState}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hGSz : ixGood.size = 74)
    (hRecOwn : (c.acctOrEmpty recKey).owner = systemProgId)
    (hT1Priv : t1.callerSlotPrivileges =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotPrivileges)
    (hT1Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr
        (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1)) 80 x →
      t1.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ixGood pid
    let record := accPtr ACC_MEM_LO specs 1
    let sysProg := accPtr ACC_MEM_LO specs 2
    ACC_MEM_LO.toNat ≤ record.toNat ∧
    record.toNat + 72 < 2 ^ 64 ∧
    (AccountView.keyPtr record).toNat + 32 < 2 ^ 64 ∧
    (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64 ∧
    (record + ABI.accOwnerOffset).toNat + 32 < 2 ^ 64 ∧
    (record + ABI.accDataLenOffset).toNat = record.toNat + 80 ∧
    (record + ABI.accOwnerOffset).toNat = record.toNat + 40 ∧
    (AccountView.dataPtr record).toNat + 80 < 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr record).toNat ∧
    STACK_MEM_HI.toNat ≤ (AccountView.keyPtr sysProg).toNat ∧
    STACK_MEM_HI.toNat ≤ (record + ABI.accOwnerOffset).toNat ∧
    STACK_MEM_HI.toNat ≤ (record + ABI.accDataLenOffset).toNat ∧
    STACK_MEM_HI.toNat ≤ (AccountView.dataPtr record).toNat ∧
    STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat ∧
    AccWindow record ∧
    readPubkey s0 (AccountView.ownerPtr record) = systemProgId ∧
    readPubkey s0 (AccountView.keyPtr sysProg) = systemProgId ∧
    SplTokenSpecs.accCallerWritable t1 record = true ∧
    CallerAccount t1 record ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < record.toNat + 80 → t1.mem x = s0.mem x) ∧
    (∀ x, inSpan (AccountView.keyPtr sysProg) 32 x → t1.mem x = s0.mem x) ∧
    (∀ x, inSpanNat (afterAccsPtr ACC_MEM_LO specs + 8 + 10) 64 x → t1.mem x = s0.mem x) ∧
    CPI.checkSystemProg sysProg t1 = .ok () t1 := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let record := accPtr ACC_MEM_LO specs 1
  let sysProg := accPtr ACC_MEM_LO specs 2
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80u : (80 : UInt64).toNat = 80 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hv0 := hS1.bounds.valid_input pid
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have h2Lt : 2 < ms.length := by simp [ms, op5Ms]
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have hI2 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 2) h2Lt
    (nonDup_of_local hS1 (j := 2) h2Lt)
  have h1_1 : ACC_MEM_LO.toNat ≤ record.toNat := hI1.1
  have h2_1 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have h1_2 : ACC_MEM_LO.toNat ≤ sysProg.toNat := hI2.1
  have h2_2 : sysProg.toNat + 88 + (c.acctOrEmpty systemProgId).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
  have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hkp2 : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 2) h2Lt (nonDup_of_local hS1 (j := 2) h2Lt)
  have hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88 :=
    dataPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hR40 : (record + ABI.accOwnerOffset).toNat = record.toNat + 40 := by
    rw [u64_add_toNat_noWrap (by omega), h40Off]
  have hEnd : (afterAccsPtr ACC_MEM_LO specs).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := hv0.accPtr_toNat (Nat.le_refl _)
  have hFits : (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ixGood.size + 32 < 2 ^ 64 := by
    have hNW := hv0.noWrap
    have hLe := accOffsetNat_le_total (k := specs.length) (accs := specs) (Nat.le_refl _)
    have hIxN : (UInt64.ofNat ixGood.size).toNat = ixGood.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hIxN] at hNW
    dsimp only [specs, ms] at hLe hEnd ⊢
    omega
  have h18Off : (18 : UInt64).toNat = 18 := rfl
  have hIx18 : (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat =
      (afterAccsPtr ACC_MEM_LO specs).toNat + 18 := by
    rw [u64_add_assoc, show (8 : UInt64) + 10 = 18 from rfl, u64_add_toNat_noWrap (by omega), h18Off]
  have hT1Acc' : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (record + ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr record) 80 x → t1.mem x = s0.mem x := hT1Acc
  have hT1AccHdr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < record.toNat + 80 →
      t1.mem x = s0.mem x := by
    intro x hx1 hx2
    refine hT1Acc' x hx1
      (fun hIn => by
        unfold inSpan at hIn
        omega)
      (fun hIn => by
        unfold inSpan at hIn
        omega)
  have hT1SysKey : ∀ x, inSpan (AccountView.keyPtr sysProg) 32 x → t1.mem x = s0.mem x := by
    intro x hx
    unfold inSpan at hx
    have hDisj := inSlotFull_disjoint_of_ne c ms [payerKey] ixGood pid hS1.bounds
      (i := 1) (j := 2) (x := x) h1Lt h2Lt (by decide)
      (nonDup_of_local hS1 (j := 1) h1Lt) (nonDup_of_local hS1 (j := 2) h2Lt)
    have hInSys : inSlotFull sysProg (c.acctOrEmpty (ms[2]'h2Lt).key).data.size x :=
      ⟨by omega, by omega⟩
    refine hT1Acc' x (by omega)
      (fun hIn => by
        unfold inSpan at hIn
        have hInR : inSlotFull record (c.acctOrEmpty (ms[1]'h1Lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact hDisj hInSys hInR)
      (fun hIn => by
        unfold inSpan at hIn
        have hInR : inSlotFull record (c.acctOrEmpty (ms[1]'h1Lt).key).data.size x :=
          ⟨by omega, by omega⟩
        exact hDisj hInSys hInR)
  have hT1Ix : ∀ x, inSpanNat (afterAccsPtr ACC_MEM_LO specs + 8 + 10) 64 x →
      t1.mem x = s0.mem x := by
    intro x hx
    unfold inSpanNat at hx
    have hLen1 : 1 < specs.length := by
      rw [txAccSpecs_length]
      exact h1Lt
    have hP1 : record.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs 1 :=
      hv0.accPtr_toNat (k := 1) (Nat.le_of_lt hLen1)
    have hTot1 : accOffsetNat specs 1 + (specs[1]'hLen1).stride.toNat ≤
        accOffsetNat specs specs.length := accOffsetNat_add_stride_le_total hLen1
    have hSlot1 := hv0.slotsValid 1 hLen1
    unfold ValidAccSlot at hSlot1
    rw [nonDup_of_local hS1 (j := 1) h1Lt] at hSlot1
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlot1
    have hStrBd := accStride_bounds (specs[1]'hLen1).dataLen hSlot1.2.2.2.2.2.2.2.2
    have hStrEq : (specs[1]'hLen1).stride =
        ((specs[1]'hLen1).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      rw [nonDup_of_local hS1 (j := 1) h1Lt]
      rfl
    have hRecLtAfter : record.toNat + 88 + 80 ≤ (afterAccsPtr ACC_MEM_LO specs).toNat := by
      rw [hStrEq] at hTot1
      omega
    refine hT1Acc' x (by omega)
      (fun hIn => by
        unfold inSpan at hIn
        omega)
      (fun hIn => by
        unfold inSpan at hIn
        omega)
  have hRecOwnS0 : readPubkey s0 (AccountView.ownerPtr record) = systemProgId := by
    have hO1 := hI1.2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hO1
    exact hO1.trans hRecOwn
  have hSysKeyS0 : readPubkey s0 (AccountView.keyPtr sysProg) = systemProgId := by
    have hK2 := hI2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hK2
    exact hK2
  have hPrivT1 : SplTokenSpecs.accCallerWritable t1 record = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [payerKey] ixGood pid
      hS1.bounds hT1Priv h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)).mpr
      (hS1.metaWritable ⟨1, h1Lt⟩ rfl)
  have hCallerT1 : CallerAccount t1 record := by
    have h0 := hS1.callerAccount ⟨1, h1Lt⟩
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [hT1Priv]
    exact h0.2.2
  have hSysT1 : CPI.checkSystemProg sysProg t1 = .ok () t1 :=
    checkSystemProg_succeeds (by
      have hEq : readPubkey t1 (AccountView.keyPtr sysProg) =
          readPubkey s0 (AccountView.keyPtr sysProg) :=
        readPubkey_eq_of_memEqRange (by omega) hT1SysKey
      exact hEq.trans hSysKeyS0)
  have hRecWin : AccWindow record := ⟨by omega, by omega⟩
  have hRec72NW : record.toNat + 72 < 2 ^ 64 := by omega
  have hRecKeyNW : (AccountView.keyPtr record).toNat + 32 < 2 ^ 64 := by omega
  have hSysKeyNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64 := by omega
  have hRecOwnNW : (record + ABI.accOwnerOffset).toNat + 32 < 2 ^ 64 := by omega
  have hRecDPNW : (AccountView.dataPtr record).toNat + 80 < 2 ^ 64 := by omega
  have hRecKeyLo : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr record).toNat := by omega
  have hSysKeyLo : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr sysProg).toNat := by omega
  have hRecOwnLo : STACK_MEM_HI.toNat ≤ (record + ABI.accOwnerOffset).toNat := by omega
  have hRec80Lo : STACK_MEM_HI.toNat ≤ (record + ABI.accDataLenOffset).toNat := by omega
  have hRecDPLo : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr record).toNat := by omega
  have hIxLo : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat := by omega
  exact ⟨h1_1, hRec72NW, hRecKeyNW, hSysKeyNW, hRecOwnNW, hR80, hR40, hRecDPNW,
    hRecKeyLo, hSysKeyLo, hRecOwnLo, hRec80Lo, hRecDPLo, hIxLo,
    hRecWin, hRecOwnS0, hSysKeyS0, hPrivT1, hCallerT1, hT1AccHdr, hT1SysKey, hT1Ix, hSysT1⟩

private theorem op5_step_assign
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {mid t1 : SvmState}
    {seeds : List UInt8}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hGSz : ixGood.size = 74)
    (hRecOwn : (c.acctOrEmpty recKey).owner = systemProgId)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hT1Sp : t1.stackSp =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104 - 144)
    (hT1Cpi : t1.cpiHandler = defaultCpiHandler)
    (hT1CP : t1.callerProgramId =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId)
    (hT1Priv : t1.callerSlotPrivileges =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotPrivileges)
    (hT1Orig : t1.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hT1Base : t1.cpiBaselineMem = none)
    (hT1Link : t1.linkedCalleeProgs = [])
    (hT1TxLe : t1.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hT1Buf : ∀ x, inSpanNat
      ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104) 72 x →
      t1.mem x = mid.mem x)
    (hT1Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr
        (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1)) 80 x →
      t1.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x)
    (hT1LenLe : (t1.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset)).toNat ≤ 80)
    (hT1Zero : memAllZero t1.mem
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1))
      (t1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accDataLenOffset)).toNat = true)
    (hPdaDig : pdaDerive seeds
        (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId =
      memReadBytes (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem
        (AccountView.keyPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1)) 32)
    (hPdaOff : Ed25519.isOffCurveBytes (pdaDerive seeds
        (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId) = true)
    (hSeedsDec : ∀ m,
      (∀ x, inSpanNat
          ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104) 72 x →
        m x = mid.mem x) →
      (∀ x, inSpanNat
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) + 8 + 10) 64 x →
        m x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) →
      decodeSignerSeedGroup m
        ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104 + 8) 4 =
        some seeds) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ixGood pid
    let record := accPtr ACC_MEM_LO specs 1
    let sysProg := accPtr ACC_MEM_LO specs 2
    let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size
    let buf := s0.stackSp - 104
    ∃ t2, Token2022.systemAssignWithSeeds sysProg record progId (buf + 8) 4 t1 = .ok () t2 ∧
      0 < t2.cpiTrace.length := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let record := accPtr ACC_MEM_LO specs 1
  let sysProg := accPtr ACC_MEM_LO specs 2
  let progId := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size
  let buf := s0.stackSp - 104
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackBig : 512 ≤ STACK_MEM_HI.toNat := by decide
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104 := by
    dsimp only [buf]
    rw [hSp0]
    exact u64_sub_toNat_noWrap (by omega)
  have hConsT1 : AgaveAuto.CallerSlotConsistent t1 record true :=
    op5_cons_t1 hS1 hRecExec hT1Orig hT1Acc
  obtain ⟨hRecLo, hRec72NW, hRecKeyNW, hSysKeyNW, hRecOwnNW, hR80, hR40, hRecDPNW,
    hRecKeyLo, hSysKeyLo, hRecOwnLo, hRec80Lo, hRecDPLo, hIxLo,
    hRecWin, hRecOwnS0, hSysKeyS0, hPrivT1, hCallerT1, hT1AccHdr, hT1SysKey, hT1Ix, hSysT1⟩ :=
    op5_step2_setup hS1 hGSz hRecOwn hT1Priv hT1Acc
  have hRL8 : record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  let b2 := t1.stackSp - 168
  obtain ⟨hb2Hi, hSpLeBuf, hSpLeStack, hBuf8Nz, hBud2, hB2_40, hB2_56, hB2_72, h116NW, hB2_152,
    hR152, hR160, hR112, hR116, hFitHi, h72Stack⟩ :=
    b2_bounds hBufNat hT1Sp hStackBig
  have hAlloc2 := CpiScratchBudget.alloc_frame (s := t1) (reserve := 168) (by decide)
    hBud2.room hBud2.bufNz
  let s2a : SvmState := { t1 with stackSp := b2 }
  have hSc2a : CpiScratchFrame b2 t1.stackSp t1 s2a := hAlloc2.2.2
  let s2b0 := ((s2a.writeU64 (b2 + 152 + 0) (buf + 8)).writeU64 (b2 + 152 + 8) 4).writeU32
    (b2 + 112 + 0) 1
  obtain ⟨s2b, hPkCopy⟩ := pubkeyCopy_ok (b2 + 112 + 4) progId s2b0
  have hSc2b : CpiScratchFrame b2 t1.stackSp t1 s2b :=
    sc_step_pre2 hSc2a hR152 hR160 hR112 hR116 hPkCopy
  let L2 := metasFirstLayout b2 [(record, 1, 1)] [record] (b2 + 152) 1
  have hFit2 : L2.Fits b2 t1.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hFitHi hSpLeStack (by
        simp only [List.length_singleton]
        decide) (by
        simp only [List.length_singleton]
        decide)
  have hS2bOut : ∀ x, ¬ inSpan (b2 + 112 + 4) 32 x → s2b.mem x = s2b0.mem x :=
    fun x hx => WritesWithin.pubkeyCopy (b2 + 112 + 4) progId h116NW s2b0 () s2b hPkCopy x hx
  obtain ⟨s2M, hM2⟩ := writeMetasList_ok L2.entries L2.metasPtr s2b
  obtain ⟨s2I, hI2W⟩ := writeInfosList_ok L2.views L2.infosPtr s2M
  obtain ⟨u2, hX2⟩ := writeInstruction_ok L2.ixPtr (AccountView.keyPtr sysProg) L2.metasPtr
    (UInt64.ofNat L2.entries.length) (b2 + 112) 36 s2I
  have hU2Fields := marshal1_fields hM2 hI2W hX2
  have hPkFields := pubkeyCopy_fields hPkCopy
  have hBase2 : u2.cpiBaselineMem = none := hU2Fields.1.trans (hPkFields.1.trans hT1Base)
  have hLink2 : u2.linkedCalleeProgs = [] := hU2Fields.2.trans (hPkFields.2.trans hT1Link)
  obtain ⟨wire2, hMPtr2, hScU2, hOut2⟩ := hBud2.marshal_metasFirst_within (wAll := 112)
    (kM := 40) (kI := 56) (wM := 16) (wI := 56) sysProg ⟨b2 + 112, 36⟩ hFit2 hSc2b
    (fun a ha => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    hM2 hI2W hX2
  have hRunM2 : marshalLayout .metasFirst L2 sysProg ⟨b2 + 112, 36⟩ s2b = .ok () u2 :=
    bind_unit_ok hM2 (bind_unit_ok hI2W hX2)
  have hFlagsM2 := CpiMarshalForward.marshalLayout_metaFlags .metasFirst L2 sysProg
    ⟨b2 + 112, 36⟩ hFit2 (fun a ha => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin) hSc2b
    (fun e he => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hRunM2
  have hMLen2 : (L2.call.inv u2).metasLen.toNat = L2.entries.length := by
    have hL := congrArg List.length wire2.metas
    rw [decodeCpiMetas_length] at hL
    simp only [L2, metasFirstLayout, expectedCpiMetasList, List.length_cons, List.length_nil] at hL ⊢
    exact hL
  have hFlags2 : cpiMetaFlagsValid u2.mem (L2.call.inv u2).metasPtr
      (L2.call.inv u2).metasLen.toNat = true := by
    rw [hMPtr2, hMLen2]
    exact hFlagsM2
  obtain ⟨hPtr152, hCnt160, hOp1Raw⟩ := op5_step2_reads hb2Hi hS2bOut hOut2
  have hRecLo' : ACC_MEM_LO.toNat ≤ record.toNat := hRecLo
  have hRecKeyLo' : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr record).toNat := hRecKeyLo
  have hRecKeyHi : (AccountView.keyPtr record).toNat + 32 ≤ record.toNat + 80 := by
    have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
      keyPtr_toNat_eq pid hS1.bounds (j := 1) (by simp [op5Ms]) (nonDup_of_local hS1 (j := 1) (by simp [op5Ms]))
    omega
  have hR40' : (record + ABI.accOwnerOffset).toNat = record.toNat + 40 := hR40
  have hR80' : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := hR80
  have hRecOwnHi : (record + ABI.accOwnerOffset).toNat + 32 ≤ record.toNat + 80 := by omega
  have hRec80NW : (record + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    have hDP : (AccountView.dataPtr record).toNat = record.toNat + 88 :=
      dataPtr_toNat_eq pid hS1.bounds (j := 1) (by simp [op5Ms]) (nonDup_of_local hS1 (j := 1) (by simp [op5Ms]))
    have hDPNW : (AccountView.dataPtr record).toNat + 80 < 2 ^ 64 := hRecDPNW
    omega
  have hSigU2 : cpiSignedBySeeds u2.mem u2.callerProgramId (AccountView.keyPtr record)
      (b2 + 152) 1 = true := by
    have hGrpNz : b2 + 152 ≠ 0 := fun h => by
      have h0 := congrArg UInt64.toNat h
      rw [hB2_152, hZ0] at h0
      exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
    have hPL : u2.callerProgramId.length = 32 := by
      rw [hScU2.caller, hT1CP]
      change (pubkeyToBytes pid).length = 32
      unfold pubkeyToBytes
      simp only [List.length_append, u64ToLeBytes, List.length_cons, List.length_nil]
    have hDecU : decodeSignerSeedGroup u2.mem (buf + 8) 4 = some seeds :=
      hSeedsDec u2.mem
        (fun x hx => (hScU2.agreeAbove x (Nat.le_trans hSpLeBuf hx.1)).trans (hT1Buf x hx))
        (fun x hx =>
          have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hIxLo hx.1
          (hScU2.agreeAbove x (Nat.le_trans hSpLeStack hxS)).trans (hT1Ix x hx))
    have hKeyU : memReadBytes u2.mem (AccountView.keyPtr record) 32 =
        memReadBytes s0.mem (AccountView.keyPtr record) 32 :=
      memReadBytes_eq_of_span _ 32 hRecKeyNW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hRecKeyLo' hx.1
        have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat :=
          Nat.le_trans hRecLo' (Nat.le_trans (by
            have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
              keyPtr_toNat_eq pid hS1.bounds (j := 1) (by simp [op5Ms])
                (nonDup_of_local hS1 (j := 1) (by simp [op5Ms]))
            exact Nat.le_trans (Nat.le_add_right _ 8) (Nat.le_of_eq hkp1.symm)) hx.1)
        (hScU2.agreeAbove x (Nat.le_trans hSpLeStack hxS)).trans
          (hT1AccHdr x hxAcc (Nat.lt_of_lt_of_le hx.2 hRecKeyHi))
    refine cpiSignedBySeeds_of_decoded hGrpNz (by decide) hBuf8Nz hPL hPtr152 hCnt160 hDecU ?_ ?_
    · rw [hScU2.caller, hT1CP, hKeyU]
      exact hPdaDig
    · rw [hScU2.caller, hT1CP]
      exact hPdaOff
  let info2 := expectedCpiInfo t1 (b2 + 56) record
  have hSysU2 : memReadPubkey u2.mem (L2.call.inv u2).progKeyPtr = systemProgId := by
    rw [wire2.programPtr]
    have hEq : readPubkey u2 (AccountView.keyPtr sysProg) =
        readPubkey s0 (AccountView.keyPtr sysProg) :=
      readPubkey_eq_of_memEqRange hSysKeyNW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hSysKeyLo hx.1
        (wire2.above x (Nat.le_trans hSpLeStack hxS)).trans (hT1SysKey x hx)
    exact hEq.trans hSysKeyS0
  have hOp1 : memReadU32 u2.mem (L2.call.inv u2).dataPtr = 1 := by
    rw [wire2.dataPtr]
    exact hOp1Raw
  have hMNz : (L2.call.inv u2).metasPtr ≠ 0 := by
    rw [hMPtr2]
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b2 + 40).toNat = (0 : UInt64).toNat at h0
    rw [hB2_40, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hINz : L2.infosPtr ≠ 0 := by
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b2 + 56).toNat = (0 : UInt64).toNat at h0
    rw [hB2_56, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hMLenEq2 : (L2.call.inv u2).metasLen = 1 := UInt64.toNat_inj.mp hMLen2
  have hMetas2 : decodeCpiMetas u2.mem (L2.call.inv u2).metasPtr
      (L2.call.inv u2).metasLen.toNat = [expectedCpiMeta record 1 1] := wire2.metas
  have hInfos2 : (L2.call.inv u2).infos = [info2] := wire2.infos
  have hRes2 : resolveDefaultCpiInfos u2.mem (L2.call.inv u2) = some [info2] := by
    unfold resolveDefaultCpiInfos
    rw [hMLenEq2]
    simp only [beq_eq_false_iff_ne.mpr hMNz, show decide ((1 : UInt64) > 255) = false by decide,
      hInfos2]
    have hMet2' : decodeCpiMetas u2.mem (L2.call.inv u2).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq2]
      exact hMetas2
    rw [hMet2']
    simp only [resolveCpiMetaInfos, List.find?, expectedCpiMeta, info2, expectedCpiInfo,
      memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  have hWrt0_2 : cpiCalleeIsWritable u2.mem (L2.call.inv u2) 0 info2 = true := by
    unfold cpiCalleeIsWritable
    have hCP : (cpiCallerPrivileges (L2.call.inv u2).callerSlotPrivileges u2.mem info2).2 = true := by
      have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := t1) (sPrep := u2)
        (acc := record) (info := info2) rfl rfl (Nat.le_trans (Nat.le_of_lt hStackLo) hRecLo') hRec72NW
        (fun x hx => wire2.above x (Nat.le_trans hSpLeStack hx))
      change (cpiCallerPrivileges u2.callerSlotPrivileges u2.mem info2).2 = true
      rw [wire2.privileges, hPin]
      exact hPrivT1
    rw [hMLenEq2, hCP]
    have hMet2' : decodeCpiMetas u2.mem (L2.call.inv u2).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq2]
      exact hMetas2
    rw [hMet2']
    simp only [Bool.not_true, beq_eq_false_iff_ne.mpr hMNz,
      show ((1 : UInt64) == 0) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_zero, List.any_cons, expectedCpiMeta, info2, expectedCpiInfo,
      memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or]
  have hSig0_2 : cpiCalleeIsSigner u2.mem (L2.call.inv u2) 0 info2 = true := by
    unfold cpiCalleeIsSigner
    have h1 := hSigU2
    change cpiSignedBySeeds u2.mem (L2.call.inv u2).callerProgramId (AccountView.keyPtr record)
      (L2.call.inv u2).seedsPtr (L2.call.inv u2).seedsLen = true at h1
    rw [hMLenEq2]
    have hMet2' : decodeCpiMetas u2.mem (L2.call.inv u2).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq2]
      exact hMetas2
    rw [hMet2']
    simp only [beq_eq_false_iff_ne.mpr hMNz, show ((1 : UInt64) == 0) = false by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
      List.any_cons, expectedCpiMeta, info2, expectedCpiInfo, memEq32_self,
      show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or, h1, Bool.or_true]
  have hOwn0_2 : memIsZero32 u2.mem info2.ownerPtr = true := by
    rw [memIsZero32_iff_readPubkey u2]
    have hEq : readPubkey u2 (AccountView.ownerPtr record) =
        readPubkey s0 (AccountView.ownerPtr record) :=
      readPubkey_eq_of_memEqRange (Nat.le_of_lt hRecOwnNW) fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hRecOwnLo hx.1
        have hxAcc : ACC_MEM_LO.toNat ≤ x.toNat :=
          Nat.le_trans hRecLo' (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 40)
            (Nat.le_of_eq hR40.symm)) hx.1)
        (wire2.above x (Nat.le_trans hSpLeStack hxS)).trans
          (hT1AccHdr x hxAcc (Nat.lt_of_lt_of_le hx.2 hRecOwnHi))
    exact hEq.trans hRecOwnS0
  have hZeroU2 : memAllZero u2.mem info2.dataPtr info2.dataLen.toNat = true := by
    refine memAllZero_of_zero u2.mem _ _ fun k hk => ?_
    have hk80 : k < 80 := Nat.lt_of_lt_of_le hk hT1LenLe
    have hKVal : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk80 (by decide))]
    have hDPkNW : (AccountView.dataPtr record).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by
      rw [hKVal]
      exact Nat.lt_trans (Nat.add_lt_add_left hk80 _) hRecDPNW
    have hK : (AccountView.dataPtr record + UInt64.ofNat k).toNat =
        (AccountView.dataPtr record).toNat + k := by
      rw [u64_add_toNat_noWrap hDPkNW, hKVal]
    have hxS : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr record + UInt64.ofNat k).toNat := by
      rw [hK]
      exact Nat.le_trans hRecDPLo (Nat.le_add_right _ k)
    have hEq : u2.mem (info2.dataPtr + UInt64.ofNat k) = t1.mem (info2.dataPtr + UInt64.ofNat k) :=
      wire2.above _ (Nat.le_trans hSpLeStack hxS)
    rw [hEq]
    exact memAllZero_at hT1Zero k hk
  have hDLen36 : (L2.call.inv u2).dataLen ≥ 36 := by
    rw [wire2.dataLen]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  obtain ⟨prop2, hCall2, hP2Stack, hP2Out⟩ := sysAssign_handler_succeeds hSysU2 hDLen36 hOp1 hRes2
    hSig0_2 hWrt0_2 hOwn0_2 hZeroU2 hRecOwnLo hRecOwnNW
  have hDL2 : cpiDataLensValid u2.mem prop2 (L2.call.inv u2)
      (cpiActiveInfos u2.mem (L2.call.inv u2)) = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    have hIn := cpiActiveInfos_mem hMem
    have hIF := decodeCpiInfos_dataLen u2.mem L2.call.infosLen.toNat L2.call.infosPtr info hIn
    rw [hInfos2, List.mem_singleton] at hIn
    subst hIn
    split
    · rfl
    · dsimp only
      have hP2Info : memReadU64 prop2 (info2.infoPtr + 16) = info2.dataLen := by
        have hEq := CpiCommitAuto.memReadU64_eq_of_8bytes (m1 := prop2) (m2 := u2.mem)
          (p := info2.infoPtr + 16) fun k hk => hP2Stack _ (by
            have hKVal : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
            have hI16Eq : info2.infoPtr + 16 = b2 + 72 := by
              change b2 + 56 + 16 = b2 + 72
              rw [u64_add_assoc]
              rfl
            have hI16NW : (b2 + 72).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by
              rw [hKVal]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
                (Nat.le_trans h72Stack (Nat.le_of_lt STACK_MEM_HI.toNat_lt))
            rw [hI16Eq, u64_add_toNat_noWrap hI16NW, hKVal]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) h72Stack)
        exact hEq.trans hIF
      have hP2Slot : memReadU64 prop2 (info2.lamportsPtr + 8) =
          memReadU64 u2.mem (info2.lamportsPtr + 8) := by
        refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hP2Out _ fun hIn => by
          unfold inSpanNat at hIn
          have hKVal : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide))]
          have hL8Eq : info2.lamportsPtr + 8 = record + ABI.accDataLenOffset := hRL8
          have hL8kNW : (record + ABI.accDataLenOffset).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by
            rw [hKVal]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hRec80NW
          rw [hL8Eq, u64_add_toNat_noWrap hL8kNW, hR80', hKVal] at hIn
          have hOwn40 : info2.ownerPtr.toNat = record.toNat + 40 := hR40'
          rw [hOwn40] at hIn
          omega
      have hUOrig : memReadU64 u2.mem (info2.lamportsPtr + 8) = info2.dataLen := by
        change u2.readU64 (record + ABI.accLamportsOffset + 8) =
          t1.readU64 (record + ABI.accDataLenOffset)
        rw [hRL8]
        exact readU64_eq_of_memEqRange hRec80NW fun x hx =>
          wire2.above x (Nat.le_trans hSpLeStack (Nat.le_trans hRec80Lo hx.1))
      rw [hP2Info, hP2Slot, hUOrig]
      have hLe : info2.dataLen ≤ MAX_ACCOUNT_DATA_LEN :=
        UInt64.le_iff_toNat_le.mpr (Nat.le_trans hT1LenLe (by decide))
      have hInc : info2.dataLen.toNat ≤ info2.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
        Nat.le_add_right _ _
      simp [hLe, hInc]
  have hBud := CpiMarshalForward.budget_of_stackPreserved wire2 prop2
    (by
      rw [hT1Cpi]
      exact hCall2) hDL2 hT1TxLe hP2Stack
  obtain ⟨prop', hDL', hCall', hUsed⟩ := hBud
  obtain ⟨t2, hSys2, hSpec2⟩ := CpiMarshalForward.of_wire_forward (reserve := 168) (err := id)
    wire2 hBud2.room.2 hScU2.sp hScU2.slot hScU2.txAlloc hBud2.spBounds hBud2.nz0
    (fun _ hz => hMNz hz)
    (fun _ hz => hINz hz)
    (cpiSignerSeedsValid_of_signedOne u2.mem (L2.call.inv u2) (AccountView.keyPtr record) rfl hSigU2)
    hFlags2 hFit2.metasCount hFit2.viewsCount
    (fun e he => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact hRecWin)
    (fun a ha => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin)
    (by simp [L2, metasFirstLayout])
    (fun e he => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact ⟨record, by simp [L2, metasFirstLayout], rfl, hConsT1, fun _ => hPrivT1,
        fun _ => Or.inr hSigU2⟩)
    (fun hSome => by
      rw [hBase2] at hSome
      cases hSome)
    (fun _ => ⟨prop', hDL', hCall', fun hMode => by
      simp [cpiModeOf, hLink2] at hMode
      exact absurd hMode (by decide), hUsed⟩)
    (fun a ha => by
      simp only [L2, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hCallerT1)
  have hX2' : CPI.writeInstruction b2 (AccountView.keyPtr sysProg) (b2 + 40) 1 (b2 + 112) 36 s2I =
      .ok () u2 := hX2
  have hFull2 : Token2022.systemAssignWithSeeds sysProg record progId (buf + 8) 4 t1 = .ok () t2 :=
    sysAssign_compose (by decide) hSysT1 hAlloc2.1 hPkCopy hM2 hI2W hX2' hSys2
  refine ⟨t2, hFull2, ?_⟩
  rw [hSpec2.ok.trace, List.length_append, List.length_singleton]
  exact Nat.succ_pos _

private theorem op5_nv_of_prefix
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood ixBad : ByteArray}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hS2 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixBad pid)
    (hGSz : ixGood.size = 74) (hGOp : byteArrayRead ixGood 0 = 5)
    (hGKind : byteArrayRead ixGood 1 = 2) (hGLam : byteArrayReadU64 ixGood 2 = 0)
    (hBSz : ixBad.size = 74) (hBOp : byteArrayRead ixBad 0 = 5)
    (hBKind : 3 < (byteArrayRead ixBad 1).toNat)
    (hRecOwn : (c.acctOrEmpty recKey).owner = systemProgId)
    (hRecData : (c.acctOrEmpty recKey).data = ByteArray.empty)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hEval : (match allocRecPrefix ACC_MEM_LO
        (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid) with
      | .ok _ _ => true | .err _ _ => false) = true) :
    Op5AllocRecordNV := by
  let ms := op5Ms payerKey recKey
  let s0 := serializeTx c ms [payerKey] ixGood pid
  have hBad : incRejects c pid ms [payerKey] ixBad := by
    have hN := op5_allocRecord_proved.2 c pid ⟨payerKey, true⟩ ⟨recKey, true⟩
      ⟨systemProgId, false⟩ [] [payerKey] ixBad defaultCpiHandler hS2 (by omega) hBOp
      (Or.inl hBKind)
    exact incRejects_of_not_ok fun post hOk => hN (by
      change Contract.succeeded (Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c ms [payerKey] ixBad pid)) = true
      rw [hOk]
      rfl)
  cases hPre : allocRecPrefix ACC_MEM_LO s0 with
  | err e s' =>
    change (match allocRecPrefix ACC_MEM_LO s0 with | .ok _ _ => true | .err _ _ => false) = true at hEval
    rw [hPre] at hEval
    cases hEval
  | ok args mid =>
    obtain ⟨hArgsEq, hMidSp, hMidCfg, hMidCpi, hMidCP, hMidTx, hMidPriv, hMidOrig,
      _, _, hMidAbove, seeds, hPdaDig, hPdaOff, hSeedsDec⟩ :=
      allocRecPrefix_spec hS1 hGSz hGKind hGLam hPre
    obtain ⟨t1, hAllocRun, hT1Sp, hT1Cpi, hT1CP, hT1Priv, hT1Orig, hT1Base, hT1Link,
      hT1TxLe, hT1Buf, hT1Acc, hT1LenLe, hT1Zero⟩ :=
      op5_step_alloc hS1 hGSz hRecOwn hRecData hRecExec hMidSp hMidCfg hMidCpi hMidCP
        hMidTx hMidPriv hMidOrig hMidAbove hPdaDig hPdaOff hSeedsDec
    obtain ⟨t2, hAssignRun, hTrPos⟩ :=
      op5_step_assign hS1 hGSz hRecOwn hRecExec hT1Sp hT1Cpi hT1CP hT1Priv hT1Orig
        hT1Base hT1Link hT1TxLe hT1Buf hT1Acc hT1LenLe hT1Zero hPdaDig hPdaOff hSeedsDec
    have hDisp : incDispatchWith c pid ms [payerKey] ixGood defaultCpiHandler = .ok () t2 := by
      unfold incDispatchWith
      change Percolator.IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () t2
      have hOp : Percolator.IncentivesModule.dispatch ACC_MEM_LO s0 =
          handleAllocRecord ACC_MEM_LO s0 :=
        dispatch_eq_of_opcode (op := 5)
          (opcodeInput_of_bounds (pid := pid) hS1.bounds 5 (by omega) hGOp)
      rw [hOp]
      have hEq : handleAllocRecord ACC_MEM_LO s0 =
          (allocRecPrefix ACC_MEM_LO >>= fun a =>
            allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) s0 := rfl
      rw [hEq, bind_ok hPre, hArgsEq]
      unfold allocTail
      simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte]
      exact bind_unit_ok hAllocRun hAssignRun
    have hTraceSys := (op5_allocRecord_proved.1 c pid ⟨payerKey, true⟩ ⟨recKey, true⟩
      ⟨systemProgId, false⟩ [] [payerKey] ixGood defaultCpiHandler t2 hS1
      (by omega) hGOp hDisp).2.2
    exact ⟨c, pid, payerKey, recKey, ixGood, ixBad, t2, hS1, hS2, hGSz, hGOp, hBSz, hBOp,
      hBKind, hDisp, hTraceSys, hTrPos, hBad⟩

theorem op5_nv_proved : Op5AllocRecordNV :=
  op5_nv_of_prefix
    (c := cOp5) (pid := incPid) (payerKey := incPayerKey) (recKey := incAppliedKey)
    (ixGood := ixOp5Zero) (ixBad := ixOp5Bad)
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) op5_prefix_eval

end Percolator.Incentives.Proofs
