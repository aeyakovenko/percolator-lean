import Percolator.Insurance.Audit.InsuranceDeposit
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceDispatch

Facts shared by several opcodes: unknown opcodes are refused, and reading the clock changes only the stack.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem getClockSlot_frame {s s' : SvmState} {slot : UInt64}
    (hSp : s.stackSp = STACK_MEM_HI)
    (h : InsuranceModule.getClockSlot s = .ok slot s') :
    s'.stackSp = STACK_MEM_HI - 40 ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨buf, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp h
  unfold stackAlloc rawStackAlloc at hAlloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAlloc
  obtain ⟨rc, s2, hClk, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, hLoad⟩ := SvmPeel.bind_require_ok hRest
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp hLoad
  have h40 : (((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  rw [h40, hSp] at hClk
  unfold sysGetClock at hClk
  split at hClk
  · obtain ⟨rfl, _⟩ := SvmStep.ok.inj hClk
    exact absurd hRc0 (by decide)
  · split at hClk
    · cases hClk
    · obtain ⟨_, hs2⟩ := SvmStep.ok.inj hClk
      rw [← hs2]
      refine ⟨rfl, fun x hx => ?_⟩
      have hBuf : (STACK_MEM_HI - 40).toNat = STACK_MEM_HI.toNat - 40 := by decide
      have hHiGe : 40 ≤ STACK_MEM_HI.toNat := by decide
      have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOut (off : UInt64) (hLe : off.toNat + 8 ≤ 40) :
          ¬ inSpan (STACK_MEM_HI - 40 + off) 8 x := by
        intro hIn
        unfold inSpan at hIn
        have hW : (STACK_MEM_HI - 40 + off).toNat = (STACK_MEM_HI - 40).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        omega
      have hNo (off : UInt64) (hLe : off.toNat + 8 ≤ 40) :
          (STACK_MEM_HI - 40 + off).toNat + 8 ≤ 2 ^ 64 := by
        have hW : (STACK_MEM_HI - 40 + off).toNat = (STACK_MEM_HI - 40).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        omega
      have hBuf0 : (STACK_MEM_HI - 40 + 0) = STACK_MEM_HI - 40 := u64_add_0 _
      rw [mem_writeU64_outside_span _ _ x _ (hNo 32 (by decide)) (hOut 32 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 24 (by decide)) (hOut 24 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 16 (by decide)) (hOut 16 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 8 (by decide)) (hOut 8 (by decide)),
        ← hBuf0, mem_writeU64_outside_span _ _ x _ (hNo 0 (by decide)) (hOut 0 (by decide))]

private theorem insCpiOk_false_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (hNo : ∀ s', InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) ≠ .ok () s') :
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts := by
  unfold insCpiOk runInsCpi executeChainTxnWithCpi Contract.succeeded
  cases h : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | ok u s' =>
    cases u
    exact absurd h (hNo s')
  | err e s' => simp [h]

private theorem sWithCpi_ixLt64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) : ix.size < 2 ^ 64 := by
  have := S.bounds.2.2
  omega

private theorem ix_readU8_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) {off : UInt64} (hFit : off.toNat < ix.size) :
    (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayRead ix off.toNat :=
  S.ixByte off hFit

theorem dispatch_rejects_unknown_opcode : DispatchRejectsUnknownOpcode := by
  intro c pid ms sg ix cpi S hBad
  refine insCpiOk_false_of_not_ok fun s' hRun => ?_
  have hv := S.bounds.valid_input_withCpi pid cpi
  unfold InsuranceModule.dispatch at hRun
  rw [bind_ok hv.parseIxOnly_valid] at hRun
  dsimp only at hRun
  obtain ⟨hGe1, hRest⟩ := SvmPeel.bind_require_ok hRun
  have hIxPos : 0 < ix.size := by
    have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe1)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (sWithCpi_ixLt64 S)] at h1
  rcases hBad with h0 | h6
  · omega
  · have hB0 := ix_readU8_eq (cpi := cpi) S (off := 0) hIxPos
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8] at hRest
    rw [hB0] at hRest
    have hNe (v : UInt8) (hv : v < 6) : (byteArrayRead ix 0 == v) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      rw [h] at h6
      have h1 := UInt8.le_iff_toNat_le.mp h6
      have h2 := UInt8.lt_iff_toNat_lt.mp hv
      omega
    simp [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide),
      hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), SolanaM.fail] at hRest

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
