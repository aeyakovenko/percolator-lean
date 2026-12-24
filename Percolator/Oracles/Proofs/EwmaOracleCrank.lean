import Percolator.Oracles.Audit.EwmaOracle
import LeanSVM.Verify.CheckedDispatch

/-!
# Percolator.Oracles.Proofs.EwmaOracleCrank

The opcode dispatch of `Percolator.EwmaOracle.dispatch`: which handler an opcode byte reaches, and
that an empty instruction or an opcode of 3 or more is refused before any call.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch LeanSVM.Input
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

theorem ix_readU8 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off < ix.size) :
    (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off :=
  serializeTx_ix_byte c ms sg ix pid hB.2.2 hFit

theorem ewo_exec_err_accts {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    ewmaOk c pid ms sg ix = false ∧ (runEwma c pid ms sg ix).accts = c.accts := by
  simp [ewmaOk, runEwma, Contract.succeeded, executeChainTxn, hErr]

theorem ewo_dispatch_with_eq_op {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler}
    (bounds : AgaveTxBounds c ms sg ix) (positive : 0 < ix.size) :
    let s0 := { serializeTx c ms sg ix pid with cpiHandler := cpiH }
    Percolator.EwmaOracle.dispatch ACC_MEM_LO s0 =
      if byteArrayRead ix 0 == 0 then Percolator.EwmaOracle.init ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 1 then Percolator.EwmaOracle.handleCrank ACC_MEM_LO s0
      else if byteArrayRead ix 0 == 2 then Percolator.EwmaOracle.handleTriggerSettle ACC_MEM_LO s0
      else SolanaM.fail PErr.invalidInstruction s0 := by
  intro s0
  have valid := bounds.valid_input_withCpi pid cpiH
  have short := bounds.2.2
  have long : (1 : UInt64) ≤ UInt64.ofNat ix.size := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact positive
  have input : OpcodeInput (byteArrayRead ix 0) ACC_MEM_LO s0 := by
    refine ⟨_, _, _, _, valid.parseIxOnly_valid, UInt64.le_iff_toNat_le.mp long, ?_⟩
    have h := ix_readU8 (pid := pid) bounds (off := 0) positive
    simpa [s0, SvmState.readU8] using h
  rw [show Percolator.EwmaOracle.dispatch ACC_MEM_LO s0 = dispatchRows
      [(0, Percolator.EwmaOracle.init), (1, Percolator.EwmaOracle.handleCrank), (2, Percolator.EwmaOracle.handleTriggerSettle)]
      PErr.invalidInstruction ACC_MEM_LO s0 from
    congrFun (DslEvent.verifiedBody_eq _ _ : Percolator.EwmaOracle.dispatch ACC_MEM_LO = _) s0,
    dispatchRows_eq _ _ input]
  simp only [selectOp, beq_iff_eq]
  repeat' split
  all_goals rfl

/-- **Promise 7 (`EwmaUnknownOpRejects`).** -/
theorem ewmaUnknownOpRejects_proved : EwmaUnknownOpRejects := by
  intro c pid ms sg ix cpiH bounds bad
  have refused : ∀ h : VerifyCpiHandler,
      ∃ e t, ewmaDispatchWith c pid ms sg ix h = .err e t ∧ t.cpiTrace = [] := by
    intro h
    rcases bad with empty | high
    · have valid := bounds.valid_input_withCpi pid h
      refine ⟨Err.invalidInstructionData,
        { serializeTx c ms sg ix pid with cpiHandler := h }, ?_, rfl⟩
      have parse : Input.parseIxOnly ACC_MEM_LO
          { serializeTx c ms sg ix pid with cpiHandler := h } =
          SvmStep.ok (UInt64.ofNat (txAccSpecs c ms sg).length, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0,
            ({ ptr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8,
               len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice),
            afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
            { serializeTx c ms sg ix pid with cpiHandler := h } := valid.parseIxOnly_valid
      have short : (decide ((1 : UInt64) ≤ UInt64.ofNat ix.size)) = false := by
        rw [empty]
        decide
      rw [ewmaDispatchWith, show Percolator.EwmaOracle.dispatch ACC_MEM_LO = dispatchRows
          [(0, Percolator.EwmaOracle.init), (1, Percolator.EwmaOracle.handleCrank), (2, Percolator.EwmaOracle.handleTriggerSettle)]
          PErr.invalidInstruction ACC_MEM_LO from DslEvent.verifiedBody_eq _ _]
      simp only [dispatchRows, Bind.bind, SolanaM.bind, parse, SolanaM.require,
        ge_iff_le, short, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    · have positive : 0 < ix.size := by
        cases size : ix.size with
        | zero =>
          have zero : byteArrayRead ix 0 = 0 := by
            unfold byteArrayRead
            simp [size]
          rw [zero] at high
          exact absurd high (by decide)
        | succ _ => exact Nat.succ_pos _
      have other : ∀ k : UInt8, k.toNat < 3 → (byteArrayRead ix 0 == k) = false := by
        intro k small
        rw [beq_eq_false_iff_ne]
        intro same
        rw [same, UInt8.le_iff_toNat_le] at high
        exact absurd (Nat.le_trans high (Nat.le_of_lt_succ small)) (by decide)
      refine ⟨PErr.invalidInstruction,
        { serializeTx c ms sg ix pid with cpiHandler := h }, ?_, rfl⟩
      rw [ewmaDispatchWith, ewo_dispatch_with_eq_op bounds positive]
      simp only [other 0 (by decide), other 1 (by decide), other 2 (by decide), Bool.false_eq_true,
        ↓reduceIte, SolanaM.fail]
  refine ⟨refused cpiH, ?_⟩
  obtain ⟨e, t, err, _⟩ := refused (serializeTx c ms sg ix pid).cpiHandler
  exact ewo_exec_err_accts err

end Percolator.Oracles.Proofs
