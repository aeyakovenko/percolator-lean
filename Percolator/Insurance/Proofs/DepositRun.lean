import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.SplExitAuto
import Percolator.Insurance.Audit.InsuranceDeposit

/-!
# Percolator.Insurance.Proofs.DepositRun

Op 1 `Deposit`: from a successful run of the deployed dispatcher to the handler's own specification. The ten named
accounts are pairwise distinct, any further accounts are arbitrary.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState}

theorem handleDeposit_eq (input : Ptr) :
    handleDeposit input = deposit.entry InsuranceModule.getClockSlot PErr.aliasedAccounts input :=
  DslEvent.verifiedBody_eq _ _

/-- The accounts of the transaction, with the duplicate markers the runtime writes. -/
abbrev slots (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) : TxSlotBundle c ms sg ix pid ms.length :=
  CommitCoverage.fullBundle (progId := pid) hB

/-- The clock read changes nothing but its own 40 stack bytes. -/
theorem clock_run (hB : AgaveTxBounds c ms sg ix) :
    ∃ m, TxExecState (fun _ => False) InsuranceModule.getClockSlot (serializeTxWithCpi c ms sg ix pid cpi) c.slot
      { serializeTxWithCpi c ms sg ix pid cpi with mem := m, stackSp := STACK_MEM_HI - 40 } := by
  obtain ⟨r, w, hExec, rfl, _, m, hw⟩ := SplExitAuto.clock_plain ((slots hB pid).sPreCpi cpi)
    ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ (by decide : STACK_MEM_HI.toNat % 8 = 0)
  refine ⟨m, ?_⟩
  have hRun := hExec.run
  rw [hw] at hExec
  refine { hExec with run := ?_ }
  rw [hw] at hRun
  unfold LeanSVM.getClockSlot LeanSVM.getClock at hRun
  unfold InsuranceModule.getClockSlot
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at hRun ⊢
  exact hRun

/-- The state in which the checks run: the stack below the clock, everything else as the transaction starts. -/
structure Clocked (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (cpi : VerifyCpiHandler) (w : SvmState) : Prop where
  sp : w.stackSp = STACK_MEM_HI - 40
  trace : w.cpiTrace = []
  mem : MemStackOr (slots hB pid).sPre w (fun _ => False)
  linked : w.linkedCalleeProgs = []
  handler : w.cpiHandler = cpi
  privileges : w.callerSlotPrivileges = (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges

theorem clocked (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (cpi : VerifyCpiHandler) : ∃ w,
    InsuranceModule.getClockSlot (serializeTxWithCpi c ms sg ix pid cpi) = .ok c.slot w ∧ Clocked hB pid cpi w := by
  obtain ⟨m, hw⟩ := clock_run (pid := pid) (cpi := cpi) hB
  exact ⟨_, hw.run, rfl, rfl, hw.mem, rfl, rfl, rfl⟩

/-- Any state holding the transaction's input is parsed the same way, whatever answers a call. -/
theorem valid_at (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem) :
    ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
  LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)

theorem dispatch_eq_at (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    dispatch ACC_MEM_LO st = deposit.entry InsuranceModule.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st := by
  let b := slots hB pid
  have hv := valid_at hB hSt
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
    have h : (slots hB pid).sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 hPos
    rw [hOp] at h
    exact (congrFun hSt _).trans h
  unfold InsuranceModule.dispatch
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [hTag, ← handleDeposit_eq]
  rfl

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
      deposit.entry InsuranceModule.getClockSlot PErr.aliasedAccounts ACC_MEM_LO
        (serializeTxWithCpi c ms sg ix pid cpi) :=
  dispatch_eq_at (pid := pid) hB rfl hPos hOp

/-- The ten named accounts are pairwise distinct, whatever follows them. -/
structure Named (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) : Prop where
  len : 10 ≤ ms.length
  full : ∀ j : Fin 10, (slots hB pid).nonDup (prefixIndex 10 len j) = true
  distinct : ((ms.take 10).map TxAccMeta.key).Nodup

theorem named_of_ok (hB : AgaveTxBounds c ms sg ix) {st t : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hOk : deposit.entry InsuranceModule.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st = .ok () t) :
    Named hB pid := by
  have hv := valid_at hB hSt
  unfold VerifiedCpiHandler2.entry at hOk
  have hLen : 10 ≤ ms.length := by
    obtain ⟨_, _, hParse, _⟩ := (bind_ok_iff ..).mp hOk
    unfold parsePrefixStrict at hParse
    obtain ⟨num, _, hNum, hRest⟩ := (bind_ok_iff ..).mp hParse
    change SvmStep.ok (SvmState.readU64 _ ACC_MEM_LO) _ = .ok num _ at hNum
    cases hNum
    have hGe := (SvmPeel.bind_require_ok hRest).1
    rw [hv.numAccsEq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat', txAccSpecs_length,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hB.1 (by decide) : ms.length < 2 ^ 64)] at hGe
    exact hGe
  by_cases hA : HandlerContract.StrictInput.Aliased 10 ms
  · rw [HandlerContract.StrictInput.bind_error (parsePrefixStrict_reject_alias 10 _ hv hA hLen)] at hOk
    cases hOk
  · have hDistinct := Classical.not_not.mp hA
    exact ⟨hLen, fun j => (⟨hB, hDistinct⟩ : HandlerContract.StrictInput.Prefix 10 c ms sg ix pid).full _ j.isLt,
      hDistinct⟩

theorem named_of_tx (hB : AgaveTxBounds c ms sg ix) {t : SvmState}
    (hOk : deposit.entry InsuranceModule.getClockSlot PErr.aliasedAccounts ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid cpi) = .ok () t) : Named hB pid :=
  named_of_ok (st := serializeTxWithCpi c ms sg ix pid cpi) hB rfl hOk

theorem poolCashOff_le (kind : UInt8) : (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat := by
  unfold poolCashOff
  split
  all_goals decide

theorem deposit_bounded : deposit.toCpiUpdate2.Bounded := by
  refine deposit.bounded (by decide) ?_
  intro x hIx sat _
  simp only [deposit, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hM := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  have hC (k : UInt8) := Nat.le_trans (poolCashOff_le k) hM
  change depositRead.bounded x
  svm_query_bounds [depositRead, DslPubkeyQuery.keyEqConst, readKey]
  all_goals first
    | exact hC _
    | refine Nat.le_trans ?_ hP
      decide
    | refine Nat.le_trans ?_ hM
      decide
    | refine Nat.le_trans ?_ hR
      decide
    | refine Nat.le_trans ?_ hIx
      decide

/-- What a successful dispatch of opcode 1 establishes, before the call to Core is decoded. -/
theorem post_spec (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) (hClock : InsuranceModule.getClockSlot st = .ok c.slot w)
    (hOk : dispatch ACC_MEM_LO st = .ok () post) :
    ∃ N : Named hB pid, deposit.PostSpec (Query.inputs c ms sg ix pid (prefixIndex 10 N.len)) c.slot
        (Query.slotCursor (slots hB pid) (prefixIndex 10 N.len)) w post := by
  rw [dispatch_eq_at hB hSt hPos hOp] at hOk
  have N : Named hB pid := named_of_ok hB hSt hOk
  exact ⟨N, deposit.backward_ok_prefix deposit_bounded (slots hB pid) hSt _ N.len N.full hClock hOk⟩

end Percolator.Insurance.Proofs.DepositRun
