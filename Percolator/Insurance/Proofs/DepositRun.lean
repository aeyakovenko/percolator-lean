import LeanSVM.Verify.DslBoundCpiExt
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.TransactionHandler
import Percolator.Insurance.Audit.InsuranceCpi

/-!
# Percolator.Insurance.Proofs.DepositRun

Op 1 `Deposit`: from a successful run of the deployed dispatcher to the handler's own specification. It passed exactly
ten accounts, and they are pairwise distinct.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositRun

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open scoped LeanSVM.Verify.Query
open Percolator Percolator.InsuranceModule

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {cpi : VerifyCpiHandler} {post : SvmState}

theorem depositEntry_eq : depositEntry = CheckedDispatch.exactly 10
    (Handler.entry deposit LeanSVM.getClockSlot PErr.aliasedAccounts) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 10 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

/-- The state in which a transaction starts, for any called program and any list of linked ones. -/
abbrev start (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : SvmState :=
  { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked }

/-- The accounts of the transaction, with the duplicate markers the runtime writes. -/
abbrev slots (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) : TxSlotBundle c ms sg ix pid ms.length :=
  CommitCoverage.fullBundle (progId := pid) hB

/-- The state in which the checks run: the stack below the clock, everything else as the transaction starts. -/
structure Clocked (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) (w : SvmState) : Prop where
  run : LeanSVM.getClockSlot (start c ms sg ix pid cpi linked) = .ok c.slot w
  shape : ∃ m, w = { start c ms sg ix pid cpi linked with mem := m, stackSp := STACK_MEM_HI - 40 }
  sp : w.stackSp = STACK_MEM_HI - 40
  mem : MemStackOr (slots hB pid).sPre w (fun _ => False)
  linked : w.linkedCalleeProgs = linked
  handler : w.cpiHandler = cpi
  privileges : w.callerSlotPrivileges = (serializeTxWithCpi c ms sg ix pid cpi).callerSlotPrivileges

theorem clocked (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) (cpi : VerifyCpiHandler)
    (linked : List (List UInt8)) : ∃ w,
    LeanSVM.getClockSlot (start c ms sg ix pid cpi linked) = .ok c.slot w ∧ Clocked hB pid cpi linked w := by
  obtain ⟨_, w, run, rfl, _, m, rfl⟩ := SplExitAuto.clock_plain (start c ms sg ix pid cpi linked)
    ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ (by decide : STACK_MEM_HI.toNat % 8 = 0)
  exact ⟨_, run.run, run.run, ⟨m, rfl⟩, rfl, run.mem, rfl, rfl, rfl⟩

/-- Any state holding the transaction's input is parsed the same way, whatever answers a call. -/
theorem valid_at (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem) :
    ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
  LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)

theorem dispatch_eq_at (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    dispatch ACC_MEM_LO st = depositEntry ACC_MEM_LO st := by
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
  rw [InsuranceModule.dispatch_rows]
  unfold CheckedDispatch.dispatchRows
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [hTag]
  rfl

/-- The ten named accounts are pairwise distinct, whatever would follow them. -/
structure Named (hB : AgaveTxBounds c ms sg ix) (pid : Pubkey) : Prop where
  len : 10 ≤ ms.length
  full : ∀ j : Fin 10, (slots hB pid).nonDup (prefixIndex 10 len j) = true
  distinct : ((ms.take 10).map TxAccMeta.key).Nodup

/-- The handler, once the accounts are parsed and the clock is read into `w`. -/
theorem entry_run (hB : AgaveTxBounds c ms sg ix) {st w : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (N : Named hB pid) (hClock : LeanSVM.getClockSlot st = .ok c.slot w) :
    Handler.entry deposit LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st =
      (deposit c.slot).run (pure c.slot) (trailingCursor (slots hB pid) (prefixIndex 10 N.len) 10) w := by
  unfold Handler.entry
  rw [withPrefixTrailing_run 10 PErr.aliasedAccounts _ (slots hB pid) (valid_at hB hSt) N.len N.full]
  exact CheckedDispatch.bind_ok hClock

theorem named_of_ok (hB : AgaveTxBounds c ms sg ix) {st t : SvmState} (hSt : st.mem = (slots hB pid).sPre.mem)
    (hOk : Handler.entry deposit LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st = .ok () t) :
    Named hB pid := by
  obtain ⟨len, P⟩ := VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts hB hSt (by decide) hOk
  exact ⟨len, fun j => P.full _ j.isLt, P.unique⟩

theorem poolCashOff_le (kind : UInt8) : (poolCashOff kind).toNat + 8 ≤ Percolator.Rec.Market.size.toNat := by
  unfold poolCashOff
  split
  all_goals decide

theorem deposit_bounded : (deposit 0).toUpdateN.Bounded := by
  refine (deposit 0).toVerifiedHandlerN.bounded
    (show ∀ p ∈ (deposit 0).specs, p.2.WellFormed by decide) fun x hIx sat _ => ?_
  simp only [deposit, List.forall_mem_cons] at sat
  have hP := UInt64.le_iff_toNat_le.mp (sat.1.minSize (by decide))
  have hR := UInt64.le_iff_toNat_le.mp (sat.2.1.minSize (by decide))
  have hM := UInt64.le_iff_toNat_le.mp (sat.2.2.2.2.1.minSize (by decide))
  have hC (k : UInt8) := Nat.le_trans (poolCashOff_le k) hM
  change depositRead.bounded x
  svm_query_bounds [depositRead, DslPubkeyQuery.keyEqConst, DslPubkeyQuery.readKey]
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

end Percolator.Insurance.Proofs.DepositRun
