import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.MathSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit
import Percolator.InsuranceModule

/-! Insurance and buffer receipt contracts over the account database. -/
namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM LeanSVM.Verify HandlerContract Percolator.InsuranceModule

/-- Typed view of the `InsReceipt` account (`InsRecOff`). -/
svm_struct InsReceipt where
  | magic : u32 @ 0
  | bucket : u32 @ 4
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

abbrev recOf (c : Chain) (k : Pubkey) : InsReceipt := InsReceipt.readBytes (c.acctOrEmpty k).data

def cancelMetas (receipt owner : Pubkey) : List TxAccMeta := [⟨receipt, true⟩, ⟨owner, false⟩]

def queueFields (pending slot unlock cap : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, pending), (InsRecOff.withdrawRequestSlot, slot),
   (InsRecOff.withdrawUnlockSlot, unlock), (InsRecOff.exitCapPayout, cap)]

def cancelFields (slot : UInt64) : Contract.Words :=
  queueFields 0 0 0 0 ++ [(InsRecOff.startSlot, slot)]

/-- Cancellation clears a queued withdrawal and restarts the risk clock.
    The stored owner must sign even when no withdrawal is pending. -/
def cancelContract (c : Chain) (receipt owner : Pubkey) : Contract :=
  .seq (.signed owner) (.seq (.require ((c.acctOrEmpty receipt).data.size == InsReceipt.size.toNat &&
    (recOf c receipt).magic == MAGIC_INS_RECPT && (recOf c receipt).owner == owner))
    (.words receipt (cancelFields c.slot)))

variable {pid receipt owner : Pubkey} {c : Chain} {sg : List Pubkey}

theorem cancel_enabled :
    (cancelContract c receipt owner).Enabled (fun _ _ => False) ⟨pid, cancelMetas receipt owner, sg⟩
      c.acctOrEmpty ↔ owner ∈ sg ∧ (c.acctOrEmpty receipt).owner = pid ∧
    (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
    (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner := by
  simp only [cancelContract, Contract.Enabled, Contract.apply, Bool.and_eq_true, beq_iff_eq]
  constructor
  · exact fun ⟨auth, ⟨⟨size, magic⟩, mine⟩, effects⟩ => ⟨auth, effects.1.2.1, size, magic, mine⟩
  rintro ⟨auth, own, size, magic, mine⟩
  refine ⟨auth, ⟨⟨size, magic⟩, mine⟩, Contract.words_enabled ?_ own ?_⟩
  · simp [metaIsWritable, cancelMetas]
  · rw [size]
    simp [Contract.Fits, cancelFields, queueFields]
    decide

open MathSpecs Percolator.Verify.PromiseDelayedExitFwdKit

/-- Typed view of the `InsPool` fields the exit handlers read (`InsPoolOff`). -/
svm_struct InsPool where
  | magic : u32 @ 0
  | kind : u8 @ 5
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | market : pubkey @ 88
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- Cash NAV a queued exit is priced at, by pool kind: `I + F` for insurance (`0`), `B` for a buffer pool. -/
def navRec (k : UInt8) (m : Market) : UInt64 := if k == 0 then m.insurance + m.insFronted else m.buffer

/-- The pool and market of an account. -/
abbrev poolOf (c : Chain) (k : Pubkey) : InsPool := InsPool.readBytes (c.acctOrEmpty k).data
abbrev mktOf (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data

/-- `RequestWithdraw` accounts: the pool, the writable receipt, its owner and the pool's market. -/
def requestMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

/-- Chain preconditions of a `RequestWithdraw` of `ixReq ix` shares against a delayed pool of either
    kind bound to the live Core market `mkt` (no pending-request condition). -/
structure RequestReady (c : Chain) (pid pool receipt owner mkt : Pubkey) (ix : ByteArray) : Prop where
  tag : byteArrayRead ix 0 = 4
  len : 9 ≤ ix.size
  poolOwn : (c.acctOrEmpty pool).owner = pid
  poolSize : InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size
  poolMagic : (poolOf c pool).magic = MAGIC_INS_POOL
  market : (poolOf c pool).market = mkt
  delay : 0 < (poolOf c pool).delay
  total : 0 < (poolOf c pool).totalShares
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  bound : (recOf c receipt).pool = pool
  mine : (recOf c receipt).owner = owner
  pos : 0 < ixReq ix
  le : ixReq ix ≤ (recOf c receipt).shares
  mktOwn : (c.acctOrEmpty mkt).owner = (poolOf c pool).core
  mktSize : Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size
  mktMagic : (mktOf c mkt).magic = MAGIC_MARKET
  mktId : (mktOf c mkt).marketId = (poolOf c pool).marketId
  navFit : (poolOf c pool).kind = 0 → (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64
  capFit : floorMulDiv (ixReq ix).toNat (navRec (poolOf c pool).kind (mktOf c mkt)).toNat
    (poolOf c pool).totalShares.toNat < 2 ^ 64
  slotFit : c.slot.toNat + (poolOf c pool).delay.toNat < 2 ^ 64

/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, pool and market. -/
def requested (c : Chain) (pool mkt : Pubkey) (ix : ByteArray) (r : InsReceipt) : InsReceipt :=
  { r with pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (poolOf c pool).delay,
           exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat
             (navRec (poolOf c pool).kind (mktOf c mkt)).toNat (poolOf c pool).totalShares.toNat) }

def requestFields (r : InsReceipt) := queueFields r.pending r.requestSlot r.unlock r.exitCap

/-- On a ready live pool, only authorization and the single-pending-request rule remain. -/
def requestContract (c : Chain) (pool receipt owner mkt : Pubkey) (ix : ByteArray) : Contract :=
  .seq (.signed owner) (.seq (.require ((recOf c receipt).pending == 0))
    (.words receipt (requestFields (requested c pool mkt ix (recOf c receipt)))))

variable {pool mkt : Pubkey} {ix : ByteArray}

theorem request_enabled (R : RequestReady c pid pool receipt owner mkt ix) :
    (requestContract c pool receipt owner mkt ix).Enabled (fun _ _ => False)
      ⟨pid, requestMetas pool receipt owner mkt, sg⟩ c.acctOrEmpty ↔ owner ∈ sg ∧ (recOf c receipt).pending = 0 := by
  simp only [requestContract, Contract.Enabled, Contract.apply, beq_iff_eq]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Contract.words_enabled ?_ R.recOwn ?_⟩⟩
  · simp [metaIsWritable, requestMetas]
  · rw [R.recSize]
    simp [Contract.Fits, requestFields, queueFields]
    decide

end Percolator.Verify.PromiseInsBufDelayedExitFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsBufDelayedExitFwd."
