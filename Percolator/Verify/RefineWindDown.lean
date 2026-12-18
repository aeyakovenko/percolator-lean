import Percolator.Verify.PromiseWindDown
import LeanSVM.Verify.HandlerStore
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.ConstructiveExitAuto
import Percolator.Verify.AbstractSimpleSpecs
namespace Percolator.Verify.PromiseCoreWindDownCranksFwd
open LeanSVM.Verify.ExitViewAuto (Funded)
open LeanSVM.Verify.HandlerContract
open Percolator.Verify.WindDown

open LeanSVM LeanSVM.Verify TxForward ConstructiveChainAuto TxCommitFrame Percolator Percolator.TypedAccounts
open Percolator.Verify.TypedChainComposition

local notation "dp₀" S => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- `Core.dispatch` on a serialized transaction is the route table at the first instruction byte. -/
theorem dispatch_route (S : LocalTxSetup c metas signers ix pid) (len : 0 < ix.size) :
    Core.dispatch ACC_MEM_LO S.slots.sPre = route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre := by
  have byte := S.ixByte 0 len
  rw [u64_add_0] at byte
  rw [dispatch_eq_route (fwd_parseIxOnly S.slots).run (S.ixLen ▸ len), byte]
  rfl

/-- Op 14 accounts: the market, writable. No signer is listed. -/
def windDownMetas (mktKey : Pubkey) : List TxAccMeta := [⟨mktKey, true⟩]

section Op14

variable {mktKey : Pubkey} {a : ChainAcct}

local notation "M₁" => windDownMetas mktKey

private structure WoundDown (s t : SvmState) (p : Ptr) (m : Market) : Prop where
  eq : Market.read t p = { m with status := STATUS_WINDDOWN }
  frame : MemStackOr s t (inSpan (p + Market.statusOff) 1)
  status : t.readU8 (p + Market.statusOff) = STATUS_WINDDOWN

private theorem written {s w : SvmState} {p : Ptr} {m : Market} (span : SpanValid p Market.size)
    (mem : MemStackOr s w (fun _ => False)) (keep : Market.read w p = m) :
    WoundDown s (w.writeU8 (p + Market.statusOff) STATUS_WINDDOWN) p m := by
  have update := Market.read_after_set_status _ STATUS_WINDDOWN w _ span rfl
  refine ⟨update.1.trans (congrArg (fun m => { m with status := STATUS_WINDDOWN }) keep),
    mem.stack_then (MemStackOr.weaken ?_ update.2), readU8_writeU8_same ..⟩
  simp [inFieldSpans, inFieldSpan]

private theorem windDown_forward (S : LocalTxSetup c M₁ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (ok : enabled c pid mktKey) :
    ∃ t, Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t ∧
      MemStackOr S.slots.sPre t (dirtyData S.slots [⟨0, Nat.one_pos⟩]) ∧
      WoundDown S.slots.sPre t (dp₀ S) (Market.readBytes (c.acctOrEmpty mktKey).data) := by
  obtain ⟨ho, flag⟩ := eligible.mp ok
  simp only [ready, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at flag
  obtain ⟨⟨⟨hs, hm⟩, active⟩, stale⟩ := flag
  let a := c.acctOrEmpty mktKey
  change (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
    c.slot.toNat at stale
  have f := S.facts 0 Nat.one_pos
  have acct : S.slots.acct ⟨0, Nat.one_pos⟩ = a := rfl
  have sz : (S.slots.acct ⟨0, Nat.one_pos⟩).data.size = Market.size.toNat := acct ▸ hs
  have wr := f.writable_ne (S.metaWritable ⟨0, Nat.one_pos⟩ rfl)
  have own := f.owned (acct ▸ ho)
  have len := f.dataLen.trans (by rw [sz, UInt64.ofNat_toNat])
  have rd := (f.readStruct (svm_codec Market) (Nat.le_of_eq sz.symm)).trans
    (congrArg Market.readBytes (congrArg ChainAcct.data acct))
  have mg : S.slots.sPre.readU32 (dp₀ S) = MAGIC_MARKET := (congrArg Market.magic rd).trans hm
  have st := beq_iff_eq.mpr ((congrArg Market.status rd).trans active)
  have span := f.spanValid (w := Market.size) (Nat.le_of_eq sz.symm)
  obtain ⟨r, t, lib, hr, -⟩ := TxForward.fwd_getClockSlot S.slots.sPre (S.room (by decide))
    (show STACK_MEM_HI.toNat % 8 = 0 by decide)
  have cert : TxExecState (fun _ => False) Core.Kernels.getClockSlot S.slots.sPre r t :=
    ⟨(AbstractVaultSpecs.kernel_getClock_iff ..).mpr lib.run, lib.mem, lib.spGe, lib.slotEq, lib.clockUnixTs,
      lib.clockEpoch⟩
  have mem := cert.mem
  have clk : TxExecution (fun _ => False) Core.Kernels.getClockSlot S.slots.sPre (fun r t => r = S.slots.sPre.slot ∧
      t.readU64 ((dp₀ S) + Market.lastOracleSlotOff) = (Market.readBytes a.data).lastOracleSlot ∧
      t.readU64 ((dp₀ S) + Market.maxStalenessOff) = (Market.readBytes a.data).maxStaleness ∧
      Market.read t (dp₀ S) = Market.readBytes a.data) :=
    ⟨r, t, cert, hr, (by svm_acc_read : _ = S.slots.sPre.readU64 _).trans (congrArg Market.lastOracleSlot rd),
      (by svm_acc_read : _ = S.slots.sPre.readU64 _).trans (congrArg Market.maxStaleness rd),
      (by svm_acc_read : _ = Market.read S.slots.sPre _).trans rd⟩
  have le : (Market.readBytes a.data).lastOracleSlot ≤ c.slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have age : decide ((if S.slots.sPre.slot ≥ (Market.readBytes a.data).lastOracleSlot
      then S.slots.sPre.slot - (Market.readBytes a.data).lastOracleSlot else 0) >
      (Market.readBytes a.data).maxStaleness) = true := by
    change decide ((if c.slot ≥ _ then c.slot - _ else 0) > _) = true
    rw [ite_eq_left le]
    exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (UInt64.toNat_sub_of_le _ _ le ▸ by omega))
  have hp := TxForward.fwd_unpack1 S.slots PErr.aliasedAccounts (Nat.le_refl 1) (fun _ _ => rfl)
  have exec : TxExecution (dirtyData S.slots [⟨0, Nat.one_pos⟩]) (Core.SimpleOps.handleStartWindDown ACC_MEM_LO)
      S.slots.sPre (fun _ t => WoundDown S.slots.sPre t (dp₀ S) (Market.readBytes a.data)) := by
    svm_chain_fwd S using [hp, clk]
    exact written span ‹MemStackOr _ _ (fun _ => False)› ‹Market.read _ (dp₀ S) = Market.readBytes a.data›
  obtain ⟨⟨⟩, t, cert, post⟩ := exec
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S tag.1).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2)).trans cert.run
  exact ⟨t, run, cert.mem, post⟩

private theorem windDown_enabled (S : LocalTxSetup c M₁ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) {t : SvmState}
    (run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t) : enabled c pid mktKey := by
  rw [dispatch_route S tag.1, tag.2] at run
  obtain ⟨b, active, stale, -⟩ := AbstractSimpleSpecs.startWindDown_checked S.slots.hB run
  have lookup : c.acctOrEmpty mktKey = b.mktAcct := acctOrEmpty_of_lookup b.mkt_some
  rw [eligible, lookup]
  refine ⟨b.mkt_owner, ?_⟩
  simp only [ready, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨b.mkt_size, b.mkt_magic⟩, active⟩, ?_⟩
  change (if c.slot ≥ _ then c.slot - _ else 0) > _ at stale
  split at stale
  · have positive := UInt64.lt_iff_toNat_lt.mp stale
    rw [UInt64.toNat_sub_of_le _ _ ‹_›] at positive
    omega
  · exact False.elim (UInt64.not_lt_zero stale)

/-- Exact validation for the permissionless one-account transaction, including rejected
    inputs. A drained writable account is reaped even if the handler succeeds. -/
theorem validate_windDown (S : LocalTxSetup c M₁ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    (contract c mktKey).Validates (fun _ _ => False) (scope pid mktKey) c
      (Core.dispatch ACC_MEM_LO S.slots.sPre) := by
  by_cases ok : enabled c pid mktKey
  · obtain ⟨t, run, _, post⟩ := windDown_forward S tag ok
    rw [run]
    refine .ok ok ?_
    have flag := (eligible.mp ok).2
    simp only [ready, Bool.and_eq_true, beq_iff_eq] at flag
    have sz : (S.slots.acct ⟨0, Nat.one_pos⟩).data.size = Market.size.toNat := flag.1.1.1
    exact Contract.encode_store (s := scope pid mktKey) (b := S.slots) (i := ⟨0, Nat.one_pos⟩)
      (off := Market.statusOff) (width := 1) (bytes := [STATUS_WINDDOWN]) (fun _ => rfl)
      (Nat.le_trans (by decide : Market.statusOff.toNat + 1 ≤ Market.size.toNat) (Nat.le_of_eq sz.symm))
      post.frame (congrArg (fun x => [x]) post.status)

  cases run : Core.dispatch ACC_MEM_LO S.slots.sPre with
  | ok _ _ => exact False.elim (ok (windDown_enabled S tag run))
  | err _ _ => exact .err ok

theorem windDown_refines (S : LocalTxSetup c M₁ [] ix pid)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    (contract c mktKey).Outcome (fun _ _ => False) (scope pid mktKey) c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch M₁ [] ix).accts :=
  Contract.refines (prog := Core.dispatch) (ix := ix) (validate_windDown S tag)

/-- **Op 14, forward.** On any chain where the market is active and its oracle is stale, compiled
`Core.dispatch` succeeds on a `StartWindDown` transaction with an empty signer list, the transaction is a
`ProgramAgaveStep`, and the committed market record differs only in `status = STATUS_WINDDOWN`. -/
theorem op14_startWindDown_constructive {P : AgavePolicy} (S : LocalTxSetup c M₁ [] ix pid)
    (funded : Funded c M₁)
    (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) (ha : c.accts mktKey = some a)
    (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET)
    (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat + (Market.readBytes a.data).maxStaleness.toNat <
      c.slot.toNat) :
    ∃ t a', Core.dispatch ACC_MEM_LO (serializeTx c M₁ [] ix pid) = .ok () t ∧
      P.Step pid Core.dispatch c (commitTx c M₁ [] t) [] ∧ (commitTx c M₁ [] t).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN } := by
  have wr := S.metaWritable ⟨0, Nat.one_pos⟩ rfl
  have lookup : c.acctOrEmpty mktKey = a := acctOrEmpty_of_lookup ha
  have live : (c.acctOrEmpty mktKey).lamports ≠ 0 := funded ⟨0, Nat.one_pos⟩ wr
  have ok := (permissionless ha ho (lookup ▸ live) hs hm active stale).1
  obtain ⟨t, run, mem, post⟩ := windDown_forward S tag ok
  have p := constructive_local_step (P := P) S (fun _ h => nomatch h) run mem (by svm_slots_writable) funded
  obtain ⟨a', found, read⟩ := p.readStruct wr mktKey (svm_codec Market) (Nat.le_of_eq (hs.symm.trans
    (congrArg (fun x => x.data.size) lookup.symm)))
  exact ⟨t, a', run, p.step, found, read.trans (lookup ▸ post.eq)⟩

end Op14
end Percolator.Verify.PromiseCoreWindDownCranksFwd
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWindDownCranksFwd."
