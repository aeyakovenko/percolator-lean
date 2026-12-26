import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.BurnAccepted
import LeanSVM.Verify.PromiseHandler
import LeanSVM.Verify.ExactAccounts
import Percolator.Reward.Proofs.SettleEpochChecks

/-!
# Percolator.Reward.Proofs.SettleEpochRun

Op 3 `SettleEpoch`: what a successful run of the dispatcher checked, called and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.SettleEpoch

/-- What `settleEpoch` checks, reads and writes. It is the same for every signer, so this one stands for all. -/
noncomputable abbrev settleChecks (now : UInt64) : DslMultiWrite.VerifiedHandlerN 2 (Fin 6) 1 SettleRead SettlePlan :=
  (settleEpoch ((settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff).signer
    ⟨fun _ => systemProgId, fun _ => ⟨systemProgId, systemProgId, 0, .empty, false⟩,
      fun _ => false, fun _ => false, .empty, systemProgId, []⟩)
    now).toVerifiedHandlerN

theorem settle_safe (now : UInt64) : (settleChecks now).toUpdateN.Safe := by
  refine (settleChecks now).safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
        tag := some (0, Rec.Reward.marker), errTag := PErr.invalidMagic }
    else
      { writable := true, owner := .program, minSize := Rec.Epoch.size, exactSize := some Rec.Epoch.size,
        tag := some (0, Rec.Epoch.marker), errTag := PErr.invalidMagic })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.head _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 =>
      simp only [settleChecks, settleEpoch, settleConfigWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits,
        Fin.isValue,
        ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [settleChecks, settleEpoch, settleEpochWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem settle_bounded (now : UInt64) : (settleChecks now).toUpdateN.Bounded := by
  refine (settleChecks now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settleChecks, settleEpoch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change settleRead.bounded x
  svm_query_bounds [settleRead]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

theorem sized : Handler.WellSized burnCall := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [burnCall, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The instruction as `signedEntry` runs it. -/
noncomputable abbrev settleSigned : Ptr → SolanaM Unit :=
  Handler.signedEntry (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff) settleChecks burnCall
    (fun a _ _ => a.total != 0) PErr.aliasedAccounts

theorem handle_eq (input : Ptr) : handleSettleEpoch input = settleSigned input :=
  DslEvent.verifiedBody_eq _ _

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3) :
    dispatch ACC_MEM_LO st = settleEpochEntry ACC_MEM_LO st := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 3 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 hPos
    rw [hOp] at h
    exact (congrFun hSt _).trans h
  unfold Handlers.dispatch
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [hTag]
  rfl

/-- A successful call ran the handler of Op 3, on exactly its six accounts. -/
theorem handled (d : Call) (ok : d.ok) :
    d.metas.length = Settle.count ∧
    RanLinked d.linked d.cpi settleSigned d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  change CheckedDispatch.exactly Settle.count handleSettleEpoch Err.invalidArgument ACC_MEM_LO d.start = _ at run
  rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same (by decide)] at run
  by_cases few : d.metas.length < Settle.count
  · rw [ite_eq_left few] at run
    cases run
  rw [ite_eq_right few] at run
  by_cases many : Settle.count < d.metas.length
  · rw [ite_eq_left many] at run
    cases run
  rw [ite_eq_right many, handle_eq] at run
  exact ⟨Nat.le_antisymm (Nat.le_of_not_lt many) (Nat.le_of_not_lt few), d.start, post, rfl, rfl, same, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, committed, calls.symm⟩

/-- The model states what the token program does with the call: it is a `Burn` or an `UnwrapLamports`. -/
private theorem modelled {program : Pubkey} {a : SettleRead} {slot : UInt64} {b : SettlePlan}
    (token : program = splTokenProgId) (priced : Priced a slot b) :
    ModelledInstruction program (burnCall.data a slot b).toBytes := by
  have sent : (burnCall.data a slot b).toBytes = b.first :: u64ToLeBytes b.word ++ [b.last] := rfl
  refine .inr ⟨token, b.first, ?_, by rw [sent]; rfl⟩
  have bytes := priced.bytes
  cases sol : a.sol <;> simp [sol, SplUnwrap.data] at bytes <;> rw [bytes.1] <;> decide

/-- The accounts the handler names are those of the call. -/
structure Keys (d : Call) (x : Query.Inputs (Fin 6)) : Prop where
  config : x.key Settle.config = d.config.key
  epoch : x.key Settle.epoch = d.epoch.key
  authority : x.key Settle.authority = d.authority.key
  escrow : x.key Settle.escrow = d.escrow.key
  burnTo : x.key Settle.burnTo = d.burnTo.key
  token : x.key Settle.token = d.token.key

/-- What a successful `SettleEpoch` saw, checked, called and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 6)) (a : SettleRead) (b : SettlePlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  six : d.metas.length = Settle.count
  named : Keys d x
  distinct : (List.ofFn x.key).Nodup
  address : (settleAuthority.storedBump Settle.config Rec.Reward.pdaBumpOff).matchesPda x = true
  sat : ∀ q ∈ (settleChecks d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  priced : Priced a d.c.slot b
  called : Handler.Called x (if a.total != 0 then some burnCall else none) a d.c.slot b d.calls
  /-- The token program accepted the `Burn`, on the accounts as they were but for the two records. -/
  took : (a.total != 0) = true → AcceptedCall d.cpi (x.key burnCall.progSlot) (burnCall.data a d.c.slot b).toBytes
    ((burnCall.entries a d.c.slot b).list.map fun e => (x.key e.1, e.2)) d.pid
    [(x.key Settle.config, (settleConfigWrites b).words), (x.key Settle.epoch, (settleEpochWrites b).words)] d.c
    d.committed
  /-- The accounts of the `Burn` that the token program does not own keep their owner and data, and lose no
  lamports. -/
  others : (a.total != 0) = true → ∃ c₁, Wrote d.c c₁ d.pid [(x.key Settle.config, (settleConfigWrites b).words),
    (x.key Settle.epoch, (settleEpochWrites b).words)] ∧ ForeignKept (x.key burnCall.progSlot)
    (Handler.calledWith x burnCall a d.c.slot b) c₁ d.committed ∧ ForeignLamportsKept (x.key burnCall.progSlot)
    (Handler.calledWith x burnCall a d.c.slot b) c₁ d.committed
  wrote : WroteBut d.c d.committed d.pid [(x.key Settle.config, (settleConfigWrites b).words),
    (x.key Settle.epoch, (settleEpochWrites b).words)]
    (Handler.passedTo x (if a.total != 0 then some burnCall else none) a d.c.slot b)

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  obtain ⟨six, linked⟩ := handled d ok
  have called := linked.ranWith
  have apart : StrictInput.Prefix 6 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, _, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (HandlerContract.StrictInput.Prefix.of_ok PErr.aliasedAccounts d.fits same (by decide : 6 < 2 ^ 64)
      (by
        unfold settleSigned Handler.signedEntry at run
        exact run)).2
  obtain ⟨count, a, b, saw, address, sat, read, computed, _, made, _, wrote, _, took⟩ :=
    Handler.accepted_signed (n := Settle.count) settleChecks (call := burnCall) (when_ := fun a _ _ => a.total != 0)
      (dupErr := PErr.aliasedAccounts) (owned := rfl) (unsigned := fun _ _ _ => rfl) (settle_safe _)
      (settle_bounded _) sized d.fits called
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 count) 6) :=
    ⟨(d.key_eq saw Settle.config).symm, (d.key_eq saw Settle.epoch).symm, (d.key_eq saw Settle.authority).symm,
      (d.key_eq saw Settle.escrow).symm, (d.key_eq saw Settle.burnTo).symm, (d.key_eq saw Settle.token).symm⟩
  refine ⟨_, a, b, ⟨saw, six, named, keys ▸ apart.unique, address, sat, checked read, priced computed, made, took,
    fun yes => ?_, wrote⟩⟩
  obtain ⟨c₁, wrote₁, kept, grew⟩ := Handler.kept_signed (n := Settle.count) settleChecks (call := burnCall)
    (when_ := fun a _ _ => a.total != 0) (dupErr := PErr.aliasedAccounts) (owned := rfl)
    (unsigned := fun _ _ _ => rfl) (settle_safe _) (settle_bounded _) sized rfl d.fits linked count read computed yes
    (by exact (checked read).token.symm ▸ d.unlinked.1)
  exact ⟨c₁, wrote₁, kept, grew (modelled (checked read).token (priced computed))⟩

end Percolator.Reward.Proofs.SettleEpoch
