import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionBurn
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
open LeanSVM.Verify.DslCpiMintBurn
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.SettleEpoch

theorem settle_safe (now : UInt64) : (settleEpoch now).toUpdateN.Safe := by
  refine (settleEpoch now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := RewOff.size, exactSize := some RewOff.size,
        tag := some (RewOff.magic, MAGIC_REWARD), errTag := PErr.invalidMagic }
    else
      { writable := true, owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
        tag := some (EpochOff.magic, MAGIC_EPOCH), errTag := PErr.invalidMagic })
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
      simp only [settleEpoch, settleConfigWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits, Fin.isValue,
        ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [settleEpoch, settleEpochWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem settle_bounded (now : UInt64) : (settleEpoch now).toUpdateN.Bounded := by
  refine (settleEpoch now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [settleEpoch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change settleRead.bounded x
  svm_query_bounds [settleRead]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem handle_eq (input : Ptr) :
    handleSettleEpoch input = Handler.entry settleEpoch LeanSVM.getClockSlot PErr.aliasedAccounts input :=
  rfl

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3) :
    dispatch ACC_MEM_LO st = handleSettleEpoch ACC_MEM_LO st := by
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

/-- A successful `SettleEpoch`, as a run of the dispatcher from the serialized transaction. -/
theorem run_of_ok (d : Call) (ok : d.ok) :
    ∃ post, d.run = .ok () post ∧ d.after = commitIx d.c d.metas d.sg post ∧ d.calls = post.cpiCalls := by
  change Contract.succeeded d.run = true at ok
  cases h : d.run with
  | err e s =>
    rw [h] at ok
    cases ok
  | ok u post =>
    refine ⟨post, rfl, ?_, by simp only [Call.calls, h]⟩
    unfold Call.after executeChainIxWithCpi
    unfold Call.run at h
    dsimp only
    rw [h]

/-- The accounts the handler names are those of the call. -/
structure Keys (d : Call) (x : Query.Inputs (Fin 6)) : Prop where
  config : x.key Settle.config = d.config.key
  epoch : x.key Settle.epoch = d.epoch.key
  authority : x.key Settle.authority = d.authority.key
  escrow : x.key Settle.escrow = d.escrow.key
  mint : x.key Settle.mint = d.mint.key
  token : x.key Settle.token = d.token.key

/-- What a successful `SettleEpoch` saw, checked, called and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 6)) (a : SettleRead) (b : SettlePlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  named : Keys d x
  distinct : (List.ofFn x.key).Nodup
  sat : ∀ q ∈ (settleEpoch d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  priced : Priced a d.c.slot b
  burned : (a.total != 0) = true →
    (∃ made, d.calls = [made] ∧ made.Is splTokenProgId
      [(x.key Settle.escrow, true, false), (x.key Settle.mint, true, false), (x.key Settle.authority, false, true)]
      (8 :: u64ToLeBytes a.total)) ∧
    Burned d.c d.after (x.key Settle.mint) (x.key Settle.escrow) (x.key Settle.authority) a.total
  silent : ¬ (a.total != 0) = true → d.calls = []
  wrote : WroteBut d.c d.after d.pid [(x.key Settle.config, (settleConfigWrites b).words),
    (x.key Settle.epoch, (settleEpochWrites b).words)]
    (if a.total != 0 then [x.key Settle.escrow, x.key Settle.mint] else [])

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  obtain ⟨post, run, after, calls⟩ := run_of_ok d ok
  have hSt : (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  unfold Call.run at run
  rw [dispatch_eq d.fits hSt d.isSettle.1 d.isSettle.2, handle_eq] at run
  have prefixed := VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits hSt (by decide : 6 < 2 ^ 64)
    (by
      unfold Handler.entry at run
      exact run)
  obtain ⟨_, apart⟩ := prefixed
  have called : RanCalling (Handler.entry settleEpoch LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix
      d.pid d.after post.cpiCalls :=
    ⟨serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.rules,
      unlinked_nil,
      run, after, rfl⟩
  obtain ⟨count, a, b, saw, sat, read, computed, _, done⟩ :=
    Handler.ran_burn_signed settleEpoch (settle_safe _) (settle_bounded _) (burn := burnCall)
      (when_ := fun a _ _ => a.total != 0) (fun _ _ _ _ => rfl) d.fits called (by decide) (by decide) (by decide)
      (by
        change ∀ i : Fin 2, (settleEpoch 0).targets i ≠ Settle.escrow ∧ (settleEpoch 0).targets i ≠ Settle.mint
        decide)
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 6 count) 6) := by
    have each := keys
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ,
      List.ofFn_zero, List.cons.injEq, and_true] at each
    obtain ⟨config, epoch, authority, escrow, mint, token⟩ := each
    exact ⟨config.symm, epoch.symm, authority.symm, escrow.symm, mint.symm, token.symm⟩
  dsimp only at done
  rw [← calls] at done
  refine ⟨_, a, b, ⟨saw, named, keys ▸ apart.unique, sat, checked read, priced computed, ?_, ?_, ?_⟩⟩
  · intro some_
    rw [ite_eq_left some_] at done
    exact ⟨done.2.1, done.2.2.2.1⟩
  · intro none_
    rw [ite_eq_right none_] at done
    exact done.1
  · split
    · next some_ =>
      rw [ite_eq_left some_] at done
      exact done.2.2.2.2
    · next none_ =>
      rw [ite_eq_right none_] at done
      exact done.2

end Percolator.Reward.Proofs.SettleEpoch
