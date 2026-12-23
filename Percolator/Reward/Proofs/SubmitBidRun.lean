import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TransactionStepCpi
import Percolator.Reward.Proofs.SubmitBidChecks
import Percolator.Reward.Audit.SubmitBid

/-!
# Percolator.Reward.Proofs.SubmitBidRun

Op 2 `SubmitBid`: what a successful run of the dispatcher checked, moved and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.CallRecord
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.SubmitBid

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem bid_safe : submitBid.toUpdateN.Safe := by
  refine submitBid.toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
        tag := some (EpochOff.magic, MAGIC_EPOCH), errTag := PErr.invalidMagic }
    else { writable := true, owner := .program, minSize := BidOff.size, exactSize := some BidOff.size })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.tail _ (List.Mem.head _)
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 =>
      simp only [submitBid, bidEpochWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits, Fin.isValue,
        ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [submitBid, bidReceiptWrites, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits, Fin.isValue]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem bid_bounded : submitBid.toUpdateN.Bounded := by
  refine submitBid.toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [submitBid, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change bidRead.bounded x
  svm_query_bounds [bidRead]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

theorem handle_eq (input : Ptr) :
    handleSubmitBid input = CheckedDispatch.exactly 8
      (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts) (input := input) :=
  rfl

theorem valid_at (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem) :
    ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
  LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2) :
    dispatch ACC_MEM_LO st = handleSubmitBid ACC_MEM_LO st := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv := valid_at hB hSt
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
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

/-- A successful bid, as a run of the dispatcher from the serialized transaction. -/
theorem run_of_ok (d : Call) (ok : d.ok) :
    ∃ post, Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi) = .ok () post ∧
      d.after = commitIx d.c d.metas d.sg post := by
  change Contract.succeeded
    (Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)) = true at ok
  cases h : Handlers.dispatch ACC_MEM_LO (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi) with
  | err e s =>
    rw [h] at ok
    cases ok
  | ok u post =>
    refine ⟨post, rfl, ?_⟩
    unfold Call.after executeChainIxWithCpi
    dsimp only
    rw [h]

/-- What a successful bid saw, checked, moved and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 8)) (a : BidRead) (b : BidPlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  distinct : Function.Injective x.key
  keys : [d.config.key, d.epoch.key, d.receipt.key, d.bidder.key, d.source.key, d.escrow.key, d.mint.key,
    d.token.key] = List.ofFn x.key
  sat : ∀ q ∈ submitBid.specs, q.2.Sat x q.1
  checks : Checked x d.c.slot a b
  spl : x.key Bid.token = splTokenProgId
  moved : Transferred d.c d.after (x.key Bid.mint) (x.key Bid.source) (x.key Bid.escrow) (x.key Bid.bidder) a.amount
  wrote : WroteBut d.c d.after d.pid [(x.key Bid.epoch, (bidEpochWrites b).words),
    (x.key Bid.receipt, (bidReceiptWrites a b).words)] [x.key Bid.source, x.key Bid.escrow]
  noMore : d.rest = []
  long : 9 ≤ d.ix.size

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  obtain ⟨post, run, after⟩ := run_of_ok d ok
  have hSt : (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  rw [dispatch_eq d.fits hSt d.isBid.1 d.isBid.2, handle_eq] at run
  obtain ⟨eight, run⟩ := CheckedDispatch.exactly_ok (pid := d.pid) d.fits hSt run
  have noMore : d.rest = [] := by
    have len : d.rest.length + 8 = 8 := eight
    exact List.length_eq_zero_iff.mp (by omega)
  obtain ⟨_, apart⟩ := VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits hSt (by decide : 8 < 2 ^ 64)
    (by
      unfold Handler.entry at run
      exact run)
  have called : RanCalling (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas
      d.sg d.ix d.pid d.after post.cpiCalls :=
    ⟨serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.rules,
      unlinked_nil, run, after, rfl⟩
  have long : 9 ≤ d.ix.size := by
    obtain ⟨_, _, _, _, _, _, long, _⟩ := Handler.ran_from (fun _ => submitBid) bid_safe bid_bounded d.fits hSt rfl rfl
      rfl run
    exact long
  obtain ⟨count, a, b, saw, sat, read, computed, _, done⟩ :=
    Handler.ran_transfer (fun _ => submitBid) bid_safe bid_bounded (spl := bidTransfer)
      (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) d.fits called (by decide)
      (by
        change ∀ i : Fin 2, submitBid.targets i ≠ Bid.source ∧ submitBid.targets i ≠ Bid.escrow
        decide)
  dsimp only at done
  rw [ite_eq_left rfl] at done
  obtain ⟨allows, _, token⟩ := done
  have spl := eq_of_beq allows
  obtain ⟨_, moved, wrote⟩ := token spl
  let x := Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 8 count) 8
  have keys : [d.config.key, d.epoch.key, d.receipt.key, d.bidder.key, d.source.key, d.escrow.key, d.mint.key,
      d.token.key] = List.ofFn x.key := by
    refine Eq.trans ?_ saw.keys
    simp [noMore]
  have injective : Function.Injective x.key := by
    have nodup : (List.ofFn x.key).Nodup := saw.keys ▸ apart.unique
    have apart_ := List.pairwise_iff_getElem.mp nodup
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (apart_ i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (apart_ j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  exact ⟨x, a, b, saw, injective, keys, sat, checked read computed, spl, moved, wrote, noMore, long⟩

end Percolator.Reward.Proofs.SubmitBid
