import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.PromiseHandler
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
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward Percolator.Reward.Audit.SubmitBid

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem bid_safe : submitBid.toUpdateN.Safe := by
  refine submitBid.toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := Rec.Epoch.size, exactSize := some Rec.Epoch.size,
        tag := some (0, Rec.Epoch.marker), errTag := PErr.invalidMagic }
    else { writable := true, owner := .program, minSize := Rec.Bid.size, exactSize := some Rec.Bid.size })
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

/-- The accounts the handler names are those of the call. -/
structure Keys (d : Call) (x : Query.Inputs (Fin 8)) : Prop where
  config : x.key Bid.config = d.config.key
  epoch : x.key Bid.epoch = d.epoch.key
  receipt : x.key Bid.receipt = d.receipt.key
  bidder : x.key Bid.bidder = d.bidder.key
  source : x.key Bid.source = d.source.key
  escrow : x.key Bid.escrow = d.escrow.key
  mint : x.key Bid.mint = d.mint.key
  token : x.key Bid.token = d.token.key

/-- What a successful `SubmitBid` saw, checked, moved and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 8)) (a : BidRead) (b : BidPlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  named : Keys d x
  eight : d.metas.length = Bid.count
  distinct : (List.ofFn x.key).Nodup
  sat : ∀ q ∈ submitBid.specs, q.2.Sat x q.1
  checks : Checked x d.c.slot a b
  long : 9 ≤ d.ix.size
  spl : x.key Bid.token = splTokenProgId
  paid : ∃ made, d.calls = [made] ∧ made.Is (x.key Bid.token)
    [(x.key Bid.source, true, false), (x.key Bid.mint, false, false), (x.key Bid.escrow, true, false),
      (x.key Bid.bidder, false, true)] (transferCheckedData a.amount a.decimals)
  moved : Transferred d.c d.committed (x.key Bid.mint) (x.key Bid.source) (x.key Bid.escrow) (x.key Bid.bidder)
    a.amount
  wrote : WroteBut d.c d.committed d.pid [(x.key Bid.epoch, (bidEpochWrites b).words),
    (x.key Bid.receipt, (bidReceiptWrites a b).words)] [x.key Bid.source, x.key Bid.escrow]

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  have routed : RanCalling handleSubmitBid d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨eight, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas
      d.sg d.ix d.pid d.committed d.calls := inner
  have apart : StrictInput.Prefix 8 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits same (by decide : 8 < 2 ^ 64)
      (by
        unfold Handler.entry at run
        exact run)).2
  have long : 9 ≤ d.ix.size := by
    obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, _, _⟩ := called
    obtain ⟨_, _, _, _, _, _, long, _⟩ :=
      Handler.ran_from (fun _ => submitBid) bid_safe bid_bounded d.fits same stack now none run
    exact long
  obtain ⟨count, a, b, saw, sat, read, computed, _, done⟩ :=
    Handler.ran_transfer (fun _ => submitBid) bid_safe bid_bounded (spl := bidTransfer)
      (when_ := fun _ _ _ => true) (fun _ _ _ _ => rfl) d.fits called (by decide)
      (by
        change ∀ i : Fin 2, submitBid.targets i ≠ Bid.source ∧ submitBid.targets i ≠ Bid.escrow
        decide)
  dsimp only at done
  rw [ite_eq_left rfl] at done
  obtain ⟨allows, made, token⟩ := done
  have spl := eq_of_beq allows
  obtain ⟨_, moved, wrote⟩ := token spl
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 8 count) 8) :=
    ⟨(d.key_eq saw Bid.config).symm, (d.key_eq saw Bid.epoch).symm, (d.key_eq saw Bid.receipt).symm,
      (d.key_eq saw Bid.bidder).symm, (d.key_eq saw Bid.source).symm, (d.key_eq saw Bid.escrow).symm,
      (d.key_eq saw Bid.mint).symm, (d.key_eq saw Bid.token).symm⟩
  exact ⟨_, a, b, ⟨saw, named, eight, keys ▸ apart.unique, sat, checked read computed, long, spl, made, moved, wrote⟩⟩

end Percolator.Reward.Proofs.SubmitBid
