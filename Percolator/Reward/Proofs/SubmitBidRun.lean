import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransferAccepted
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
open LeanSVM.Verify.DslBoundCpiExt
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward Percolator.Reward.Audit.SubmitBid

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

/-- A transfer out of the chain as the call saw it is one out of the chain before the instruction, if the two token
accounts were the same there. The token is the destination's. -/
theorem transferred_before {before c c' : Chain} {mint src dst auth : Pubkey} {amount : UInt64}
    (moved : Transferred before c' mint src dst auth amount) (source : before.acctOrEmpty src = c.acctOrEmpty src)
    (destination : before.acctOrEmpty dst = c.acctOrEmpty dst) :
    Transferred c c' (c.acctOrEmpty dst).splMint src dst auth amount := by
  have same : (c.acctOrEmpty dst).splMint = mint := destination ▸ moved.destination.2.2
  have at_ : ∀ k, before.acctOrEmpty k = c.acctOrEmpty k → IsTokenAccount before mint k → IsTokenAccount c mint k :=
    fun k eq is => by
      unfold IsTokenAccount at is ⊢
      exact eq ▸ is
  rw [same]
  exact ⟨at_ _ source moved.source, at_ _ destination moved.destination, source ▸ moved.allowed, source ▸ moved.left,
    destination ▸ moved.arrived, source ▸ moved.sourceBytes, source ▸ moved.sourceByOwner,
    destination ▸ moved.destinationBytes, source ▸ destination ▸ moved.wrapped,
    source ▸ destination ▸ moved.unwrapped⟩

theorem sized : Handler.WellSized bidTransfer := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [bidTransfer, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

theorem handle_eq (input : Ptr) :
    handleSubmitBid input = CheckedDispatch.exactly 7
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
structure Keys (d : Call) (x : Query.Inputs (Fin 7)) : Prop where
  config : x.key Bid.config = d.config.key
  epoch : x.key Bid.epoch = d.epoch.key
  receipt : x.key Bid.receipt = d.receipt.key
  bidder : x.key Bid.bidder = d.bidder.key
  source : x.key Bid.source = d.source.key
  escrow : x.key Bid.escrow = d.escrow.key
  token : x.key Bid.token = d.token.key

/-- What a successful `SubmitBid` saw, checked, moved and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 7)) (a : BidRead) (b : BidPlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  named : Keys d x
  seven : d.metas.length = Bid.count
  distinct : (List.ofFn x.key).Nodup
  sat : ∀ q ∈ submitBid.specs, q.2.Sat x q.1
  checks : Checked x d.c.slot a b
  long : 9 ≤ d.ix.size
  spl : x.key Bid.token = splTokenProgId
  paid : ∃ made, d.calls = [made] ∧ made.Is (x.key Bid.token)
    [(x.key Bid.source, true, false), (x.key Bid.escrow, true, false), (x.key Bid.bidder, false, true)]
    (3 :: u64ToLeBytes a.amount)
  moved : Transferred d.c d.committed (d.c.acctOrEmpty (x.key Bid.escrow)).splMint (x.key Bid.source)
    (x.key Bid.escrow) (x.key Bid.bidder) a.amount
  /-- SPL Token transfers between two wrapped SOL accounts or between two others. -/
  alike : (d.c.acctOrEmpty (x.key Bid.source)).splIsNative = 0 ↔
    (d.c.acctOrEmpty (x.key Bid.escrow)).splIsNative = 0
  wrote : WroteBut d.c d.committed d.pid [(x.key Bid.epoch, (bidEpochWrites b).words),
    (x.key Bid.receipt, (bidReceiptWrites a b).words)] [x.key Bid.source, x.key Bid.escrow]

/-- A successful call ran the handler of Op 2, on exactly its seven accounts. -/
theorem handled (d : Call) (ok : d.ok) : d.metas.length = Bid.count ∧
    RanWith d.cpi (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix
      d.pid d.committed d.calls := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  have same : d.start.mem = (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
  change CheckedDispatch.exactly 7 (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts)
    Err.invalidArgument ACC_MEM_LO d.start = _ at run
  rw [CheckedDispatch.exactly_run (pid := d.pid) d.fits same (by decide)] at run
  by_cases few : d.metas.length < 7
  · rw [ite_eq_left few] at run
    cases run
  rw [ite_eq_right few] at run
  by_cases many : 7 < d.metas.length
  · rw [ite_eq_left many] at run
    cases run
  rw [ite_eq_right many] at run
  exact ⟨Nat.le_antisymm (Nat.le_of_not_lt many) (Nat.le_of_not_lt few), d.start, post, rfl, same, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, d.policy, d.unlinked, run, committed, calls.symm⟩

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  have routed : RanCalling handleSubmitBid d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨seven, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling (Handler.entry (fun _ => submitBid) LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas
      d.sg d.ix d.pid d.committed d.calls := inner
  have apart : StrictInput.Prefix 7 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (HandlerContract.StrictInput.Prefix.of_ok PErr.aliasedAccounts d.fits same (by decide : 7 < 2 ^ 64)
      (by
        unfold Handler.entry at run
        exact run)).2
  have long : 9 ≤ d.ix.size := by
    obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, _, _⟩ := called
    obtain ⟨_, _, _, _, _, _, long, _⟩ :=
      Handler.ran_from (fun _ => submitBid) bid_safe bid_bounded d.fits same stack now none run
    exact long
  obtain ⟨count, a, b, saw, sat, read, computed, _, made, wrote, _, took⟩ :=
    Handler.accepted_call (fun _ => submitBid) bid_safe bid_bounded (spec := bidTransfer)
      (when_ := fun _ _ _ => true) sized (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) d.fits (handled d ok).2
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7) :=
    ⟨(d.key_eq saw Bid.config).symm, (d.key_eq saw Bid.epoch).symm, (d.key_eq saw Bid.receipt).symm,
      (d.key_eq saw Bid.bidder).symm, (d.key_eq saw Bid.source).symm, (d.key_eq saw Bid.escrow).symm,
      (d.key_eq saw Bid.token).symm⟩
  have keys := saw.keys
  have unique : (List.ofFn (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key).Nodup :=
    keys ▸ apart.unique
  have facts := checked read computed
  have program := facts.spl
  have different : ∀ i j : Fin 7, i ≠ j → (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i
      ≠ (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key j := fun i j ne same => by
    have pairs := List.pairwise_iff_getElem.mp unique
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact pairs i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)
    · exact ne (Fin.ext equal)
    · exact pairs j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)
  simp only [↓reduceIte, Handler.Called] at made
  obtain ⟨call, is, shape⟩ := made
  have accepted := took rfl
  have data : (bidTransfer.data a d.c.slot b).toBytes = SplTransfer.data a.amount := rfl
  have calls : Handler.calledWith (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7)
      bidTransfer a d.c.slot b = SplTransfer.accounts
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.source)
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.escrow)
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.bidder) := rfl
  have target : (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key bidTransfer.progSlot =
      splTokenProgId := program
  rw [target, data, calls] at accepted
  -- the call reached the token program, whatever handler the chain runs
  obtain ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩ := accepted
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, shown⟩ := SplTransfer.shown presents
    rw [shown.op]
    decide
  rw [d.policy.token_call presents.program op] at took₀
  have plain : AcceptedCall defaultCpiHandler splTokenProgId (SplTransfer.data a.amount)
      (SplTransfer.accounts ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.source)
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.escrow)
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.bidder)) d.pid
      (List.ofFn fun i =>
        ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key (submitBid.targets i),
          (submitBid.fields i a d.c.slot b).words)) d.c d.committed :=
    ⟨c₀, mem, inv, mem', wrote₀, presents, took₀, answered⟩
  obtain ⟨c₁, before, moved⟩ := SplTransfer.of_accepted_call (different Bid.source Bid.escrow (by decide))
    (different Bid.escrow Bid.bidder (by decide)) plain
  have untouched : ∀ i : Fin 7, i ≠ Bid.epoch → i ≠ Bid.receipt →
      c₁.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i) =
      d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i) :=
    fun i one two => by
      refine before.others _ ?_
      change (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i ∉
        [(Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.epoch,
          (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.receipt]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨different _ _ one, different _ _ two⟩
  have alike : (d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key
        Bid.source)).splIsNative = 0 ↔ (d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid
        (prefixIndex 7 count) 7).key Bid.escrow)).splIsNative = 0 := by
    obtain ⟨c₂, mem₂, inv₂, mem₂', wrote₂, presents₂, accepted₂, -⟩ := plain
    have ready := SplTransfer.ready_of_accepted presents₂ (different Bid.source Bid.escrow (by decide))
      (different Bid.escrow Bid.bidder (by decide)) accepted₂
    have kept : ∀ i : Fin 7, i ≠ Bid.epoch → i ≠ Bid.receipt →
        c₂.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i) =
        d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i) :=
      fun i one two => by
        refine wrote₂.others _ ?_
        change (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key i ∉
          [(Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.epoch,
            (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.receipt]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨different _ _ one, different _ _ two⟩
    have both := ready.native
    rw [kept Bid.source (by decide) (by decide), kept Bid.escrow (by decide) (by decide)] at both
    exact both
  have transferred := transferred_before (c := d.c) moved (untouched Bid.source (by decide) (by decide))
    (untouched Bid.escrow (by decide) (by decide))
  rw [calls, data, show (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key
    bidTransfer.progSlot = (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 7 count) 7).key Bid.token
      from rfl] at shape
  exact ⟨_, a, b, ⟨saw, named, seven, unique, sat, facts, long, program, ⟨call, is, shape⟩, transferred, alike, wrote⟩⟩

end Percolator.Reward.Proofs.SubmitBid
