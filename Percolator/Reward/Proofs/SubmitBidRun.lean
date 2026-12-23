import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionTransfer
import Percolator.Reward.Proofs.SubmitBidChecks
import Percolator.Reward.Audit.SubmitBid

/-!
# Percolator.Reward.Proofs.SubmitBidRun

Op 2 `SubmitBid`: what a successful run of the dispatcher checked, moved and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SubmitBid

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.SubmitBid

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem bid_safe : submitBid.toCpiUpdate2.Safe := by
  refine' submitBid.safe (spec₁ := ?s₁) (spec₂ := ?s₂) (Or.inl ?dist) ?mem₁ ?wr₁ ?own₁ ?mem₂ ?wr₂ ?own₂ ?fit
  case mem₁ => dsl_mem
  case wr₁ => rfl
  case own₁ => rfl
  case mem₂ => dsl_mem
  case wr₂ => rfl
  case own₂ => rfl
  case dist => dsl_mem
  case fit =>
    intro x a slot b _ _ _ _ _
    dsimp only [submitBid]
    simp only [Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil, HandlerContract.Contract.Fits]
    repeat' apply And.intro
    all_goals
      dsl_each
        dsimp only
        decide

theorem bid_bounded : submitBid.toCpiUpdate2.Bounded := by
  refine submitBid.bounded (by dsl_each decide) (fun x _ sat _ => ?_)
  change bidRead.bounded x
  svm_query_bounds [bidRead]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

theorem handle_eq (input : Ptr) :
    handleSubmitBid input = CheckedDispatch.exactly 8 (submitBid.entry LeanSVM.getClockSlot PErr.aliasedAccounts)
      (input := input) :=
  congrFun (congrArg (CheckedDispatch.exactly 8) (funext fun _ => DslEvent.verifiedBody_eq _ _)) input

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

/-- A successful entry has at least the eight accounts, pairwise different. -/
theorem distinct_of_ok (hB : AgaveTxBounds c ms sg ix) {st t : SvmState}
    (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hOk : submitBid.entry LeanSVM.getClockSlot PErr.aliasedAccounts ACC_MEM_LO st = .ok () t) :
    8 ≤ ms.length ∧ ((ms.take 8).map TxAccMeta.key).Nodup := by
  have hv := valid_at (pid := pid) hB hSt
  unfold VerifiedCpiHandler2.entry at hOk
  have hLen : 8 ≤ ms.length := by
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
  by_cases hA : HandlerContract.StrictInput.Aliased 8 ms
  · rw [HandlerContract.StrictInput.bind_error (parsePrefixStrict_reject_alias 8 _ hv hA hLen)] at hOk
    cases hOk
  · exact ⟨hLen, Classical.not_not.mp hA⟩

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
  wrote : WroteBut d.c d.after d.pid [(x.key Bid.epoch, (submitBid.fields₁ a d.c.slot b).words),
    (x.key Bid.receipt, (submitBid.fields₂ a d.c.slot b).words)] [x.key Bid.source, x.key Bid.escrow]
  noMore : d.rest = []
  long : 9 ≤ d.ix.size

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  obtain ⟨post, run, after⟩ := run_of_ok d ok
  have hSt : (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  rw [dispatch_eq d.fits hSt d.isBid.1 d.isBid.2, handle_eq] at run
  obtain ⟨eight, run⟩ := CheckedDispatch.exactly_ok (pid := d.pid) d.fits hSt run
  obtain ⟨count, distinct⟩ := distinct_of_ok d.fits hSt run
  have noMore : d.rest = [] := by
    have len : d.rest.length + 8 = 8 := eight
    exact List.length_eq_zero_iff.mp (by omega)
  have long : 9 ≤ d.ix.size := by
    obtain ⟨_, w, clock, rfl, _⟩ := SplExitAuto.clock_plain (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi)
      ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ (by decide : STACK_MEM_HI.toNat % 8 = 0)
    exact (submitBid.backward_ok_prefix bid_bounded (CommitCoverage.fullBundle (progId := d.pid) d.fits) hSt _ count
      (fun j => (⟨d.fits, distinct⟩ : StrictInput.Prefix 8 d.c d.metas d.sg d.ix d.pid).full _ j.isLt)
      clock.run run).1
  have called : RanCalling (submitBid.entry LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid
      d.after post.cpiCalls :=
    ⟨serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.rules, unlinked_nil,
      run, after, rfl⟩
  obtain ⟨x, a, b, saw, sat, read, computed, allowed, moved⟩ :=
    submitBid.transferred bidTransfer (rest := fun _ _ _ => Pure.pure ())
      (fun a _ b p => by
        funext s
        change bidTransfer.run a b p s = SolanaM.bind (bidTransfer.run a b p) (fun _ => SolanaM.pure ()) s
        unfold SolanaM.bind
        cases bidTransfer.run a b p s <;> rfl)
      (fun _ _ _ => KeepsAccounts.pure ()) bid_bounded bid_safe d.fits called
  have spl : x.key Bid.token = splTokenProgId := eq_of_beq allowed
  obtain ⟨_, moved, wrote⟩ := moved spl
  have keys : [d.config.key, d.epoch.key, d.receipt.key, d.bidder.key, d.source.key, d.escrow.key, d.mint.key,
      d.token.key] = List.ofFn x.key := by
    have h := saw.keys
    simpa [Call.metas, noMore] using h
  have injective : Function.Injective x.key := by
    have apart := List.pairwise_iff_getElem.mp (saw.keys ▸ distinct : (List.ofFn x.key).Nodup)
    intro i j same
    rcases Nat.lt_trichotomy i.val j.val with less | equal | more
    · exact (apart i.val j.val (by simp) (by simp) less (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same)).elim
    · exact Fin.ext equal
    · exact (apart j.val i.val (by simp) (by simp) more (by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact same.symm)).elim
  exact ⟨x, a, b, saw, injective, keys, sat, checked read computed, spl, moved, wrote, noMore, long⟩

end Percolator.Reward.Proofs.SubmitBid
