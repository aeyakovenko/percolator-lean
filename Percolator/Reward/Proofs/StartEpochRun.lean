import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Reward.Proofs.StartEpochChecks
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionHandlerSigned

/-!
# Percolator.Reward.Proofs.StartEpochRun

Op 1 `StartEpoch`: what a successful run of the dispatcher checked, called and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.StartEpoch

theorem start_safe (now : UInt64) : (startEpoch now).toUpdateN.Safe := by
  refine (startEpoch now).safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := RewOff.size, exactSize := some RewOff.size,
        tag := some (RewOff.magic, MAGIC_REWARD), errTag := PErr.invalidMagic }
    else
      { writable := true, owner := .program, minSize := EpochOff.size, exactSize := some EpochOff.size,
        tag := some (EpochOff.magic, 0), errTag := Err.accountAlreadyInitialized })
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
      simp only [startEpoch, startConfigWrites, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits, Fin.isValue, ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [startEpoch, startEpochWrites, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem start_bounded (now : UInt64) : (startEpoch now).toUpdateN.Bounded := by
  refine (startEpoch now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [startEpoch, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change startRead.bounded x
  svm_query_bounds [startRead, marketRead]
  all_goals first
    | (show LeanSVM.Verify.Query.Fits _ _ _ _
       apply fits_of_specs sat
       case mem => dsl_mem
       all_goals decide)
    -- The market's counter and status: read only when the first branch found the market ours and whole.
    | (rename_i seen alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    -- The status is read after the counter, which adds two hypotheses.
    | (rename_i seen _ _ alive
       split at seen
       · next whole =>
         rw [whole.2]
         decide
       · cases seen
         cases alive)
    | skip

theorem claim_sized : Handler.WellSized claimCall := by
  refine ⟨by decide, fun a slot b => ?_, by decide, fun a slot b => ?_, fun a slot b => ?_, fun _ h => by cases h⟩
  · change 9 ≤ 16
    decide
  · change 40 + 72 * 7 ≤ 544
    decide
  · change STACK_MEM_LO.toNat + 16 + 0 + 544 ≤ (STACK_MEM_HI - 40).toNat
    decide

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

/-- The instruction as `signedEntry` runs it. -/
abbrev startEntry : Ptr → SolanaM Unit :=
  Handler.signedEntry (startAuthority.storedBump Start.config RewOff.pdaBump) startEpoch claimCall
    (fun a _ _ => a.claim != 0) PErr.aliasedAccounts

theorem handle_eq (input : Ptr) : handleStartEpoch input = startEntry input :=
  DslEvent.verifiedBody_eq _ _

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    dispatch ACC_MEM_LO st = handleStartEpoch ACC_MEM_LO st := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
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

/-- A successful `StartEpoch`, as a run of the dispatcher from the serialized transaction. -/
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
structure Keys (d : Call) (x : Query.Inputs (Fin 10)) : Prop where
  config : x.key Start.config = d.config.key
  epoch : x.key Start.epoch = d.epoch.key
  dex : x.key Start.dex = d.dex.key
  market : x.key Start.market = d.market.key
  authority : x.key Start.authority = d.authority.key
  quoteMint : x.key Start.quoteMint = d.quoteMint.key
  dexVault : x.key Start.dexVault = d.dexVault.key
  quoteVault : x.key Start.quoteVault = d.quoteVault.key
  token : x.key Start.token = d.token.key
  core : x.key Start.core = d.core.key

/-- What a successful `StartEpoch` saw, checked, called and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 10)) (a : StartRead) (b : StartPlan) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  named : Keys d x
  distinct : (List.ofFn x.key).Nodup
  apart : x.key Start.config ≠ x.key Start.epoch
  address : (startAuthority.storedBump Start.config RewOff.pdaBump).matchesPda x = true
  sat : ∀ q ∈ (startEpoch d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  priced : Priced a.rollover a.claim a.minBatch a.rate d.c.slot a.slots a.previous a.over b
  called : Handler.Called x (if a.claim != 0 then some claimCall else none) a d.c.slot b d.calls
  wrote : WroteBut d.c d.after d.pid [(x.key Start.config, (startConfigWrites a b).words),
    (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)]
    (Handler.passedTo x (if a.claim != 0 then some claimCall else none) a d.c.slot b)

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  obtain ⟨post, run, after, calls⟩ := run_of_ok d ok
  have hSt : (serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi).mem =
    (serializeTx d.c d.metas d.sg d.ix d.pid).mem := rfl
  unfold Call.run at run
  rw [dispatch_eq d.fits hSt d.isStart.1 d.isStart.2, handle_eq] at run
  have prefixed := VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits hSt (by decide : 10 < 2 ^ 64)
    (by
      unfold startEntry Handler.signedEntry at run
      exact run)
  obtain ⟨_, apart⟩ := prefixed
  have called : RanCalling startEntry d.c d.metas d.sg d.ix d.pid d.after post.cpiCalls :=
    ⟨serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.rules,
      unlinked_nil, run, after, rfl⟩
  obtain ⟨count, a, b, saw, address, sat, read, computed, different, made, _, wrote, -⟩ :=
    Handler.ran_signed startEpoch (start_safe _) (start_bounded _) claim_sized d.fits called
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10) := by
    have each := keys
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.ofFn_succ,
      List.ofFn_zero, List.cons.injEq, and_true] at each
    obtain ⟨config, epoch, dex, market, authority, quoteMint, dexVault, quoteVault, token, core⟩ := each
    exact ⟨config.symm, epoch.symm, dex.symm, market.symm, authority.symm, quoteMint.symm, dexVault.symm,
      quoteVault.symm, token.symm, core.symm⟩
  refine ⟨_, a, b, ⟨saw, named, keys ▸ apart.unique, different 0 1 (by decide), address, sat, checked read ?_,
    priced computed, calls ▸ made, wrote⟩⟩
  rw [congrArg (fun a : ChainAcct => a.data.size) (saw.acct Start.market)]
  change (d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10).key
    Start.market)).data.size < 2 ^ 64
  rw [named.market]
  exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 d.market (by simp))

end Percolator.Reward.Proofs.StartEpoch
