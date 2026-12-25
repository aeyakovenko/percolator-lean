import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import Percolator.Reward.Proofs.StartEpochChecks
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.TransactionHandlerSigned
import LeanSVM.Verify.PromiseHandler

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
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.StartEpoch

/-- What `startEpoch` checks, reads and writes. It is the same for every signer, so this one stands for all. -/
noncomputable abbrev startChecks (now : UInt64) : DslMultiWrite.VerifiedHandlerN 2 (Fin 10) 1 StartRead StartPlan :=
  (startEpoch ((startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).signer
    ⟨fun _ => systemProgId, fun _ => ⟨systemProgId, systemProgId, 0, .empty, false⟩,
      fun _ => false, fun _ => false, .empty, systemProgId, []⟩)
    now).toVerifiedHandlerN

theorem start_safe (now : UInt64) : (startChecks now).toUpdateN.Safe := by
  refine (startChecks now).safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
        tag := some (0, MAGIC_REWARD), errTag := PErr.invalidMagic }
    else
      { signer := true, writable := true, owner := .program, minSize := Rec.Epoch.size,
        exactSize := some Rec.Epoch.size, tag := some (0, 0), errTag := Err.accountAlreadyInitialized })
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
      simp only [startChecks, startEpoch, startConfigWrites, Writes.putPubkey,
        Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits,
        Fin.isValue, ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 =>
      simp only [startChecks, startEpoch, startEpochWrites, Writes.putPubkey,
        Writes.putPubkeyWords, Writes.put, Writes.nil,
        HandlerContract.Contract.Fits]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide

theorem start_bounded (now : UInt64) : (startChecks now).toUpdateN.Bounded := by
  refine (startChecks now).bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [startChecks, startEpoch, List.mem_cons, List.not_mem_nil, or_false] at hp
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
noncomputable abbrev startEntry : Ptr → SolanaM Unit :=
  Handler.signedEntry (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff) startChecks claimCall
    (fun a _ _ => a.claim != 0) PErr.aliasedAccounts

theorem handle_eq (input : Ptr) : handleStartEpoch input = startEntry input :=
  DslEvent.verifiedBody_eq _ _

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1) :
    dispatch ACC_MEM_LO st = startEpochEntry ACC_MEM_LO st := by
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
  ten : d.metas.length = Start.count
  named : Keys d x
  distinct : (List.ofFn x.key).Nodup
  apart : x.key Start.config ≠ x.key Start.epoch
  address : (startAuthority.storedBump Start.config Rec.Reward.pdaBumpOff).matchesPda x = true
  sat : ∀ q ∈ (startChecks d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  priced : Priced a.rollover a.claim a.minBatch a.rate d.c.slot a.slots a.previous a.over b
  called : Handler.Called x (if a.claim != 0 then some claimCall else none) a d.c.slot b d.calls
  wrote : WroteBut d.c d.committed d.pid [(x.key Start.config, (startConfigWrites a b).words),
    (x.key Start.epoch, (startEpochWrites a d.c.slot b).words)]
    (Handler.passedTo x (if a.claim != 0 then some claimCall else none) a d.c.slot b)
  isInputs : ∀ count : 10 ≤ d.metas.length,
    x = Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10
  readEval : (startChecks d.c.slot).read.eval x = .ok a
  computed : ((startChecks d.c.slot).compute a d.c.slot).eval = .ok b

theorem ran (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b := by
  have routed : RanCalling startEpochEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨ten, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rw [← show handleStartEpoch = startEntry from funext handle_eq]
    exact inner
  have apart : StrictInput.Prefix 10 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (HandlerContract.StrictInput.Prefix.of_ok PErr.aliasedAccounts d.fits same (by decide : 10 < 2 ^ 64)
      (by
        unfold startEntry Handler.signedEntry at run
        exact run)).2
  obtain ⟨count, a, b, saw, address, sat, read, computed, different, made, _, wrote, -⟩ :=
    Handler.ran_signed startChecks (start_safe _) (start_bounded _) claim_sized d.fits called
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10) :=
    ⟨(d.key_eq saw Start.config).symm, (d.key_eq saw Start.epoch).symm, (d.key_eq saw Start.dex).symm,
      (d.key_eq saw Start.market).symm, (d.key_eq saw Start.authority).symm, (d.key_eq saw Start.quoteMint).symm,
      (d.key_eq saw Start.dexVault).symm, (d.key_eq saw Start.quoteVault).symm, (d.key_eq saw Start.token).symm,
      (d.key_eq saw Start.core).symm⟩
  refine ⟨_, a, b, ⟨saw, ten, named, keys ▸ apart.unique, different 0 1 (by decide), address, sat, checked read ?_,
    priced computed, made, wrote, fun _ => rfl, read, computed⟩⟩
  rw [congrArg (fun a : ChainAcct => a.data.size) (saw.acct Start.market)]
  change (d.c.acctOrEmpty ((Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 10 count) 10).key
    Start.market)).data.size < 2 ^ 64
  rw [named.market]
  exact d.small Start.market

end Percolator.Reward.Proofs.StartEpoch
