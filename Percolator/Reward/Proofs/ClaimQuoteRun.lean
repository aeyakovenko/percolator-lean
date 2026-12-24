import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.TransactionStepCpi
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerCloses
import LeanSVM.Verify.PromiseHandler
import Percolator.Reward.Proofs.ClaimQuoteChecks

/-!
# Percolator.Reward.Proofs.ClaimQuoteRun

Op 4 `ClaimQuote`: what a successful run of the dispatcher checked, called and wrote.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimQuote

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CallRecord
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.ClaimQuote

theorem claim_safe (now : UInt64) : (claimQuote now).toUpdateN.Safe := by
  refine (claimQuote now).toVerifiedHandlerN.safe
    (tSpecs := fun i => if i = 0 then
      { writable := true, owner := .program, minSize := Rec.Reward.size, exactSize := some Rec.Reward.size,
        tag := some (0, Rec.Reward.marker), errTag := PErr.invalidMagic }
    else
      { writable := true, owner := .program, minSize := Rec.Bid.size, exactSize := some Rec.Bid.size,
        tag := some (0, Rec.Bid.marker), errTag := PErr.invalidMagic })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j, ne with
    | 0, 0, ne => exact absurd rfl ne
    | 0, 1, _ => exact Or.inl (List.Mem.head _)
    | 1, 0, _ => exact Or.inr (List.Mem.head _)
    | 1, 1, ne => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.head _
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 =>
      simp only [claimQuote, claimConfigWrites, Writes.put, Writes.nil, HandlerContract.Contract.Fits, Fin.isValue,
        ↓reduceIte]
      repeat' apply And.intro
      all_goals
        dsl_each
          dsimp only
          decide
    | 1 => simp [claimQuote, Writes.nil, HandlerContract.Contract.Fits]

theorem claim_bounded (now : UInt64) : (claimQuote now).toUpdateN.Bounded := by
  refine (claimQuote now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [claimQuote, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨trivial, by decide⟩
  change claimRead.bounded x
  svm_query_bounds [claimRead]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}

theorem handle_eq (input : Ptr) :
    handleClaimQuote input = Handler.entry claimAndClose LeanSVM.getClockSlot PErr.aliasedAccounts input :=
  rfl

theorem dispatch_eq (hB : AgaveTxBounds c ms sg ix) {st : SvmState} (hSt : st.mem = (serializeTx c ms sg ix pid).mem)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4) :
    dispatch ACC_MEM_LO st = claimQuoteEntry ACC_MEM_LO st := by
  let b := CommitCoverage.fullBundle (progId := pid) hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) hSt (hB.valid_input pid)
  have hLen : (UInt64.ofNat ix.size).toNat = ix.size := b.ixSlice_len_toNat
  have hGe : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [hLen]
    exact hPos)
  have hTag : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 4 := by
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
structure Keys (d : Call) (x : Query.Inputs (Fin 9)) : Prop where
  config : x.key Claim.config = d.config.key
  epoch : x.key Claim.epoch = d.epoch.key
  receipt : x.key Claim.receipt = d.receipt.key
  bidder : x.key Claim.bidder = d.bidder.key
  authority : x.key Claim.authority = d.authority.key
  vault : x.key Claim.vault = d.vault.key
  bidderTok : x.key Claim.bidderTok = d.bidderTok.key
  quoteMint : x.key Claim.quoteMint = d.quoteMint.key
  token : x.key Claim.token = d.token.key

/-- What a successful `ClaimQuote` saw, checked, called and wrote. -/
structure Ran (d : Call) (x : Query.Inputs (Fin 9)) (a : ClaimRead) (b : ClaimPlan) (c₁ : Chain) : Prop where
  saw : Saw x d.c d.metas d.sg d.ix d.pid
  named : Keys d x
  nine : d.metas.length = Claim.count
  distinct : (List.ofFn x.key).Nodup
  sat : ∀ q ∈ (claimQuote d.c.slot).specs, q.2.Sat x q.1
  read : Checked x a
  priced : Priced a b
  paid : (b.pay != 0) = true →
    (∃ made, d.calls = [made] ∧ made.Is (x.key Claim.token)
      [(x.key Claim.vault, true, false), (x.key Claim.quoteMint, false, false), (x.key Claim.bidderTok, true, false),
        (x.key Claim.authority, false, true)] (transferCheckedData b.pay a.decimals)) ∧
    x.key Claim.token = splTokenProgId ∧
    Transferred d.c c₁ (x.key Claim.quoteMint) (x.key Claim.vault) (x.key Claim.bidderTok)
      (x.key Claim.authority) b.pay
  silent : ¬ (b.pay != 0) = true → d.calls = []
  /-- The authority that pays signed from outside, or is the reward's address. -/
  authOk : (b.pay != 0) = true → claimTransfer.auth.AuthOk x d.sg a
  wrote : WroteBut d.c c₁ d.pid [(x.key Claim.config, (claimConfigWrites b).words), (x.key Claim.receipt, [])]
    (if b.pay != 0 then [x.key Claim.vault, x.key Claim.bidderTok] else [])
  /-- The last step: the receipt is closed and its lamports go to the bidder. -/
  closed : Handler.ClosedInto d.c c₁ d.committed (x.key Claim.receipt) (x.key Claim.bidder)

theorem ran (d : Call) (ok : d.ok) : ∃ x a b c₁, Ran d x a b c₁ := by
  have routed : RanCalling claimQuoteEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨nine, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling (Handler.entry claimAndClose LeanSVM.getClockSlot PErr.aliasedAccounts) d.c d.metas d.sg
      d.ix d.pid d.committed d.calls := by
    rw [← show handleClaimQuote = Handler.entry claimAndClose LeanSVM.getClockSlot PErr.aliasedAccounts from
      funext handle_eq]
    exact inner
  have apart : StrictInput.Prefix 9 d.c d.metas d.sg d.ix d.pid := by
    obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, run, _, _⟩ := called
    exact (VerifiedHandler2.prefixTrailing_of_ok PErr.aliasedAccounts d.fits same (by decide : 9 < 2 ^ 64)
      (by
        unfold Handler.entry at run
        exact run)).2
  obtain ⟨c₁, _, first, shut⟩ := Handler.ran_closes claimQuote 1 Claim.bidder (claim_safe _) (claim_bounded _)
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩
    (by change Claim.receipt ≠ Claim.bidder
        decide) d.fits called (by decide)
  obtain ⟨count, a, b, saw, sat, read, computed, _, done⟩ :=
    Handler.ran_transfer claimQuote (claim_safe _) (claim_bounded _) (spl := claimTransfer)
      (when_ := fun _ _ b => b.pay != 0) (fun _ _ _ _ => rfl) d.fits first (by decide)
      (by
        change ∀ i : Fin 2, (claimQuote 0).targets i ≠ Claim.vault ∧ (claimQuote 0).targets i ≠ Claim.bidderTok
        decide)
  have keys := saw.keys
  have named : Keys d (Query.trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 9 count) 9) :=
    ⟨(d.key_eq saw Claim.config).symm, (d.key_eq saw Claim.epoch).symm, (d.key_eq saw Claim.receipt).symm,
      (d.key_eq saw Claim.bidder).symm, (d.key_eq saw Claim.authority).symm, (d.key_eq saw Claim.vault).symm,
      (d.key_eq saw Claim.bidderTok).symm, (d.key_eq saw Claim.quoteMint).symm, (d.key_eq saw Claim.token).symm⟩
  dsimp only at done
  refine ⟨_, a, b, c₁, ⟨saw, named, nine, keys ▸ apart.unique, sat, checked read, priced (slot := d.c.slot) computed,
    ?_,
    ?_, ?_, ?_,
    ?_⟩⟩
  · intro some_
    rw [ite_eq_left some_] at done
    have token := eq_of_beq done.1
    have moved := done.2.2 token
    exact ⟨done.2.1, token, moved.2.1⟩
  · intro none_
    rw [ite_eq_right none_] at done
    exact done.1
  · intro some_
    rw [ite_eq_left some_] at done
    exact (done.2.2 (eq_of_beq done.1)).1
  · split
    · next some_ =>
      rw [ite_eq_left some_] at done
      exact (done.2.2 (eq_of_beq done.1)).2.2
    · next none_ =>
      rw [ite_eq_right none_] at done
      exact done.2
  · exact shut

end Percolator.Reward.Proofs.ClaimQuote
