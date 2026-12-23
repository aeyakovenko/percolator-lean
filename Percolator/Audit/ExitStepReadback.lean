import Percolator.Audit.ExitStepQueueInstances
import Percolator.Audit.ExitStepCorollaries
import Percolator.Verify.PromiseInsBufDelayedExitFwd

/-!
# Percolator.Audit.ExitStepReadback

Short readings of the queue-op `ExitStepIff` instances (`percolator-lean#343`). The success direction
passes both rejection arms, so each corollary reads the signer, the key bindings and the written fields
from `ProgramDispatch.ok = true` alone.
-/

set_option autoImplicit false

namespace Percolator.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.HandlerCpiWriteback (words_apply_other)
open LeanSVM.Verify.MathSpecs
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-! ### 1. Generic readback -/

/-- A successful run of an instance with no extra precondition satisfies `Enabled` and commits `Eff`. -/
theorem ExitStepIff.ok_exit {n : Nat} {P : ProgramDispatch} {op : UInt8} {roles : Fin n → DupRole}
    {Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIff P op roles (fun _ _ _ => True) Enabled none Eff) (hwf : DupRole.WellFormed roles)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hOk : P.ok c pid ms sg ix = true) :
    ∃ S : PrefixWithDup n roles c ms sg ix pid,
      let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
      Enabled x ⟨pid, ms, sg⟩ c ∧ (P.run c pid ms sg ix).accts = Eff x ⟨pid, ms, sg⟩ c := by
  have S := h.prefix_of_ok hwf hB hPos hOp hOk
  have main := h.1 c pid ms sg ix S hPos hOp trivial
  have en := main.1.mp hOk
  exact ⟨S, en.1, main.2.2.2 en⟩

/-- A surviving writable account holds the working database's value. -/
theorem commit_apply {K : Contract} {s : Scope} {c : Chain} {k : Pubkey} {a : ChainAcct}
    (wr : metaIsWritable s.metas k = true) (h : K.commit s c k = some a) : a = K.apply c.acctOrEmpty k := by
  simp only [Contract.commit, wr, ↓reduceIte] at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- A surviving account the contract does not touch keeps its value. -/
theorem commit_frame {K : Contract} {s : Scope} {c : Chain} {k : Pubkey} {a : ChainAcct}
    (same : K.apply c.acctOrEmpty k = c.acctOrEmpty k) (h : K.commit s c k = some a) : a = c.acctOrEmpty k := by
  cases wr : metaIsWritable s.metas k
  · simp only [Contract.commit, wr, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Chain.acctOrEmpty, h]
  · exact (commit_apply wr h).trans same

/-! ### 2. Insurance Ops 5 and 4 -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Insurance.Proofs
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- The receipt after `CancelWithdraw`, read back from the committed bytes. -/
theorem insCancel_rec (c : Chain) (r : Pubkey) (size : (c.acctOrEmpty r).data.size = 136) :
    InsReceipt.readBytes ((Contract.words r (CancelRun.cancelWords c.slot)).apply c.acctOrEmpty r).data =
      { recOf c r with pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  simp (disch := first | omega | (simp [patch_size, size])) [recOf, InsReceipt.readBytes,
    Contract.words, Contract.apply,
    InsRecOff.pendingWithdrawShares, InsRecOff.withdrawRequestSlot, InsRecOff.withdrawUnlockSlot,
    InsRecOff.exitCapPayout, InsRecOff.startSlot, InsReceipt.magicOff,
    InsReceipt.sharesOff, InsReceipt.poolOff, InsReceipt.ownerOff, InsReceipt.depositSlotOff,
    InsReceipt.pendingOff, InsReceipt.unlockOff, InsReceipt.startSlotOff, InsReceipt.requestSlotOff,
    InsReceipt.exitCapOff, InsReceipt.minSharesOff, patch_pk_disjoint, patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- The checks and writes behind an accepted `RequestWithdraw`. -/
theorem insReq_inv {x : Query.Inputs (Fin 4)} {s : Scope} {c : Chain} (h : InsRequestEnabled x s c) :
    x.writable 1 = true ∧ x.signer 2 = true ∧ 136 ≤ (x.acct 1).data.size ∧
      byteArrayReadPubkey (x.acct 1).data 48 = x.key 2 ∧
      ∃ delay cap, insReqEff x s c =
        exact 4 s.metas (.words (x.key 1) [(88, ixReq x.ix), (112, c.slot), (96, delay), (120, cap)]) := by
  obtain ⟨_, r, eval⟩ := h
  obtain ⟨_, sat, a, read, b, _, rfl⟩ := request_eval.mp eval
  have receipt := sat _ (.tail _ (.head _))
  refine ⟨receipt.writable rfl, (sat _ (.tail _ (.tail _ (.head _)))).signer rfl, ?_, read.owner, b.unlock, b.limit, ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg UInt64.toNat (receipt.exactSize _ rfl)).symm)
      (UInt64.toNat_ofNat' .. ▸ Nat.mod_le ..)
  · refine congrArg (exact 4 s.metas) ((update_words eval).trans ?_)
    rw [read.value]
    rfl

/-- The receipt after `RequestWithdraw`, read back from the committed bytes. -/
theorem insReq_rec (db : AccountDb) (r : Pubkey) (req slot delay cap : UInt64) (size : 136 ≤ (db r).data.size) :
    InsReceipt.readBytes ((Contract.words r [(88, req), (112, slot), (96, delay), (120, cap)]).apply db r).data =
      { InsReceipt.readBytes (db r).data with
        pending := req, requestSlot := slot, unlock := delay, exitCap := cap } := by
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [InsReceipt.readBytes, Contract.words, Contract.apply,
    InsReceipt.magicOff, InsReceipt.sharesOff, InsReceipt.poolOff, InsReceipt.ownerOff,
    InsReceipt.depositSlotOff, InsReceipt.pendingOff, InsReceipt.unlockOff, InsReceipt.startSlotOff,
    InsReceipt.requestSlotOff, InsReceipt.exitCapOff, InsReceipt.minSharesOff, patch_pk_disjoint,
    patch_u32_disjoint, HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- Op 5: the owner signs for their own receipt, the queue is cleared and `startSlot` reset. -/
theorem ins_cancel_effect {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hOk : insDispatch.ok c pid ms sg ix = true) :
    ∃ r o rest, ms = r :: o :: rest ∧ o.key ∈ sg ∧ (c.acctOrEmpty r.key).owner = pid ∧
      (recOf c r.key).owner = o.key ∧ ∀ a, (insDispatch.run c pid ms sg ix).accts r.key = some a →
        InsReceipt.readBytes a.data =
          { recOf c r.key with pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } := by
  obtain ⟨S, en, eff⟩ :=
    insCancel_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
  have eff := eff.trans (congrArg (fun K : Contract => K.commit ⟨pid, ms, sg⟩ c) (insCancel_eff hPos en))
  obtain ⟨_, wr, sig, own, size, _, _, bound, _⟩ := en
  match ms, S.lenLe, wr, sig, own, size, bound, eff with
  | r :: o :: rest, _, wr, sig, own, size, bound, eff =>
    refine ⟨r, o, rest, rfl, of_decide_eq_true sig, own, bound, fun a ha => ?_⟩
    rw [commit_apply (s := ⟨pid, r :: o :: rest, sg⟩) (k := r.key) wr (eff ▸ ha :)]
    exact insCancel_rec c r.key (size.trans (by decide))

/-- Op 4: the owner signs, only the receipt changes, and it records the request. -/
theorem insRequest_receipt_ni {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 4)
    (hOk : insDispatch.ok c pid ms sg ix = true) :
    ∃ p r o m rest, ms = p :: r :: o :: m :: rest ∧ o.key ∈ sg ∧ (recOf c r.key).owner = o.key ∧
      (∀ k, k ≠ r.key → ∀ a, (insDispatch.run c pid ms sg ix).accts k = some a → a = c.acctOrEmpty k) ∧
      ∀ a, (insDispatch.run c pid ms sg ix).accts r.key = some a →
        (InsReceipt.readBytes a.data).owner = o.key ∧ (InsReceipt.readBytes a.data).pending = ixReq ix ∧
        (InsReceipt.readBytes a.data).requestSlot = c.slot := by
  obtain ⟨S, en, eff⟩ := insRequest_exitStep.ok_exit (fun _ => trivial) hB hPos hOp hOk
  match ms, S.lenLe, en, eff with
  | p :: r :: o :: m :: rest, _, en, eff =>
    obtain ⟨wr, sig, size, bound, delay, cap, model⟩ := insReq_inv en
    have eff := eff.trans (congrArg (fun K : Contract => K.commit ⟨pid, p :: r :: o :: m :: rest, sg⟩ c) model)
    refine ⟨p, r, o, m, rest, rfl, of_decide_eq_true sig, bound, fun k ne a ha => ?_, fun a ha => ?_⟩
    · exact commit_frame (HandlerCpiWriteback.words_apply_other _ _ _ _ ne) (eff ▸ ha :)
    · rw [commit_apply (s := ⟨pid, p :: r :: o :: m :: rest, sg⟩) (k := r.key) wr (eff ▸ ha :)]
      have e := insReq_rec c.acctOrEmpty r.key (ixReq ix) c.slot delay cap size
      exact ⟨(congrArg (·.owner) e).trans bound, congrArg (·.pending) e, congrArg (·.requestSlot) e⟩

end Insurance

end Percolator.Audit
