import Percolator.Audit.ExitStepCorollaries
import Percolator.Insurance.Audit.Insurance
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Vault.Proofs.Vault
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ExitStepQueueInstances

`ExitStepIff … (eff := none)` instances (`percolator-lean#330` B1, queue ops) over the real dispatchers:
Insurance Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), 5 (`CancelWithdraw`) and Vault Op 6
(`CancelWithdrawVault`). Each takes only the distinct-prefix premise, with alias and short-account-list
rejection. Insurance Ops 4 and 5 also refuse every account more than they name. Vault Op 5 is in
`Percolator.Audit.ExitStepVaultRequest`, the cancel then re-request chains are in
`Percolator.Audit.ExitStepQueueChains`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.TxForward
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-! ### 1. Generic glue -/

/-- A non-CPI `ExitStepIff` from the raw dispatcher: success iff `En`, the exact commit on success, and no
    success on an aliased or short prefix. Rollback follows from `commitStep`. -/
theorem exitStep_of_queue {n : Nat} (prog : Ptr → SolanaM Unit) (op : UInt8)
    (Pre En : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct))
    (main : ∀ c pid ms sg ix (_ : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length),
      0 < ix.size → byteArrayRead ix 0 = op →
      let x := Query.inputs c ms sg ix pid (prefixIndex n hLen)
      Pre x ⟨pid, ms, sg⟩ c →
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔ En x ⟨pid, ms, sg⟩ c) ∧
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
        (executeChainTxn c pid prog ms sg ix).accts = Eff x ⟨pid, ms, sg⟩ c))
    (dup : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      n ≤ ms.length → StrictInput.Aliased n ms →
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false)
    (short : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      ms.length < n → Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false) :
    ExitStepIff ⟨prog, defaultCpiHandler⟩ op (fun _ : Fin n => .distinct) Pre En none Eff := by
  have hok : ∀ c pid ms sg ix, ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix =
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) := fun c pid ms sg ix => by
    simp only [ProgramDispatch.ok, ProgramDispatch.exec, serializeTxWithCpi_default]
  have hrun : ∀ c pid ms sg ix, ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix =
      executeChainTxn c pid prog ms sg ix := fun c pid ms sg ix => by
    simp only [ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]
    rfl
  have back : ∀ c pid ms sg ix, Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false →
      (executeChainTxn c pid prog ms sg ix).accts = c.accts := fun c pid ms sg ix h => by
    cases hr : prog ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u t =>
      rw [hr] at h
      cases h
    | err e t => simp only [executeChainTxn, hr]
  have reject : ∀ c pid ms sg ix, Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false →
      ProgramDispatch.ok ⟨prog, defaultCpiHandler⟩ c pid ms sg ix = false ∧
        (ProgramDispatch.run ⟨prog, defaultCpiHandler⟩ c pid ms sg ix).accts = c.accts := fun c pid ms sg ix h =>
    ⟨(hok ..).trans h, (congrArg Chain.accts (hrun ..)).trans (back _ _ _ _ _ h)⟩
  refine ⟨?_, fun c pid ms sg ix hB hPos hOp hDup => ?_,
    fun c pid ms sg ix hB hPos hOp h => reject _ _ _ _ _ (short c pid ms sg ix hB hPos hOp h)⟩
  · intro c pid ms sg ix S hPos hOp idx x s hPre
    have h := main c pid ms sg ix S.toStrict S.lenLe hPos hOp hPre
    simp only [SplPre, and_true, hok, hrun]
    refine ⟨h.1, ?_, fun hN => back _ _ _ _ _ (Bool.eq_false_iff.mpr (mt h.1.mp hN)), fun hE => h.2 (h.1.mpr hE)⟩
    rw [Bool.eq_false_iff]
    exact not_congr h.1
  · obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    exact reject _ _ _ _ _ (dup c pid ms sg ix hB hPos hOp hLen hAl)

theorem of_outcome {K : Contract} {s : Scope} {c : Chain} {ok : Bool} {acc : Pubkey → Option ChainAcct}
    {En : Prop} (h : K.Outcome (fun _ _ => False) s c ok acc)
    (hEn : K.Enabled (fun _ _ => False) s c.acctOrEmpty ↔ En) :
    (ok = true ↔ En) ∧ (ok = true → acc = K.commit s c) :=
  ⟨h.1.trans hEn, fun ht => h.2.trans (by simp only [ht, ↓reduceIte])⟩

/-- Restrict transaction inputs to a handler's account positions. -/
def reIdx {ι κ : Type} (f : ι → κ) (x : Query.Inputs κ) : Query.Inputs ι :=
  ⟨fun i => x.key (f i), fun i => x.acct (f i), fun i => x.writable (f i), fun i => x.signer (f i), x.ix, x.pid, x.rest⟩

/-! ### 3. Insurance queue ops (`InsuranceModule.dispatch`) -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Insurance.Proofs
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)

/-- The compiled insurance program with the classic CPI runtime. -/
def insDispatch : ProgramDispatch := ⟨InsuranceModule.dispatch, defaultCpiHandler⟩

/-- What Op 5 does: `CancelWithdraw` with exactly the accounts that it names. -/
abbrev insCancelEff (x : Query.Inputs (Fin 2)) (s : Scope) (c : Chain) : Contract :=
  exact 2 s.metas (cancel.model x c.slot)

/-- Exact Op 5 guard. -/
def InsCancelEnabled (x : Query.Inputs (Fin 2)) (s : Scope) (_ : Chain) : Prop :=
  s.metas.length = 2 ∧ x.writable 0 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧
    (InsReceipt.readBytes (x.acct 0).data).magic = MAGIC_INS_RECPT ∧ (x.acct 0).lamports ≠ 0 ∧
    (InsReceipt.readBytes (x.acct 0).data).owner = x.key 1 ∧ (InsReceipt.readBytes (x.acct 0).data).pending ≠ 0

theorem insCancel_eval {x : Query.Inputs (Fin 2)} {s : Scope} {c : Chain} (long : 1 ≤ x.ix.size)
    (en : InsCancelEnabled x s c) : ∃ ev, cancel.toUpdateEv.eval x c.slot = .ok (CancelRun.cancelWords c.slot, ev) := by
  obtain ⟨_, wr, sig, own, size, tag, live, mine, asked⟩ := en
  have small : (x.acct 0).data.size < 2 ^ 64 := size ▸ (by decide)
  exact ⟨_, cancel_eval.mpr ⟨long, (cancel_sat small).mpr ⟨wr, sig, own, size, tag, live⟩, mine, asked, rfl⟩⟩

/-- An accepted Op 5 writes the same five words, whatever the receipt held. -/
theorem insCancel_eff {x : Query.Inputs (Fin 2)} {s : Scope} {c : Chain} (long : 1 ≤ x.ix.size)
    (en : InsCancelEnabled x s c) :
    insCancelEff x s c = exact 2 s.metas (.words (x.key 0) (CancelRun.cancelWords c.slot)) :=
  let ⟨_, eval⟩ := insCancel_eval long en
  congrArg (exact 2 s.metas) (update_words eval)

/-- The accounts that Op 4 and Op 5 name are too few or repeated: refused. -/
private theorem insQueue_reject {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {n : Nat} (hB : AgaveTxBounds c ms sg ix)
    (hOp : (byteArrayRead ix 0 = 5 ∧ n = 2) ∨ (byteArrayRead ix 0 = 4 ∧ n = 4))
    (bad : ms.length < n ∨ StrictInput.Aliased n ms) :
    Contract.succeeded (InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = false := by
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err => rfl
  | ok u t =>
    have count : ms.length = n := by
      rcases hOp with ⟨tag, rfl⟩ | ⟨tag, rfl⟩
      · have entry := (dispatch_eq_of_opcode (StrictInput.opcode hB tag (by decide) pid STACK_MEM_HI)).symm.trans run
        change cancelEntry ACC_MEM_LO (serializeTx c ms sg ix pid) = _ at entry
        rw [CancelRun.cancelEntry_eq] at entry
        exact (CheckedDispatch.exactly_ok hB rfl entry).1
      · have entry := (dispatch_eq_of_opcode (StrictInput.opcode hB tag (by decide) pid STACK_MEM_HI)).symm.trans run
        change requestEntry ACC_MEM_LO (serializeTx c ms sg ix pid) = _ at entry
        rw [RequestRun.requestEntry_eq] at entry
        exact (CheckedDispatch.exactly_ok hB rfl entry).1
    rcases bad with short | dup
    · omega
    · have alias : QueueAlias ms ix := by
        rcases hOp with ⟨tag, rfl⟩ | ⟨tag, rfl⟩
        · exact .inl ⟨tag, count, dup⟩
        · exact .inr ⟨tag, count, dup⟩
      have refused := alias_error (pid := pid) hB alias STACK_MEM_HI
      cases run.symm.trans refused

/-- **Insurance Op 5** `CancelWithdraw`. -/
theorem insCancel_exitStep :
    ExitStepIff insDispatch 5 (fun _ : Fin 2 => .distinct) (fun _ _ _ => True) InsCancelEnabled none
      (fun x s c => (insCancelEff x s c).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen long hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => insQueue_reject hB (.inl ⟨hOp, rfl⟩) (.inr hAl))
    (fun c pid ms sg ix hB hPos hOp short => insQueue_reject hB (.inl ⟨hOp, rfl⟩) (.inl short))
  intro x _
  have out := Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (cancel_record S hLen hOp (sp := STACK_MEM_HI) (S.room (by decide)) (by decide)).valid
  refine of_outcome out (exact_enabled.trans
    ⟨fun ⟨two, on⟩ => ⟨two, ?_⟩, fun en => ⟨en.1, (update_enabled CancelRun.cancel_safe).mpr ?_⟩⟩)
  · obtain ⟨r, eval⟩ := (update_enabled CancelRun.cancel_safe).mp on
    obtain ⟨_, sat, mine, asked, _⟩ := cancel_eval.mp eval
    have small : (x.acct 0).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ms[0] (List.getElem_mem _))
    obtain ⟨wr, sig, own, size, tag, live⟩ := (cancel_sat small).mp sat
    exact ⟨wr, sig, own, size, tag, live, mine, asked⟩
  · obtain ⟨_, eval⟩ := insCancel_eval (x := x) long en
    exact ⟨_, eval⟩

private def closePos : ClosePos → Fin 2 | .receipt => 0 | .owner => 1

/-- Exact Op 3 guard. -/
def InsCloseEnabled (x : Query.Inputs (Fin 2)) (c : Chain) : Prop :=
  1 ≤ x.ix.size ∧ (x.acct 1).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64 ∧ x.key 0 ≠ x.key 1 ∧
    x.writable 0 = true ∧ x.writable 1 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧ (recOf c (x.key 0)).magic = MAGIC_INS_RECPT ∧
    (recOf c (x.key 0)).owner = x.key 1 ∧ (recOf c (x.key 0)).shares = 0

/-- **Insurance Op 3** `CloseReceipt`. -/
theorem insClose_exitStep :
    ExitStepIff insDispatch 3 (fun _ : Fin 2 => .distinct) (fun _ _ _ => True) (fun x _ c => InsCloseEnabled x c) none
      (fun x s c => (closeAction.model (reIdx closePos x) 0).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · match ms, hLen, S with
    | r :: o :: rest, hLen, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, false, false⟩
      have hIn : reIdx closePos x = closeInput c pid r.key o.key sg ix q := by
        have h : closeIndex q = fun i => prefixIndex 2 hLen (closePos i) := funext fun i => by
            cases i
            all_goals rfl
        unfold closeInput
        rw [h]
        rfl
      have out := close_refines (receipt := r.key) (owner := o.key) (q := q) S hOp
      rw [hIn]
      refine of_outcome out ((close_enabled S).trans ?_)
      exact ⟨fun ⟨a, b, d, e, f, g, h⟩ => ⟨a, b, d, e, f, decide_eq_true g, h⟩,
        fun ⟨a, b, d, e, f, g, h⟩ => ⟨a, b, d, e, f, of_decide_eq_true g, h⟩⟩
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCloseReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCloseReceipt
    exact succeeded_false_of_parse (parseStrict2_alias hB hLen hAl _)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCloseReceipt ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCloseReceipt
    exact succeeded_false_of_parse (parseStrict2_short hB short _ rfl)

/-- What Op 4 does: `RequestWithdraw` with exactly the accounts that it names. -/
abbrev insReqEff (x : Query.Inputs (Fin 4)) (s : Scope) (c : Chain) : Contract :=
  exact 4 s.metas (request.model x c.slot)

/-- Exact Op 4 guard: exactly four accounts, and the handler's own checks and arithmetic accept. -/
def InsRequestEnabled (x : Query.Inputs (Fin 4)) (s : Scope) (c : Chain) : Prop :=
  s.metas.length = 4 ∧ ∃ r, request.toUpdateEv.eval x c.slot = .ok r

/-- **Insurance Op 4** `RequestWithdraw`. -/
theorem insRequest_exitStep :
    ExitStepIff insDispatch 4 (fun _ : Fin 4 => .distinct) (fun _ _ _ => True) InsRequestEnabled none
      (fun x s c => (insReqEff x s c).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => insQueue_reject hB (.inr ⟨hOp, rfl⟩) (.inr hAl))
    (fun c pid ms sg ix hB hPos hOp short => insQueue_reject hB (.inr ⟨hOp, rfl⟩) (.inl short))
  intro x _
  have out := Contract.refines (prog := InsuranceModule.dispatch) (ix := ix)
    (request_record S hLen hOp (sp := STACK_MEM_HI) (S.room (by decide)) (by decide)).valid
  exact of_outcome out (exact_enabled.trans (and_congr_right fun _ => update_enabled RequestRun.request_safe))

end Insurance

/-! ### 4. Vault queue ops (`PercolatorVault.dispatch`) -/

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs

/-- The compiled vault program with the classic CPI runtime. -/
def pvDispatch : ProgramDispatch := ⟨PercolatorVault.dispatch, defaultCpiHandler⟩

def pvCanPos : CancelPos → Fin 3 | .vault => 0 | .receipt => 1 | .owner => 2

/-- Exact Op 6 guard. -/
def PvCancelEnabled (x : Query.Inputs (Fin 3)) (c : Chain) : Prop :=
  ∃ fs, PercolatorVault.cancelAction.eval (reIdx pvCanPos x) c.slot = .ok fs

/-- **Vault Op 6** `CancelWithdrawVault`. -/
theorem pvCancel_exitStep : ExitStepIff pvDispatch 6 (fun _ : Fin 3 => .distinct) (fun _ _ _ => True)
      (fun x _ c => PvCancelEnabled x c) none
      (fun x s c => (PercolatorVault.cancelAction.model (reIdx pvCanPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_) (fun c pid ms sg ix hB hPos hOp short => ?_)
  · intro x _
    let index : CancelPos → Fin ms.length := fun i => prefixIndex 3 hLen (pvCanPos i)
    have op := StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI
    have route : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
        PercolatorVault.cancelAction.run PercolatorVault.getClockSlot (Query.slotCursor S.slots index)
          S.slots.sPre := by
      refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op).trans ?_
      change handleCancelWithdrawVault ACC_MEM_LO S.slots.sPre = _
      unfold handleCancelWithdrawVault
      rw [bind_ok (TxForward.fwd_parseStrict3 S.slots PErr.aliasedAccounts hLen (fun j hj => S.full j hj)).run]
      dsimp only
      exact congrArg (fun cur => PercolatorVault.cancelAction.run PercolatorVault.getClockSlot cur S.slots.sPre) (by
        congr 1
        funext i
        cases i
        all_goals rfl)
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
    have ver := Query.Update2.verifySlots PercolatorVault.cancelAction cancelWithdrawVault_safe
      cancelWithdrawVault_bounded S.slots index (fun i => S.full _ (pvCanPos i).isLt) STACK_MEM_HI c.slot
      ck.1 route
    exact of_outcome (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)
      (PercolatorVault.cancelAction.enabled cancelWithdrawVault_safe index c.slot)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    unfold handleCancelWithdrawVault
    exact succeeded_false_of_parse (parseStrict3_alias hB hLen hAl _)
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    unfold handleCancelWithdrawVault
    exact succeeded_false_of_parse (parseStrict3_short hB short _ rfl)

end Vault

end Percolator.Audit
