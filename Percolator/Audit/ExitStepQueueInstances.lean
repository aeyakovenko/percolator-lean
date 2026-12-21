import Percolator.Audit.ExitStepProofs
import Percolator.Insurance.Audit.Insurance
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Vault.Proofs.Vault
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ExitStepQueueInstances

`ExitStepIff … (eff := none)` instances (`percolator-lean#330` B1, queue ops) over the real dispatchers:
Insurance Ops 3 (`CloseReceipt`), 4 (`RequestWithdraw`), 5 (`CancelWithdraw`) and Vault Ops 5
(`RequestWithdrawVault`), 6 (`CancelWithdrawVault`). Each takes only the distinct-prefix premise, with alias
rejection, followed by the cancel then re-request `composeLiveness` chains.

Vault Op 5 carries `Pre := flat portfolio` (no active leg). Its handler scans the trailing market accounts
before the queue update, and `Query.Inputs` cannot describe that scan for an open portfolio.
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
    success on an aliased prefix. Rollback follows from `commitStep`. -/
theorem exitStep_of_queue {n : Nat} (prog : Ptr → SolanaM Unit) (op : UInt8)
    (Pre En : Query.Inputs (Fin n) → Chain → Prop)
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct))
    (main : ∀ c pid ms sg ix (_ : StrictInput.Prefix n c ms sg ix pid) (hLen : n ≤ ms.length),
      0 < ix.size → byteArrayRead ix 0 = op →
      let x := Query.inputs c ms sg ix pid (prefixIndex n hLen)
      Pre x c →
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔ En x c) ∧
      (Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
        (executeChainTxn c pid prog ms sg ix).accts = Eff x ⟨pid, ms, sg⟩ c))
    (dup : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op →
      n ≤ ms.length → StrictInput.Aliased n ms →
      Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false) :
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
  refine ⟨?_, fun c pid ms sg ix hB hPos hOp hDup => ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s hPre
    have h := main c pid ms sg ix S.toStrict S.lenLe hPos hOp hPre
    simp only [SplPre, and_true, hok, hrun]
    refine ⟨h.1, ?_, fun hN => back _ _ _ _ _ (Bool.eq_false_iff.mpr (mt h.1.mp hN)), fun hE => h.2 (h.1.mpr hE)⟩
    rw [Bool.eq_false_iff]
    exact not_congr h.1
  · obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    have h := dup c pid ms sg ix hB hPos hOp hLen hAl
    exact ⟨(hok ..).trans h, (congrArg Chain.accts (hrun ..)).trans (back _ _ _ _ _ h)⟩

private theorem of_outcome {K : Contract} {s : Scope} {c : Chain} {ok : Bool} {acc : Pubkey → Option ChainAcct}
    {En : Prop} (h : K.Outcome (fun _ _ => False) s c ok acc)
    (hEn : K.Enabled (fun _ _ => False) s c.acctOrEmpty ↔ En) :
    (ok = true ↔ En) ∧ (ok = true → acc = K.commit s c) :=
  ⟨h.1.trans hEn, fun ht => h.2.trans (by simp only [ht, ↓reduceIte])⟩

/-- Non-duplicate markers on the first `n` serialized accounts rule out a repeated prefix key. -/
private theorem not_aliased_of_markers {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : n ≤ ms.length)
    (h : ∀ k < n, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) =
      ABI.nonDupMarker) : ¬ StrictInput.Aliased n ms := by
  intro hAl
  apply hAl
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hSpecs : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.length_map, List.length_take] at hi hj
  have nd (k : Nat) (hk : k < n) : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false :=
    nonDup_of_marker_on_validInput hv (k := k) (by omega) (h k hk)
  rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
  exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
    (Nat.ne_of_lt hlt) (nd i (by omega)) (nd j (by omega))

/-- Peel one passed `requireNonDup` off a successful parse. -/
private theorem take_marker {α : Type} {p : AccountView} {e : UInt64} {f : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (AccountView.requireNonDup p e >>= f) s = .ok r t) : s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨_, _, h0, h⟩ := (bind_ok_iff ..).mp h
  have m := (AccountView.requireNonDup_ok_iff _ e s _).mp h0
  exact ⟨m.1, m.2 ▸ h⟩

private theorem parseStrict2_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 2 ≤ ms.length) (hAl : StrictInput.Aliased 2 ms)
    (e : UInt64) : ∀ r t, Input.parseStrict2 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict2 at h
  rw [bind_ok (hv.parse2_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | k + 2, hk => absurd hk (by omega)) hAl

private theorem parseStrict3_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 3 ≤ ms.length) (hAl : StrictInput.Aliased 3 ms)
    (e : UInt64) : ∀ r t, Input.parseStrict3 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict3 at h
  rw [bind_ok (hv.parse3_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  obtain ⟨m2, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | k + 3, hk => absurd hk (by omega)) hAl

private theorem parseStrict4_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 4 ≤ ms.length) (hAl : StrictInput.Aliased 4 ms)
    (e : UInt64) : ∀ r t, Input.parseStrict4 ACC_MEM_LO e (serializeTx c ms sg ix pid) ≠ .ok r t := by
  intro r t h
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  unfold Input.parseStrict4 at h
  rw [bind_ok (hv.parse4_valid ((txAccSpecs_length c ms sg).symm ▸ hLen))] at h
  obtain ⟨m0, h⟩ := take_marker h
  obtain ⟨m1, h⟩ := take_marker h
  obtain ⟨m2, h⟩ := take_marker h
  obtain ⟨m3, h⟩ := take_marker h
  exact not_aliased_of_markers hB hLen (fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | k + 4, hk => absurd hk (by omega)) hAl

private theorem succeeded_false_of_parse {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState}
    (h : ∀ r t, m s ≠ .ok r t) : Contract.succeeded ((m >>= f) s) = false := by
  cases hm : m s with
  | ok r t => exact absurd hm (h r t)
  | err e t =>
    simp only [Bind.bind, SolanaM.bind, hm]
    rfl

/-- Restrict transaction inputs to a handler's account positions. -/
def reIdx {ι κ : Type} (f : ι → κ) (x : Query.Inputs κ) : Query.Inputs ι :=
  ⟨fun i => x.key (f i), fun i => x.acct (f i), fun i => x.writable (f i), fun i => x.signer (f i), x.ix, x.pid⟩

/-! ### 2. Composition of two instances (`B1.queue-chain`) -/

/-- Two instance transactions that are known to succeed compose by `ExitStepIff.toStage`: each commits its
    instance's exact effect, and `Post` holds of the final chain. -/
theorem exitStep_compose {P : ProgramDispatch} (hCpi : P.cpiHandler = defaultCpiHandler) {n m : Nat}
    {op₁ op₂ : UInt8} {Pre₁ En₁ : Query.Inputs (Fin n) → Chain → Prop}
    {Pre₂ En₂ : Query.Inputs (Fin m) → Chain → Prop}
    {Eff₁ : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    {Eff₂ : Query.Inputs (Fin m) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h₁ : ExitStepIff P op₁ (fun _ : Fin n => .distinct) Pre₁ En₁ none Eff₁)
    (h₂ : ExitStepIff P op₂ (fun _ : Fin m => .distinct) Pre₂ En₂ none Eff₂)
    {c : Chain} {pid : Pubkey} {sg : List Pubkey} {ms₁ ms₂ : List TxAccMeta} {ix₁ ix₂ : ByteArray}
    {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k) {t₁ t₂ : SvmState}
    (S₁ : PrefixWithDup n (fun _ => .distinct) c ms₁ sg ix₁ pid)
    (S₂ : PrefixWithDup m (fun _ => .distinct) (commitTx c ms₁ sg t₁) ms₂ sg ix₂ pid)
    (tag₁ : 0 < ix₁.size ∧ byteArrayRead ix₁ 0 = op₁) (tag₂ : 0 < ix₂.size ∧ byteArrayRead ix₂ 0 = op₂)
    (pre₁ : Pre₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe)) c)
    (pre₂ : Pre₂ (Query.inputs (commitTx c ms₁ sg t₁) ms₂ sg ix₂ pid (prefixIndex m S₂.lenLe)) (commitTx c ms₁ sg t₁))
    (run₁ : P.entrypoint ACC_MEM_LO (serializeTx c ms₁ sg ix₁ pid) = .ok () t₁)
    (run₂ : P.entrypoint ACC_MEM_LO (serializeTx (commitTx c ms₁ sg t₁) ms₂ sg ix₂ pid) = .ok () t₂)
    {Post : Chain → Prop} (post : Post (commitTx (commitTx c ms₁ sg t₁) ms₂ sg t₂)) :
    LivenessStage (DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowed) (· = c) Post
      (fun c₀ c₂ => ∃ c₁, c₁ = commitTx c ms₁ sg t₁ ∧
        c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe)) ⟨pid, ms₁, sg⟩ c₀ ∧
        c₂.accts = Eff₂ (Query.inputs (commitTx c ms₁ sg t₁) ms₂ sg ix₂ pid (prefixIndex m S₂.lenLe))
          ⟨pid, ms₂, sg⟩ c₁) := by
  have exec : ∀ c ms ix, P.exec c pid ms sg ix = P.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid) :=
    fun c ms ix => by simp only [ProgramDispatch.exec, hCpi, serializeTxWithCpi_default]
  have ok : ∀ {c ms ix t}, P.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t →
      P.ok c pid ms sg ix = true := fun {c ms ix t} h => by
    simp only [ProgramDispatch.ok, exec, h]
    rfl
  have en₁ := (h₁.1 c pid ms₁ sg ix₁ S₁ tag₁.1 tag₁.2 pre₁).1.mp (ok run₁)
  have en₂ := (h₂.1 _ pid ms₂ sg ix₂ S₂ tag₂.1 tag₂.2 pre₂).1.mp (ok run₂)
  have first := h₁.toStage (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowed)
    (Start := (· = c)) (Post := (· = commitTx c ms₁ sg t₁))
    (Rel := fun c₀ c₁ => c₁.accts = Eff₁ (Query.inputs c ms₁ sg ix₁ pid (prefixIndex n S₁.lenLe))
      ⟨pid, ms₁, sg⟩ c₀) (fun _ => ms₁) (fun _ => sg) (fun _ => ix₁) (fun _ _ => hSign)
    (fun _ e => by
      subst e
      exact ⟨S₁, tag₁.1, tag₁.2, pre₁, en₁⟩)
    (fun _ _ _ e hA h => by
      obtain ⟨_, hex, hc⟩ := h
      subst e
      rw [exec, run₁] at hex
      cases hex
      exact ⟨hc, hA⟩)
  have second := h₂.toStage (isOffCurve := isOffCurve) (isProgPda := isProgPda) (allowedSigners := allowed)
    (Start := (· = commitTx c ms₁ sg t₁)) (Post := Post)
    (Rel := fun c₁ c₂ => c₂.accts = Eff₂ (Query.inputs (commitTx c ms₁ sg t₁) ms₂ sg ix₂ pid
      (prefixIndex m S₂.lenLe)) ⟨pid, ms₂, sg⟩ c₁) (fun _ => ms₂) (fun _ => sg) (fun _ => ix₂) (fun _ _ => hSign)
    (fun _ e => by
      subst e
      exact ⟨S₂, tag₂.1, tag₂.2, pre₂, en₂⟩)
    (fun _ _ _ e hA h => by
      obtain ⟨_, hex, hc⟩ := h
      subst e
      rw [exec, run₂] at hex
      cases hex
      exact ⟨hc ▸ post, hA⟩)
  exact composeLiveness first second fun _ _ _ _ h₁ _ r₁ r₂ => ⟨_, h₁, r₁, r₂⟩

/-! ### 3. Insurance queue ops (`InsuranceModule.dispatch`) -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.TypedCertifiedInsuranceModule (dispatch_eq_of_opcode)

/-- The compiled insurance program with the classic CPI runtime. -/
def insDispatch : ProgramDispatch := ⟨InsuranceModule.dispatch, defaultCpiHandler⟩

/-- Exact Op 5 guard. -/
def InsCancelEnabled (x : Query.Inputs (Fin 2)) (c : Chain) : Prop :=
  x.writable 0 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧ (recOf c (x.key 0)).magic = MAGIC_INS_RECPT ∧
    (recOf c (x.key 0)).owner = x.key 1

/-- **Insurance Op 5** `CancelWithdraw`. -/
theorem insCancel_exitStep :
    ExitStepIff insDispatch 5 (fun _ : Fin 2 => .distinct) (fun _ _ => True) InsCancelEnabled none
      (fun x s c => (cancelContract c (x.key 0) (x.key 1)).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
  · match ms, hLen, S with
    | r :: o :: rest, _, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, false, false⟩
      have out := cancel_refines (receipt := r.key) (owner := o.key) (q := q) S hOp
      refine of_outcome (K := cancelContract c r.key o.key) out
        ((cancel_enabled (receipt := r.key) (owner := o.key) (q := q)).trans ?_)
      exact ⟨fun h => ⟨h.1, decide_eq_true h.2.1, h.2.2⟩, fun h => ⟨h.1, of_decide_eq_true h.2.1, h.2.2⟩⟩
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCancelWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleCancelWithdraw RecordAction.runEntry
    exact succeeded_false_of_parse (parseStrict2_alias hB hLen hAl _)

private def closePos : ClosePos → Fin 2 | .receipt => 0 | .owner => 1

/-- Exact Op 3 guard. -/
def InsCloseEnabled (x : Query.Inputs (Fin 2)) (c : Chain) : Prop :=
  1 ≤ x.ix.size ∧ (x.acct 1).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64 ∧ x.key 0 ≠ x.key 1 ∧
    x.writable 0 = true ∧ x.writable 1 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
    (x.acct 0).data.size = InsReceipt.size.toNat ∧ (recOf c (x.key 0)).magic = MAGIC_INS_RECPT ∧
    (recOf c (x.key 0)).owner = x.key 1 ∧ (recOf c (x.key 0)).shares = 0

/-- **Insurance Op 3** `CloseReceipt`. -/
theorem insClose_exitStep :
    ExitStepIff insDispatch 3 (fun _ : Fin 2 => .distinct) (fun _ _ => True) InsCloseEnabled none
      (fun x s c => (closeAction.model (reIdx closePos x) 0).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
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

private def insReqPos : Percolator.InsuranceModule.Pos → Fin 4 | .pool => 0 | .receipt => 1 | .owner => 2 | .mkt => 3

/-- Op 4's query at the pool's own kind. -/
abbrev insReqAction (x : Query.Inputs (Fin 4)) (c : Chain) := requestAction (poolOf c (x.key 0)).kind

/-- Exact Op 4 guard: the handler's own query and arithmetic accept. -/
def InsRequestEnabled (x : Query.Inputs (Fin 4)) (c : Chain) : Prop :=
  ∃ fs, (insReqAction x c).eval (reIdx insReqPos x) c.slot = .ok fs

private theorem insReq_input (c : Chain) (pid : Pubkey) (p r o m : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (h4 : 4 ≤ (p :: r :: o :: m :: rest).length) :
    reIdx insReqPos (Query.inputs c (p :: r :: o :: m :: rest) sg ix pid (prefixIndex 4 h4)) =
      requestInput c pid p.key r.key o.key m.key sg ix
        ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩ := by
  have h : requestIndex ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩ =
      fun i => prefixIndex 4 h4 (insReqPos i) := funext fun i => by
    cases i
    all_goals rfl
  unfold requestInput
  rw [h]
  rfl

/-- **Insurance Op 4** `RequestWithdraw`. -/
theorem insRequest_exitStep :
    ExitStepIff insDispatch 4 (fun _ : Fin 4 => .distinct) (fun _ _ => True) InsRequestEnabled none
      (fun x s c => ((insReqAction x c).model (reIdx insReqPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen _ hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
  · match ms, hLen, S with
    | p :: r :: o :: m :: rest, hLen, S =>
      intro x _
      let q : QueueShape := ⟨r.isWritable, o.isWritable, rest, p.isWritable, m.isWritable⟩
      have hIn : reIdx insReqPos x = requestInput c pid p.key r.key o.key m.key sg ix q :=
        insReq_input c pid p r o m rest sg ix hLen
      have out := request_refines (pool := p.key) (receipt := r.key) (owner := o.key) (mkt := m.key) (q := q) S hOp
      unfold InsRequestEnabled
      rw [hIn]
      refine of_outcome out ?_
      exact Query.Update.enabled (requestAction (poolOf c p.key).kind) (request_layout _) (c := c)
        (ms := requestMetas p.key r.key o.key m.key q) (sg := sg) (ix := ix) (pid := pid) (requestIndex q) c.slot
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
    have hPeek : ∃ k, peekPoolKind ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok k (serializeTx c ms sg ix pid) := by
      unfold peekPoolKind
      rw [bind_ok hv.parseIxOnly_valid]
      dsimp only
      rw [bind_ok (TxForward.fwd_dataLen ..).run]
      split
      all_goals exact ⟨_, rfl⟩
    obtain ⟨k, hK⟩ := hPeek
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdraw ACC_MEM_LO (serializeTx c ms sg ix pid) from dispatch_eq_of_opcode op]
    unfold handleRequestWithdraw
    rw [bind_ok hK]
    unfold handleRequestWithdrawK
    exact succeeded_false_of_parse (parseStrict4_alias hB hLen hAl _)

/-- **Insurance cancel then re-request** (`B1.queue-chain`): Op 5 then Op 4 in the same slot. The final receipt
    queues the new shares at the newly priced exit cap. -/
theorem insCancelRequeue_compose {P : AgavePolicy} {pid receipt owner pool mkt : Pubkey} {c : Chain}
    {sg : List Pubkey} {ix ix₁ : ByteArray} {q flags : QueueShape} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (S₁ : LocalTxSetup c (cancelMetas receipt owner flags) sg ix₁ pid)
    (S₂ : LocalTxSetup c (requestMetas pool receipt owner mkt q) sg ix pid)
    (fc : Funded c (cancelMetas receipt owner flags)) (fr : Funded c (requestMetas pool receipt owner mkt q))
    (signed : P.Signed sg) (auth : owner ∈ sg) (tag₁ : byteArrayRead ix₁ 0 = 5) (nonempty : 0 < ix₁.size)
    (R : RequestReady c pid pool receipt owner mkt ix) (wc : flags.receipt = true) (wr : q.receipt = true) :
    LivenessStage (DslChainStep pid insDispatch.entrypoint insDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => recOf c₂ receipt = requested c pool mkt ix { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (fun c₀ c₂ => ∃ c₁,
        c₁.accts = (cancelContract c₀ receipt owner).commit ⟨pid, cancelMetas receipt owner flags, sg⟩ c₀ ∧
        c₂.accts = (requestContract c₁ pid pool receipt owner mkt sg ix q).commit
          ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁) := by
  obtain ⟨t₁, t₂, p₁, S₂', _, _, p₂, final⟩ :=
    ins_buf_cancel_and_rerequest_exists (P := P) S₁ S₂ fc fr signed auth tag₁ R wc wr
  have h := exitStep_compose (P := insDispatch) rfl insCancel_exitStep insRequest_exitStep hSign
    (isProgPda := isProgPda) (PrefixWithDup.ofStrict (.ofLocal _ S₁) (by simp [cancelMetas]))
    (PrefixWithDup.ofStrict (.ofLocal _ S₂') (by simp [requestMetas])) ⟨nonempty, tag₁⟩
    ⟨Nat.lt_of_lt_of_le (by decide) R.len, R.tag⟩ trivial trivial p₁.run p₂.run
    (Post := fun c₂ => recOf c₂ receipt = requested c pool mkt ix { recOf c receipt with
      pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot }) final
  refine h.conseq (fun _ e => e) (fun _ _ _ hp _ => hp) fun c₀ _ e _ ⟨c₁, h₁, r₁, r₂⟩ => ?_
  subst e h₁
  refine ⟨_, r₁, r₂.trans ?_⟩
  have hIn := insReq_input (commitTx c₀ (cancelMetas receipt owner flags) sg t₁) pid ⟨pool, q.pool⟩
    ⟨receipt, q.receipt⟩ ⟨owner, q.owner⟩ ⟨mkt, q.market⟩ q.extra sg ix (Nat.le_add_left 4 _)
  let c₁ := commitTx c₀ (cancelMetas receipt owner flags) sg t₁
  exact congrArg (fun y => ((requestAction (poolOf c₁ pool).kind).model y c₁.slot).commit
    ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁) hIn

end Insurance

/-! ### 4. Vault queue ops (`PercolatorVault.dispatch`) -/

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs

/-- The compiled vault program with the classic CPI runtime. -/
def pvDispatch : ProgramDispatch := ⟨PercolatorVault.dispatch, defaultCpiHandler⟩

private def pvCanPos : CancelPos → Fin 3 | .vault => 0 | .receipt => 1 | .owner => 2

/-- Exact Op 6 guard. -/
def PvCancelEnabled (x : Query.Inputs (Fin 3)) (c : Chain) : Prop :=
  ∃ fs, PercolatorVault.cancelAction.eval (reIdx pvCanPos x) c.slot = .ok fs

/-- **Vault Op 6** `CancelWithdrawVault`. -/
theorem pvCancel_exitStep : ExitStepIff pvDispatch 6 (fun _ : Fin 3 => .distinct) (fun _ _ => True) PvCancelEnabled none
      (fun x s c => (PercolatorVault.cancelAction.model (reIdx pvCanPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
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

private def pvReqPos : RequestPos → Fin 5 | .vault => 0 | .receipt => 1 | .owner => 2 | .vaultPfl => 3 | .percProg => 4

/-- No leg of the vault portfolio (slot 3) is active. -/
def PvFlat (x : Query.Inputs (Fin 5)) (_ : Chain) : Prop :=
  ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (x.acct 3).data (legActive i).toNat = 0

/-- Exact Op 5 guard on a flat portfolio. -/
def PvRequestEnabled (x : Query.Inputs (Fin 5)) (c : Chain) : Prop :=
  ∃ fs, PercolatorVault.requestAction.eval (reIdx pvReqPos x) c.slot = .ok fs

/-- The clock-and-NAV prefix of Op 5 succeeds on a flat, pinned portfolio. -/
private theorem flat_clock {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {vault pfl perc : Pubkey}
    (kv : S.slots.key ⟨0, by omega⟩ = vault) (kp : S.slots.key ⟨3, by omega⟩ = pfl)
    (kq : S.slots.key ⟨4, by omega⟩ = perc) (N : Pinned vault pfl perc c)
    (vfit : PvVault.size.toNat ≤ (c.acctOrEmpty vault).data.size) (idle : ∀ i : Fin MAX_LEGS.toNat,
      byteArrayRead (S.slots.acct ⟨3, by omega⟩).data (legActive i).toNat = 0) :
    TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre fun r _ => r = c.slot := by
  have f (i : Nat) (h : i < 5) := S.facts i (by omega) h
  have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
    change STACK_MEM_HI.toNat % 8 = 0
    decide)
  have room64 := S.room (by decide : 264 ≤ STACK_MEM_HI.toNat)
  unfold requestClock
  show TxExecution _ _ _ _
  svm_fwd_step using [ck.1]
  have hmem := ck.1.mem
  simp only [← TypedEwmaAndOcoSpecs.ite_bind_solana]
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_mktStart_of S.slots (i := 4) (by omega) (f 4 (by decide)) hmem
    (UInt64.ofNat ms.length - 5)]
  refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
  have acc5 := hmem.trans_same fS
  have size : (S.slots.acct ⟨3, by omega⟩).data.size = PflOff.size.toNat := by
    have e : S.slots.acct ⟨3, by omega⟩ = c.acctOrEmpty pfl := kp ▸ rfl
    rw [e]
    exact N.size
  have fresh := fresh_of_idle_on S.slots (ip := 3) (by omega) (f 3 (by decide)) size idle 2
    (if (UInt64.ofNat ms.length - 5) > 0 then S.slots.slotPtr 5 else 0) (AccountView.keyPtr (S.slots.slotPtr 4))
    (UInt64.ofNat ms.length - 5)
  have navFit : (equity (pflOf c pfl)).toNat + (0 : UInt64).toNat < 2 ^ 64 := UInt64.toNat_lt _
  show TxExecution _ _ _ _
  svm_fwd_step using [fwd_nav_on S.slots (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega)
    (f 0 (by decide)) (f 3 (by decide)) (f 4 (by decide)) (fun _ => rfl) kv kp kq N vfit fresh navFit
    acc5 top ctx room5]
  exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩

/-- A successful run of Op 5's query update has executed the clock prefix at the chain slot. -/
private theorem clock_of_run {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : StrictInput.Prefix 5 c ms sg ix pid) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots fun i => prefixIndex 5 h5 (pvReqPos i)) S.slots.sPre = .ok u t) :
    ∃ wClk, TxExecState (fun _ => False)
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre c.slot wClk := by
  let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 h5 (pvReqPos i)
  unfold Query.Update2.run at h
  obtain ⟨_, wReq, hReq, h⟩ := (bind_ok_iff ..).mp h
  have len : 9 ≤ ix.size ∧ wReq = S.slots.sPre := by
    simp only [SolanaM.require] at hReq
    split at hReq
    · rename_i hG
      obtain ⟨_, hW⟩ := SvmStep.ok.inj hReq
      have lt : ix.size < 2 ^ 64 := by
        have := S.bounds.2.2
        omega
      simp only [ge_iff_le, UInt64.le_iff_toNat_le, Query.slotCursor, TxBuilderAuto.ixSlice,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt] at hG
      exact ⟨of_decide_eq_true hG, hW.symm⟩
    · cases hReq
  obtain ⟨len, rfl⟩ := len
  obtain ⟨_, _, hQ, h⟩ := (bind_ok_iff ..).mp h
  have dec := Query.decodeSlots S.slots index (fun i => S.full _ (pvReqPos i).isLt)
    (MemStackOr.refl S.slots.sPre _) len
  have run := PercolatorVault.requestAction.read.valid dec
    (requestWithdrawVault_bounded (Query.inputs c ms sg ix pid index) len)
  rw [run] at hQ
  cases hE : PercolatorVault.requestAction.read.eval (Query.inputs c ms sg ix pid index) with
  | error e => simp [hE, Query.result] at hQ
  | ok a =>
    simp only [hE, Query.result, SvmStep.ok.injEq] at hQ
    obtain ⟨_, rfl⟩ := hQ
    obtain ⟨slot, wClk, hClk, _⟩ := (bind_ok_iff ..).mp h
    have ck := (fwd_clock_of PercolatorVault.getClockSlot) S.slots.sPre (S.room (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
    have mkt := fwd_mktStart_of S.slots (i := 4) (by omega) (S.facts 4 (by omega) (by decide)) ck.1.mem
      (UInt64.ofNat ms.length - 5)
    have room : 320 ≤ STACK_MEM_HI.toNat := (S.room (k := 320) (by decide)).1
    obtain ⟨_, time⟩ := requestClock_step_ok rfl room ck.1 ck.2 mkt hClk
    exact ⟨_, time⟩

private theorem take_pv_marker {α : Type} {p : AccountView} {f : Unit → SolanaM α} {s t : SvmState} {r : α}
    (h : (PercolatorVault.requireNonDup p >>= f) s = .ok r t) : s.mem p = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨_, _, h0, h⟩ := (bind_ok_iff ..).mp h
  unfold PercolatorVault.requireNonDup at h0
  obtain ⟨b, _, hl, hr⟩ := (bind_ok_iff ..).mp h0
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hl
  simp only [SolanaM.require] at hr
  split at hr
  · rename_i hm
    exact ⟨beq_iff_eq.mp hm, (SvmStep.ok.inj hr).2 ▸ h⟩
  · cases hr

/-- A successful Op 5 has checked the marker of each of its five accounts. -/
private theorem request_markers {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (h5 : 5 ≤ ms.length) {t : SvmState} {u : Unit}
    (h : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok u t) :
    ∀ k < 5, (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker := by
  let b := canonical hB pid
  change handleRequestWithdrawVault ACC_MEM_LO b.sPre = .ok u t at h
  unfold handleRequestWithdrawVault at h
  rw [bind_ok (TxBuilderAuto.parseIxOnly_ok b)] at h
  dsimp only at h
  obtain ⟨_, _, hReq, h⟩ := (bind_ok_iff ..).mp h
  simp only [SolanaM.require] at hReq
  split at hReq
  rotate_left
  · cases hReq
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hReq
  rw [bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega)),
    bind_ok (b.nextCursor_at (by omega)), bind_ok (b.nextCursor_at (by omega))] at h
  obtain ⟨m0, h⟩ := take_pv_marker h
  obtain ⟨m1, h⟩ := take_pv_marker h
  obtain ⟨m2, h⟩ := take_pv_marker h
  obtain ⟨m3, h⟩ := take_pv_marker h
  obtain ⟨m4, h⟩ := take_pv_marker h
  exact fun
    | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | k + 5, hk => absurd hk (by omega)

/-- **Vault Op 5** `RequestWithdrawVault`, on a flat portfolio. -/
theorem pvRequest_exitStep : ExitStepIff pvDispatch 5 (fun _ : Fin 5 => .distinct) PvFlat PvRequestEnabled none
      (fun x s c => (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit s c) := by
  refine exitStep_of_queue _ _ _ _ _ (fun c pid ms sg ix S hLen hPos hOp => ?_)
    (fun c pid ms sg ix hB hPos hOp hLen hAl => ?_)
  · intro x hFlat
    let index : RequestPos → Fin ms.length := fun i => prefixIndex 5 hLen (pvReqPos i)
    let run := PercolatorVault.requestAction.run
      (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      (Query.slotCursor S.slots index)
    have op := StrictInput.opcode S.bounds hOp (by decide) pid STACK_MEM_HI
    have msNat : (UInt64.ofNat ms.length).toNat = ms.length := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt S.bounds.1 (by decide))]
    have route : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre = run S.slots.sPre := by
      refine (TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op).trans ?_
      change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = _
      unfold handleRequestWithdrawVault
      rw [bind_ok (TxBuilderAuto.parseIxOnly_ok S.slots)]
      dsimp only
      have req : (SolanaM.require (decide (UInt64.ofNat ms.length ≥ 5)) Err.invalidInstructionData)
          S.slots.sPre = .ok () S.slots.sPre := by
        have ge : decide (UInt64.ofNat ms.length ≥ 5) = true :=
          decide_eq_true (UInt64.le_iff_toNat_le.mpr (msNat.symm ▸ hLen))
        simp only [SolanaM.require, ge, ↓reduceIte]
        rfl
      rw [bind_ok req, bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega)),
        bind_ok (S.slots.nextCursor_at (by omega)), bind_ok (S.slots.nextCursor_at (by omega))]
      have nd : ∀ k (hk : k < ms.length), k < 5 →
          PercolatorVault.requireNonDup (S.slots.slotPtr k) S.slots.sPre = .ok () S.slots.sPre := by
        intro k hk h
        unfold PercolatorVault.requireNonDup
        change (rawLoadU8 (S.slots.slotPtr k) >>= fun b =>
          SolanaM.require (b == ABI.nonDupMarker) PErr.aliasedAccounts) S.slots.sPre = .ok () S.slots.sPre
        have load : rawLoadU8 (S.slots.slotPtr k) S.slots.sPre = .ok ABI.nonDupMarker S.slots.sPre := by
          simp only [rawLoadU8, SvmState.readU8]
          rw [(S.facts k hk h).marker]
        rw [bind_ok load]
        simp only [BEq.rfl, SolanaM.require, ↓reduceIte]
        rfl
      rw [bind_ok (nd 0 (by omega) (by decide)), bind_ok (nd 1 (by omega) (by decide)),
        bind_ok (nd 2 (by omega) (by decide)), bind_ok (nd 3 (by omega) (by decide)),
        bind_ok (nd 4 (by omega) (by decide))]
      exact congrArg (fun cur => PercolatorVault.requestAction.run
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          cur S.slots.sPre) (by
        congr 1
        funext i
        cases i
        all_goals rfl)
    have verified : ∀ wClk, TxExecState (fun _ => False)
        (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        S.slots.sPre c.slot wClk →
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
          PvRequestEnabled x c) ∧
        (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid)) = true →
          (executeChainTxn c pid PercolatorVault.dispatch ms sg ix).accts =
            (PercolatorVault.requestAction.model (reIdx pvReqPos x) c.slot).commit ⟨pid, ms, sg⟩ c) := by
      intro wClk time
      have ver := Query.Update2.verifySlots PercolatorVault.requestAction requestWithdrawVault_safe
        requestWithdrawVault_bounded S.slots index (fun i => S.full _ (pvReqPos i).isLt) STACK_MEM_HI
        c.slot time route
      exact of_outcome (Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid)
        (PercolatorVault.requestAction.enabled requestWithdrawVault_safe index c.slot)
    have clock : PvRequestEnabled x c ∨ Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true →
        ∃ wClk, TxExecState (fun _ => False)
          (requestClock (UInt64.ofNat ms.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
          S.slots.sPre c.slot wClk := by
      rintro (⟨fs, hEval⟩ | hOk)
      · obtain ⟨_, a, read, b, comp, _, _⟩ := (Query.Update2.eval_ok ..).mp hEval
        svm_query_ok [PercolatorVault.requestAction, requestQuery] at read
        obtain ⟨_, _, _, _, ⟨_, vsz, _⟩, percK, _, _, _, _, _, _, _, pflK, pflOwn, pflSz, pflMag, hA⟩ := read
        subst hA
        have sizeEq : ∀ (k : Fin 5) (w : UInt64), UInt64.ofNat (x.acct k).data.size = w →
            (x.acct k).data.size = w.toNat := by
          intro k w h
          have lt : (x.acct k).data.size < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
            (S.bounds.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le k.isLt hLen)))
          rw [← h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
        have fits : (pflOf c (x.key 3)).capital.toNat + (pflOf c (x.key 3)).totalLockedMm.toNat < 2 ^ 64 := by
          simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
            Query.Scalar.eval_ok_bind, Query.Scalar.add, Query.succeeds_test] at comp
          obtain ⟨_, _, _, tot, _⟩ := comp
          exact tot.1
        have N : Pinned (x.key 0) (x.key 3) (x.key 4) c :=
          ⟨(of_decide_eq_true percK).symm, (of_decide_eq_true pflK).symm, of_decide_eq_true pflOwn,
            sizeEq 3 _ pflSz, pflMag, fits⟩
        have vfit : PvVault.size.toNat ≤ (c.acctOrEmpty (x.key 0)).data.size := Nat.le_of_eq (sizeEq 0 _ vsz).symm
        obtain ⟨_, w, time, rfl⟩ := flat_clock S hLen rfl rfl rfl N vfit hFlat
        exact ⟨w, time⟩
      · rw [route] at hOk
        cases hr : run S.slots.sPre with
        | err e t =>
          rw [hr] at hOk
          cases hOk
        | ok u t => exact clock_of_run S hLen hr
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · obtain ⟨w, time⟩ := clock (.inr h)
      exact (verified w time).1.mp h
    · obtain ⟨w, time⟩ := clock (.inl h)
      exact (verified w time).1.mpr h
    · obtain ⟨w, time⟩ := clock (.inr h)
      exact (verified w time).2 h
  · have op := StrictInput.opcode hB hOp (by decide) pid STACK_MEM_HI
    rw [show PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) from
      TypedCertifiedPercolatorVault.dispatch_eq_of_opcode op]
    cases hr : handleRequestWithdrawVault ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err e t => rfl
    | ok u t => exact absurd hAl (not_aliased_of_markers hB hLen (request_markers hB hLen hr))

/-- **Vault cancel then re-request** (`B1.queue-chain`): Op 6 then Op 5 on a flat portfolio. The final receipt
    and vault record the new request at its new exit cap. -/
theorem pvCancelRequeue_compose {P : AgavePolicy} {pid vault receipt owner pfl perc : Pubkey} {c : Chain}
    {mkts : List TxAccMeta} {ix ix₂ : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ [owner], allowed k ∧ ¬ isOffCurve k)
    (S₁ : LocalTxSetup c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : LocalTxSetup c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      [owner] ix₂ pid)
    (signed : P.Signed [owner]) (R : Bound pid vault receipt owner c)
    (fc : Funded c (exitMetas vault receipt owner false []))
    (fr : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)))
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      pfl perc pnl)
    (flat : ∀ i : Fin MAX_LEGS.toNat, byteArrayRead (c.acctOrEmpty pfl).data (legActive i).toNat = 0)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) (tag₁ : byteArrayRead ix 0 = 6)
    (packet : 0 < ix.size) (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    LivenessStage (DslChainStep pid pvDispatch.entrypoint pvDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => recOf c₂ receipt = requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
        vaultOf c₂ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ })
      (fun c₀ c₂ => ∃ c₁ h3 h5, c₁.accts = (PercolatorVault.cancelAction.model (reIdx pvCanPos (Query.inputs c₀
          (exitMetas vault receipt owner false []) [owner] ix pid (prefixIndex 3 h3))) c₀.slot).commit
          ⟨pid, exitMetas vault receipt owner false [], [owner]⟩ c₀ ∧
        c₂.accts = (PercolatorVault.requestAction.model (reIdx pvReqPos (Query.inputs c₁
          (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid
          (prefixIndex 5 h5))) c₁.slot).commit
          ⟨pid, exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), [owner]⟩ c₁) := by
  obtain ⟨t₁, t₂, p₁, S₂', p₂, final⟩ := vault_cancel_and_rerequest_exists (P := P) S₁ S₂ signed R fc fr N F
    navFit tag₁ packet pend tag₂ len pos le tot dead due fitPend
  have np : pfl ∉ [vault, receipt] := by
    have nv := S₂.key_ne (i := ⟨3, by simp [exitMetas]⟩) (j := ⟨0, by simp [exitMetas]⟩)
      (Fin.ne_of_val_ne (show 3 ≠ 0 by decide))
    have nr := S₂.key_ne (i := ⟨3, by simp [exitMetas]⟩) (j := ⟨1, by simp [exitMetas]⟩)
      (Fin.ne_of_val_ne (show 3 ≠ 1 by decide))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨nv, nr⟩
  have h := exitStep_compose (P := pvDispatch) rfl pvCancel_exitStep pvRequest_exitStep hSign
    (isProgPda := isProgPda) (PrefixWithDup.ofStrict (.ofLocal _ S₁) (by simp [exitMetas]))
    (PrefixWithDup.ofStrict (.ofLocal _ S₂') (by simp [exitMetas])) ⟨packet, tag₁⟩
    ⟨Nat.lt_of_lt_of_le (by decide) len, tag₂⟩ trivial
    (fun i => (congrArg (fun a : ChainAcct => byteArrayRead a.data (legActive i).toNat) (p₁.view pfl np)).trans
      (flat i)) p₁.run p₂.run
    (Post := fun c₂ => recOf c₂ receipt = requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
      vaultOf c₂ vault = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ }) final
  refine h.conseq (fun _ e => e) (fun _ _ _ hp _ => hp) fun _ _ e _ ⟨_, h₁, r₁, r₂⟩ => ?_
  subst e h₁
  exact ⟨_, _, _, r₁, r₂⟩

end Vault

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
