import Percolator.Verify.TypedShareLedgerTrace
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedCompanionSuite
import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedSimpleWire
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.DispatchFrameTactic

/-!
Additional execution-environment lemmas for compiled share-ledger traces.

The step relations contain execution, transaction bounds, CPI policy, and deployment
conditions only. They do not contain ledger preservation assumptions.

The strict CPI environment pins canonical System and SPL behavior, rejects successful
self invocation, and requires zero data when an external noncanonical callee assigns
an account to the caller. Both built-in and external-identity callbacks inhabit it.
The imported trace module provides preservation for external, frame, and reverted
steps. This module also proves compiled init, close, request, and cancellation preservation,
with exact rollback for short instructions and unsupported opcodes. Deposit and withdraw
handler ledger refinements remain outstanding.
-/

namespace Percolator.Verify.TypedShareLedgerOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.InsuranceModule Percolator.PercolatorVault

/-- Program key read at the time of a CPI, before any callee writes. -/
def cpiTarget (mem : UInt64 → UInt8) (inv : CpiInvocation) : Pubkey :=
  readPubkey { mem := mem } inv.progKeyPtr

/-- Successful callbacks must target a program distinct from their caller. -/
def CpiNoSelfCpi (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv mem', h mem inv = (0, mem') → cpiTarget mem inv ≠ progId

/-- External noncanonical callees assigning an account to the caller must zero its data.
    Canonical System and SPL behavior is already fixed by `CpiPolicyAgave`. -/
def CpiExternalAssignZero (progId : Pubkey) (h : VerifyCpiHandler) : Prop :=
  ∀ mem inv mem', ¬ isSystemProgInv mem inv → ¬ isSplTokenV1Inv mem inv →
    h mem inv = (0, mem') → cpiTarget mem inv ≠ progId →
    ∀ info ∈ inv.infos,
      readPubkey { mem := mem } info.ownerPtr ≠ progId →
      readPubkey { mem := mem' } info.ownerPtr = progId →
      ∀ j : Nat, j < (memReadU64 mem' (info.lamportsPtr + 8)).toNat →
        mem' (info.dataPtr + UInt64.ofNat j) = 0

/-- Execution-environment conditions only. In particular, this predicate contains
    no receipt magic, receipt enumeration, share equation, or ledger invariant. -/
structure CpiAgaveStrict (progId : Pubkey) (h : VerifyCpiHandler) : Prop where
  policy : CpiPolicyAgave progId h
  noSelf : CpiNoSelfCpi progId h
  assignZero : CpiExternalAssignZero progId h

/-- The built-in callback rejects every program other than System and SPL Token v1. -/
theorem defaultCpiHandler_external_rejects {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (notToken : ¬ isSplTokenV1Inv mem inv) (notSystem : ¬ isSystemProgInv mem inv) :
    defaultCpiHandler mem inv = (1, mem) := by
  have systemFalse : memIsZero32 mem inv.progKeyPtr = false := Bool.eq_false_iff.mpr notSystem
  have tokenFalse : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false :=
    Bool.eq_false_iff.mpr fun eq => notToken (by
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      exact ⟨eq.1.1.1, eq.1.1.2, eq.1.2, eq.2⟩)
  simp only [defaultCpiHandler, memIsZero32] at systemFalse ⊢
  split
  · rfl
  · simp only [systemFalse, tokenFalse, Bool.false_eq_true, ite_false]

theorem defaultCpiHandler_noSelf {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiNoSelfCpi progId defaultCpiHandler := by
  intro mem inv mem' run self
  have notToken : ¬ isSplTokenV1Inv mem inv := fun token =>
    tokenDistinct (self.symm.trans ((isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp token))
  have notSystem : ¬ isSystemProgInv mem inv := fun system =>
    systemDistinct (self.symm.trans ((isSystemProgInv_iff_readPubkey { mem := mem } inv).mp system))
  rw [defaultCpiHandler_external_rejects notToken notSystem] at run
  exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1

/-- The built-in callback is a concrete inhabitant of the strict environment. -/
theorem defaultCpiHandler_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId defaultCpiHandler := by
  refine ⟨defaultCpiHandler_satisfies_cpiPolicyAgave progId,
    defaultCpiHandler_noSelf systemDistinct tokenDistinct, ?_⟩
  intro mem inv mem' notSystem notToken run
  rw [defaultCpiHandler_external_rejects notToken notSystem] at run
  exact False.elim ((by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1)

/-- A concrete callback adapter rejecting self invocation. External calls retain
    precisely the supplied handler, including canonical SPL and System semantics. -/
def rejectSelfCpi (progId : Pubkey) (h : VerifyCpiHandler) : VerifyCpiHandler :=
  fun mem inv => if cpiTarget mem inv = progId then (1, mem) else h mem inv

theorem rejectSelfCpi_noSelf (progId : Pubkey) (h : VerifyCpiHandler) :
    CpiNoSelfCpi progId (rejectSelfCpi progId h) := by
  intro mem inv mem' run eq
  simp only [rejectSelfCpi, eq, ite_true, Prod.mk.injEq] at run
  exact (by decide : (1 : UInt64) ≠ 0) run.1

theorem rejectSelfCpi_assignZero {progId : Pubkey} {h : VerifyCpiHandler}
    (assignZero : CpiExternalAssignZero progId h) :
    CpiExternalAssignZero progId (rejectSelfCpi progId h) := by
  intro mem inv mem' notSystem notToken run external
  simp only [rejectSelfCpi, external, ite_false] at run
  exact assignZero mem inv mem' notSystem notToken run external

theorem rejectSelfCpi_policy {progId : Pubkey} {h : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h)
    (tokenDistinct : progId ≠ splTokenProgId) (systemDistinct : progId ≠ systemProgId) :
    CpiPolicyAgave progId (rejectSelfCpi progId h) := by
  apply cpiPolicyAgave_of_external_agreement policy
  · intro mem inv canonical
    have distinct : cpiTarget mem inv ≠ progId := fun eq => canonical.elim
      (fun t => tokenDistinct (eq.symm.trans ((isSplTokenV1Inv_iff_readPubkey { mem := mem } inv).mp t)))
      (fun s => systemDistinct (eq.symm.trans ((isSystemProgInv_iff_readPubkey { mem := mem } inv).mp s)))
    simp only [rejectSelfCpi, distinct, ite_false]
  · intro mem inv external
    have distinct : cpiTarget mem inv ≠ progId := fun eq =>
      external ((isProgInv_iff_readPubkey progId { mem := mem } inv).mpr eq)
    simp only [rejectSelfCpi, distinct, ite_false]

theorem rejectSelfCpi_strict {progId : Pubkey} {h : VerifyCpiHandler}
    (policy : CpiPolicyAgave progId h) (assignZero : CpiExternalAssignZero progId h)
    (tokenDistinct : progId ≠ splTokenProgId) (systemDistinct : progId ≠ systemProgId) :
    CpiAgaveStrict progId (rejectSelfCpi progId h) :=
  ⟨rejectSelfCpi_policy policy tokenDistinct systemDistinct,
    rejectSelfCpi_noSelf progId h, rejectSelfCpi_assignZero assignZero⟩

private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSplTokenV1Inv mem inv) := by
  unfold isSplTokenV1Inv
  infer_instance

private instance (mem : UInt64 → UInt8) (inv : CpiInvocation) : Decidable (isSystemProgInv mem inv) := by
  unfold isSystemProgInv
  infer_instance

/-- Canonical callbacks use the runtime implementation and all other callbacks preserve memory. -/
def externalIdentityCpi : VerifyCpiHandler := fun mem inv =>
  if isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv then defaultCpiHandler mem inv else (0, mem)

theorem externalIdentityCpi_policy (progId : Pubkey) : CpiPolicyAgave progId externalIdentityCpi := by
  apply cpiPolicy_implies_cpiPolicyAgave
  constructor
  · intro mem inv canonical
    simp only [externalIdentityCpi, canonical, ite_true]
  · intro mem mem' inv notToken notSystem _ run
    simp only [externalIdentityCpi, not_or.mpr ⟨notToken, notSystem⟩, ite_false] at run
    have same := (Prod.mk.inj run).2
    subst mem'
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem externalIdentityCpi_assignZero (progId : Pubkey) :
    CpiExternalAssignZero progId externalIdentityCpi := by
  intro mem inv mem' notSystem notToken run _ info _ before after
  simp only [externalIdentityCpi, not_or.mpr ⟨notToken, notSystem⟩, ite_false, Prod.mk.injEq] at run
  exact False.elim (before (run.2 ▸ after))

/-- Identity callbacks with self calls rejected also inhabit the strict environment. -/
theorem externalIdentityCpi_cpiAgaveStrict {progId : Pubkey}
    (systemDistinct : progId ≠ systemProgId) (tokenDistinct : progId ≠ splTokenProgId) :
    CpiAgaveStrict progId (rejectSelfCpi progId externalIdentityCpi) :=
  rejectSelfCpi_strict (externalIdentityCpi_policy progId)
    (externalIdentityCpi_assignZero progId) tokenDistinct systemDistinct

/-- The callback condition discharges the actual non-self premise of Agave's
    owner-write frame rule at every successful runtime CPI. -/
theorem successful_cpi_not_self {progId : Pubkey} {s t : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (noSelf : CpiNoSelfCpi progId s.cpiHandler)
    (run : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    ¬ isProgInv progId s.mem
      (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
        s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch
        s.unixTimestamp s.rent s.callerSlotOrigDataLens) := by
  obtain ⟨_, _, _, proposed, callback, _⟩ :=
    sysInvokeSignedC_ok0_elim ixPtr infosPtr infosLen seedsPtr seedsLen s t run
  intro self
  exact noSelf s.mem _ proposed callback
    ((isProgInv_iff_readPubkey progId s _).mp self)

inductive InsCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
      (tokenDistinct : progId ≠ splTokenProgId) :
      InsCompiledStepNoSelf progId c
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      InsCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : InsCompiledStepNoSelf progId c c'

inductive VaultCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
      (tokenDistinct : progId ≠ splTokenProgId) :
      VaultCompiledStepNoSelf progId c
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (hne : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStepNoSelf progId c c'

theorem InsCompiledStepNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (step : InsCompiledStepNoSelf progId c c') : InsCompiledStep progId c c' := by
  cases step with
  | execute metas signers ix hCpi bounds env _ =>
    exact .execute c metas signers ix hCpi bounds env.policy
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact .external ext hne isOffCurve isProgPda allowedSigners run
  | frame accounts => exact .frame accounts

theorem VaultCompiledStepNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (step : VaultCompiledStepNoSelf progId c c') : VaultCompiledStep progId c c' := by
  cases step with
  | execute metas signers ix hCpi bounds env _ =>
    exact .execute c metas signers ix hCpi bounds env.policy
  | external ext hne isOffCurve isProgPda allowedSigners run =>
    exact .external ext hne isOffCurve isProgPda allowedSigners run
  | frame accounts => exact .frame accounts

inductive InsCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : InsCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : InsCompiledTraceNoSelf progId c0 c1 →
      InsCompiledStepNoSelf progId c1 c2 → InsCompiledTraceNoSelf progId c0 c2

inductive VaultCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTraceNoSelf progId c0 c1 →
      VaultCompiledStepNoSelf progId c1 c2 → VaultCompiledTraceNoSelf progId c0 c2

theorem InsCompiledTraceNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (trace : InsCompiledTraceNoSelf progId c c') : InsCompiledTrace progId c c' := by
  induction trace with
  | refl => exact .refl c
  | snoc _ step ih => exact .snoc ih step.forget

theorem VaultCompiledTraceNoSelf.forget {progId : Pubkey} {c c' : Chain}
    (trace : VaultCompiledTraceNoSelf progId c c') : VaultCompiledTrace progId c c' := by
  induction trace with
  | refl => exact .refl c
  | snoc _ step ih => exact .snoc ih step.forget

theorem ins_noSelf_trace_complete {progId pool : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : InsCompiledTraceNoSelf progId c c')
    (receipts : ReceiptEnumeration insReceiptLayout progId pool keys c) :
    ∃ keys', ReceiptEnumeration insReceiptLayout progId pool keys' c' :=
  ins_compiled_trace_complete trace.forget receipts

theorem vault_noSelf_trace_complete {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey}
    (trace : VaultCompiledTraceNoSelf progId c c')
    (receipts : ReceiptEnumeration vaultReceiptLayout progId vault keys c) :
    ∃ keys', ReceiptEnumeration vaultReceiptLayout progId vault keys' c' :=
  vault_compiled_trace_complete trace.forget receipts

/-- An unsupported opcode cannot reach any compiled handler. -/
theorem ins_dispatch_unsupported {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (unsupported : 6 ≤ (s.readU8 ix.ptr).toNat) :
    ∃ error, InsuranceModule.dispatch input s = .err error s := by
  unfold InsuranceModule.dispatch
  by_cases enough : ix.len ≥ 1
  · have neOp (k : UInt8) (hk : k.toNat < 6) : (s.readU8 ix.ptr == k) = false :=
      beq_false_of_ne fun eq => Nat.not_le_of_lt hk (eq ▸ unsupported)
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0,
        neOp 0 (by decide), neOp 1 (by decide), neOp 2 (by decide),
        neOp 3 (by decide), neOp 4 (by decide), neOp 5 (by decide),
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩
  · exact ⟨Err.invalidInstructionData, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_false,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩

/-- Empty instruction data fails before reading an opcode or touching account memory. -/
theorem ins_dispatch_short {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (short : ix.len = 0) :
    InsuranceModule.dispatch input s = .err Err.invalidInstructionData s := by
  unfold InsuranceModule.dispatch
  simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, short, UInt64.le_iff_toNat_le]
  rfl

/-- Short instructions and unsupported opcodes preserve the whole chain by atomic rollback. -/
theorem ins_compiled_invalid_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 6 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  by_cases short : ix.size = 0
  · exact compiled_revert (ins_dispatch_short parsed (by
      change UInt64.ofNat ix.size = 0
      rw [short]
      rfl))
  · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
    have op : 6 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
      change 6 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
      rw [read]
      exact invalid.resolve_left short
    exact compiled_revert (ins_dispatch_unsupported parsed op).choose_spec

private theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold InsuranceModule.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

/-- Cancellation writes only the queue and timer region of an authenticated receipt. -/
theorem ins_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleCancelWithdraw input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = 0) := by
  unfold InsuranceModule.handleCancelWithdraw at run
  svm_symexec run using [ins_clock]
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3, hreq_4, fun valid =>
    ⟨by svm_pres_close, by svm_pres_close⟩⟩

private theorem request_nav_readonly {kind : UInt8} {base : Ptr} {s t : SvmState} {v : UInt64}
    (run : InsuranceModule.requestNav kind base s = .ok v t) : t = s := by
  unfold InsuranceModule.requestNav at run
  split at run
  · svm_symexec run
    exact hpost
  · svm_symexec run
    exact hpost

private theorem request_nav_branch {β : Type} {cond : Bool} {kind : UInt8} {base : Ptr}
    {f : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (run : (if cond then InsuranceModule.requestNav kind base >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  cases cond
  · exact ⟨0, run⟩
  · obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨v, request_nav_readonly head ▸ tail⟩

/-- Requests write only the authenticated receipt queue, with a covered amount and positive delay. -/
theorem ins_request_effect {input : Ptr} {kind : UInt8} {s t : SvmState}
    (room : 49 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : InsuranceModule.handleRequestWithdrawK kind input s = .ok () t) :
    ∃ (pool receipt owner market : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, market, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (receipt.dataPtr + InsRecOff.pool) = accKey s pool ∧
      s.readU64 (pool + ABI.accDataLenOffset) ≥ InsPoolOff.size ∧
      0 < (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)).toNat ∧
      9 ≤ ix.len.toNat ∧
      (SpanValid receipt.dataPtr InsRecOff.size →
        MemStackOr s t (inSpan (receipt.dataPtr + InsRecOff.pendingWithdrawShares) 40) ∧
        (t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat ∧
        t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1)) := by
  unfold InsuranceModule.handleRequestWithdrawK at run
  svm_symexec run using [InsuranceModule.checkInsPool]
  obtain ⟨nav, run⟩ := request_nav_branch run
  have stackRoom : MathSpecs.StackRoom s 8 := ⟨by omega, stackHi⟩
  svm_symexec run using [ins_clock]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_1, hreq_6, hreq_7, hreq_8,
    hreq_9, hreq_4, UInt64.lt_iff_toNat_lt.mp hreq_12, UInt64.le_iff_toNat_le.mp hreq, fun valid => ?_⟩
  have same : t.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
      s.readU64 (ix.ptr + 1) := by svm_pres_close
  exact ⟨by svm_pres_close, same ▸ UInt64.le_iff_toNat_le.mp hreq_15, same⟩

private theorem strict_bundle_exists {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c metas signers ix) (n : Nat)
    (count : n ≤ (txAccSpecs c metas signers).length)
    (hNd : ∀ i : Fin n, ((txAccSpecs c metas signers)[i.val]'(
      Nat.lt_of_lt_of_le i.isLt count)).isDup = false) :
    ∃ b : TxSlotBundle c metas signers ix progId n, ∀ i, b.nonDup i = true :=
  ⟨{ hB := bounds, hLen := txAccSpecs_length c metas signers ▸ count, hNonDup := fun i _ => hNd i },
    fun _ => rfl⟩

private theorem strict4_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool receipt owner market : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict4 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (pool, receipt, owner, market, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 4,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ receipt = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, rfl, nd0, nd1, nd2, nd3⟩ := valid.parseStrict4_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 4 count
    (fun i => match i with | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3)
  exact ⟨b, nd, rfl, rfl, rfl⟩

/-- Closing authenticates an empty receipt, stamps it closed, and transfers only lamports. -/
theorem ins_close_effect {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleCloseReceipt input s = .ok () t) :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size ∧
      s.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      s.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 ∧
      (SpanValid receipt.dataPtr InsRecOff.size → SpanValid receipt 88 → SpanValid owner 88 →
        spansDisjoint receipt.dataPtr InsRecOff.size (owner + ABI.accLamportsOffset) 8 →
        spansDisjoint receipt.dataPtr InsRecOff.size (receipt + ABI.accLamportsOffset) 8 →
        MemStackOr s t (fun x => inSpan receipt.dataPtr InsRecOff.size x ∨
          inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) ∧
        t.readU32 (receipt.dataPtr + InsRecOff.magic) = MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at run
  svm_symexec run
  refine ⟨receipt, owner, _, progId, hparse, hreq, hreq_3, hreq_4, hreq_5, hreq_7,
    fun valid recSpan ownerSpan ownerDisj recDisj => ⟨by svm_pres_close, by svm_pres_close⟩⟩

private theorem strict2_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {receipt owner : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict2 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok (receipt, owner, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 2,
      (∀ i, b.nonDup i = true) ∧ receipt = b.slotPtr 0 ∧ owner = b.slotPtr 1 ∧ pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, rfl, nd0, nd1⟩ := valid.parseStrict2_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 2 count
    (fun i => match i with | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1)
  exact ⟨b, nd, rfl, rfl, rfl⟩

private theorem ins_rec_unpack_slot {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) (nd : b.nonDup j = true)
    (writableGuard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr j.val) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (len : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size)
    (magic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (b.dataPtr j.val + InsRecOff.magic) = MAGIC_INS_RECPT) :
    ∃ a : ChainAcct,
      c.accts (b.key j) = some a ∧ a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧ SpanValid (b.dataPtr j.val) InsRecOff.size ∧
      b.acct j = a ∧ metaIsWritable metas (b.key j) = true := by
  have idEq : readPubkey b.sPre b.progIdPtr = progId := by
    simpa only [TxSlotBundle.sPre, TxSlotBundle.progIdPtr, TxSlotBundle.specs] using
      serializeTx_progId_eq c metas signers ix progId b.hB
  have own : accOwner b.sPre (b.slotPtr j.val) = progId :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr j.val)).symm.trans owned).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans idEq)
  have mag : b.sPre.readU32 (b.dataPtr j.val) = MAGIC_INS_RECPT := by
    simpa only [InsRecOff.magic, u64_add_0, TxSlotBundle.dataPtr] using
      (SlotFrameAuto.readCpi SvmState.readU32 b (b.dataPtr j.val + InsRecOff.magic)).symm.trans magic
  have lenPre : b.sPre.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size :=
    (SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr j.val + ABI.accDataLenOffset)).symm.trans len
  obtain ⟨a, old, ao, size, am, span⟩ := b.unpack_owned_magic_slot nd (by decide) own lenPre mag
  have wrPre : b.sPre.readU8 (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← SlotFrameAuto.readCpi SvmState.readU8 b (b.slotPtr j.val + ABI.accIsWritableOffset)
      (hCpi := hCpi)]
    exact writableGuard
  have wr : metaIsWritable metas (b.key j) = true :=
    (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp wrPre
  exact ⟨a, old, ao, size, am, span, AgaveAuto.acctOrEmpty_eq_of_lookup old, wr⟩

private theorem cpi_stackRoom {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {k : Nat}
    (hk : k ≤ STACK_MEM_HI.toNat) :
    MathSpecs.StackRoom (serializeTxWithCpi c metas signers ix progId hCpi) k :=
  ⟨hk, Nat.le_refl _⟩

private theorem within_slot_hdr {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {i : Fin n} (nd : b.nonDup i = true) (off w : UInt64) (h : off.toNat + w.toNat ≤ 88) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val + off) w :=
  FrameAuto.slot_subspan nd (by
    unfold FrameAuto.slotSize
    omega)

private theorem slot_pfx_span {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    {i : Fin n} (nd : b.nonDup i = true) (w : UInt64)
    (h : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat) :
    SpanValid (b.slotPtr i.val) w :=
  FrameAuto.slot_spanValid (SlotFrameAuto.slotPrefix nd h) nd

private theorem insRec_field_disj {base o w : Ptr} (span : SpanValid base InsRecOff.size)
    (ho : o.toNat + w.toNat ≤ 88) :
    ∀ x, inSpan (base + o) w x → ¬ inSpan (base + InsRecOff.pendingWithdrawShares) 40 x :=
  fun _ hx => not_inSpan_of_spansDisjoint
    (FrameAuto.fields_disjoint span (Nat.le_trans ho (by decide)) (by decide)
      (Or.inl (by
        change o.toNat + w.toNat ≤ 88
        exact ho))).symm hx

private theorem ins_pending_commit_core {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {t : SvmState}
    (nd : b.nonDup j = true)
    (writableGuard : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr j.val + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr j.val) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (len : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr j.val + ABI.accDataLenOffset) = InsRecOff.size)
    (magic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (b.dataPtr j.val + InsRecOff.magic) = MAGIC_INS_RECPT)
    (frame : SpanValid (b.dataPtr j.val) InsRecOff.size →
      MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
        (inSpan (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) 40)) :
    ∃ (a a' : ChainAcct),
      c.accts (b.key j) = some a ∧ (commitTx c metas signers t).accts (b.key j) = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat =
        t.readU64 (b.dataPtr j.val + InsRecOff.pendingWithdrawShares) ∧
      byteArrayReadU64 a.data InsRecOff.shares.toNat =
        b.sPre.readU64 (b.dataPtr j.val + InsRecOff.shares) ∧
      byteArrayReadPubkey a.data InsRecOff.pool.toNat =
        readPubkey b.sPre (b.dataPtr j.val + InsRecOff.pool) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) ∧
      (metas[j.val]?).map TxAccMeta.key = some (b.key j) ∧
      SpanValid (b.dataPtr j.val) InsRecOff.size := by
  obtain ⟨a, old, ao, size, am, span, _, writable⟩ :=
    ins_rec_unpack_slot b j nd writableGuard owned len magic
  have hFrame := frame span
  have dataFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
      (b.inDirtyDataSlots [j.val]) := hFrame.weaken fun _ hx =>
    TypedSimpleWire.in_slot_dirty nd (by simp) old size (span.inSpan_sub (by decide) hx)
  obtain ⟨a', post, ownerEq, sizeEq, _, _, _, read32, read64, readKey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites
      (s0 := serializeTxWithCpi c metas signers ix progId hCpi) rfl dataFrame nd old writable
  have hJ := Nat.lt_of_lt_of_le j.isLt b.hLen
  have preKey := ChainLiveness.serializeTx_slot_readPubkey_at c metas signers ix progId b.hB
    (j := j.val) hJ (b.hNonDup j nd) old InsRecOff.pool (size ▸ by decide)
  have preShares := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := j.val) hJ (b.hNonDup j nd) old InsRecOff.shares (size ▸ by decide)
  refine ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, ?_, ?_, ?_,
    read64 _ (size ▸ by decide), preShares.symm, preKey.symm,
    AgaveAuto.accountFrame_of_avoid b.hB rfl dataFrame (AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      fun i hi => congrArg b.key (Fin.ext (List.mem_singleton.mp hi))),
    ?_, span⟩
  · exact (read32 0 (size ▸ by decide)).trans
      ((hFrame.readU32_outside span (by decide) (insRec_field_disj span (by decide))).trans
        (magic.trans am.symm))
  · rw [readKey _ (size ▸ by decide), UInt64.ofNat_toNat,
      hFrame.readPubkey_outside span (by decide) (insRec_field_disj span (by decide))]
    exact (SlotFrameAuto.readCpi readPubkey b (b.dataPtr j.val + InsRecOff.pool)
      (hCpi := hCpi)).trans preKey
  · rw [read64 _ (size ▸ by decide), UInt64.ofNat_toNat,
      hFrame.readU64_outside span (by decide) (insRec_field_disj span (by decide))]
    exact (SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr j.val + InsRecOff.shares)
      (hCpi := hCpi)).trans preShares
  · simp only [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem hJ, Option.map_some]

/-- The chain-level effect of a successful cancellation, including accounts absent from the metas. -/
theorem ins_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0 ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[0]?).map TxAccMeta.key = some rec := by
  have room := cpi_stackRoom (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := progId) (hCpi := hCpi) (k := 41) (by decide)
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, effect⟩ :=
    ins_cancel_effect room.1 room.2 run
  obtain ⟨b, nd, rfl, _, rfl⟩ := strict2_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq, _, _,
      accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 0 (nd 0) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  exact ⟨b.key 0, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq,
    pendEq.trans (effect span).2, accFrame, metaKey⟩

private theorem slot_delay {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 4) (nd : b.nonDup 0 = true)
    (poolLen : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) ≥ InsPoolOff.size)
    (delay : 0 < (b.sPre.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat) :
    0 < insDelayOf c (b.key 0) := by
  have lenEq := (b.slot_info nd).2.2.2.2.2.2.1
  simp only [Fin.val_zero] at lenEq
  have lenBound := b.hB.2.1 (b.accMeta 0)
    (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen))
  change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at lenBound
  have natLen := UInt64.le_iff_toNat_le.mp poolLen
  rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  have old : c.accts (b.key 0) = some (b.acct 0) := SlotFrameAuto.present_of_data_size_pos
    (Nat.lt_of_lt_of_le (by decide : 0 < InsPoolOff.size.toNat) natLen)
  have read := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId b.hB
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 4) b.hLen) (b.hNonDup 0 nd)
    old InsPoolOff.withdrawDelaySlots (Nat.le_trans (by decide) natLen)
  change 0 < (byteArrayReadU64 (b.acct 0).data InsPoolOff.withdrawDelaySlots.toNat).toNat
  exact read ▸ delay

/-- The chain-level effect of a successful request, including accounts absent from the metas. -/
theorem ins_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {kind : UInt8} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 ∧
      byteArrayReadPubkey a'.data InsRecOff.pool.toNat = byteArrayReadPubkey a.data InsRecOff.pool.toNat ∧
      byteArrayReadU64 a'.data InsRecOff.shares.toNat = byteArrayReadU64 a.data InsRecOff.shares.toNat ∧
      (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
        (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat ∧
      0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) ∧
      (metas[1]?).map TxAccMeta.key = some rec ∧
      byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = byteArrayReadU64 ix 1 := by
  have room := cpi_stackRoom (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := progId) (hCpi := hCpi) (k := 49) (by decide)
  obtain ⟨pool, receipt, owner, market, slice, pid, parsed, writableGuard, owned, len, magic,
    binding, poolLen, delay, ixLength, effect⟩ :=
    ins_request_effect room.1 room.2 run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict4_bundle bounds parsed
  obtain ⟨a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, pendEq,
      preShares, preKey, accFrame, metaKey, span⟩ :=
    ins_pending_commit_core b 1 (nd 1) writableGuard owned len magic (fun hSpan => (effect hSpan).1)
  obtain ⟨_, pending, exactPending⟩ := effect span
  have delayChain : 0 < insDelayOf c (byteArrayReadPubkey a.data InsRecOff.pool.toNat) := by
    rw [preKey, show readPubkey b.sPre (b.dataPtr (1 : Fin 4).val + InsRecOff.pool) = b.key 0 from
      (SlotFrameAuto.readCpi readPubkey b (b.dataPtr 1 + InsRecOff.pool)).symm.trans
        (binding.trans (SlotFrameAuto.keyAt b 0 (nd 0)))]
    exact slot_delay b (nd 0)
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr 0 + ABI.accDataLenOffset)) ▸ poolLen)
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)) ▸ delay)
  refine ⟨b.key 1, a, a', old, post, ao, size, am, ownerEq, sizeEq, mEq, pEq, sEq, ?_,
    delayChain, accFrame, metaKey, ?_⟩
  · rw [pendEq, preShares]
    simp only [TxSlotBundle.dataPtr, Fin.val_one]
    rw [← SlotFrameAuto.readCpi SvmState.readU64 b
      (AccountView.dataPtr (b.slotPtr 1) + InsRecOff.shares) (hCpi := hCpi)]
    exact pending
  · rw [pendEq]
    change t.readU64 (AccountView.dataPtr (b.slotPtr 1) + InsRecOff.pendingWithdrawShares) = _
    rw [exactPending]
    obtain ⟨_, _, _, _, _, _, sliceEq, _⟩ :=
      (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseStrict4_ok parsed
    rw [sliceEq] at ixLength ⊢
    change 9 ≤ (UInt64.ofNat ix.size).toNat at ixLength
    rw [UInt64.toNat_ofNat'] at ixLength
    exact serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) (off := 1)
      (Nat.le_trans ixLength (Nat.mod_le _ _))

/-- Successful close commits a retired receipt and frames every other account's owner and data. -/
theorem ins_close_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCloseReceipt ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ (rec : Pubkey) (a a' : ChainAcct),
      c.accts rec = some a ∧ (commitTx c metas signers t).accts rec = some a' ∧
      a.owner = progId ∧ a.data.size = InsRecOff.size.toNat ∧
      byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
      byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 ∧
      byteArrayReadU32 a'.data 0 = MAGIC_CLOSED ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = rec) := by
  obtain ⟨receipt, owner, slice, pid, parsed, writableGuard, owned, len, magic, zero, effect⟩ :=
    ins_close_effect run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict2_bundle bounds parsed
  obtain ⟨a, old, ao, size, am, span, acct, writable⟩ :=
    ins_rec_unpack_slot b 0 (nd 0) writableGuard owned len magic
  have recSpan : SpanValid (b.slotPtr 0) 256 := slot_pfx_span b (nd 0) 256 (by decide)
  have recHdr : SpanValid (b.slotPtr 0) 88 := recSpan.mono (by decide)
  have ownerSpan : SpanValid (b.slotPtr 1) 88 := slot_pfx_span b (nd 1) 88 (by decide)
  have nd0 := nd 0
  have nd1 := nd 1
  have ownerDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 1 + ABI.accLamportsOffset) 8 :=
    FrameAuto.slots_disjoint (i := 0) (j := 1) (FrameAuto.slot_data_span (b := b) (i := 0) nd0 (by
      rw [acct, size]
      exact Nat.le_add_right _ _)) (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1
  have recDisj : spansDisjoint (b.dataPtr 0) InsRecOff.size
      (b.slotPtr 0 + ABI.accLamportsOffset) 8 := by
    have pd := dataPtr_toNat_of_lt (a := b.slotPtr 0) (FrameAuto.header_end_lt (b := b) (i := 0) nd0)
    have lam := (recHdr.field_noWrap (by decide : ABI.accLamportsOffset.toNat + (8 : UInt64).toNat ≤ 88)).1
    exact Or.inr (by
      change _ ≤ (AccountView.dataPtr (b.slotPtr 0)).toNat
      rw [lam, pd]
      change (b.slotPtr 0).toNat + 72 + 8 ≤ (b.slotPtr 0).toNat + 88
      omega)
  obtain ⟨frame, closed⟩ := effect span recHdr ownerSpan ownerDisj recDisj
  let W := fun x => b.inDirtyDataSlots [0] x ∨
    inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 0 + ABI.accLamportsOffset) 8 x
  have full : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t W :=
    frame.weaken fun _ hit =>
      hit.elim (fun h => Or.inl (TypedSimpleWire.in_slot_dirty (nd 0) (by simp) old size h)) Or.inr
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtyDataSlots (b := b) (slots := [0])
      (dirty := fun k => k = b.key 0) fun i hi =>
        congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union
      ((TypedSimpleWire.lamports_avoid b (nd 1)).union (TypedSimpleWire.lamports_avoid b (nd 0)))
  have recHdr256 : SpanValid (b.slotPtr 0) 256 := recSpan
  have sz136 : InsRecOff.size = 136 := by decide
  have keepSub (p w : UInt64) (fit : FrameAuto.WithinSlot b 0 p w)
      (noData : spansDisjoint p w (b.dataPtr 0) 136)
      (noLam1 : spansDisjoint p w (b.slotPtr 1 + ABI.accLamportsOffset) 8)
      (noLam0 : spansDisjoint p w (b.slotPtr 0 + ABI.accLamportsOffset) 8)
      (x : Ptr) (hx : inSpanNat p w.toNat x) : t.mem x = b.sPre.mem x := by
    have lo0 := (b.slot_info nd0).1
    have stk : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hx' : inSpan p w x := hx
    have hMem : t.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x := by
      apply frame x
      rintro (stack | d | l1 | l0)
      · have := fit.1
        have := hx.1
        omega
      · exact not_inSpan_of_spansDisjoint noData (sz136 ▸ d) hx'
      · exact not_inSpan_of_spansDisjoint noLam1 l1 hx'
      · exact not_inSpan_of_spansDisjoint noLam0 l0 hx'
    exact hMem.trans (SlotFrameAuto.readCpi (fun s q => s.mem q) b x)
  have keepOwn : ∀ x, inSpanNat (b.slotPtr 0 + ABI.accOwnerOffset) 32 x → t.mem x = b.sPre.mem x :=
    keepSub (b.slotPtr 0 + ABI.accOwnerOffset) 32 (within_slot_hdr b nd0 ABI.accOwnerOffset 32 (by decide))
      (FrameAuto.fields_disjoint recHdr256 (o₁ := ABI.accOwnerOffset) (w₁ := 32) (o₂ := 88) (w₂ := 136)
        (by decide) (by decide) (Or.inl (by decide)))
      (FrameAuto.slots_disjoint (within_slot_hdr b nd0 ABI.accOwnerOffset 32 (by decide))
        (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1)
      (FrameAuto.fields_disjoint recHdr (o₁ := ABI.accOwnerOffset) (w₁ := 32)
        (o₂ := ABI.accLamportsOffset) (w₂ := 8) (by decide) (by decide) (Or.inl (by decide)))
  have keepLen : ∀ x, inSpanNat (b.slotPtr 0 + ABI.accDataLenOffset) 8 x → t.mem x = b.sPre.mem x :=
    keepSub (b.slotPtr 0 + ABI.accDataLenOffset) 8 (within_slot_hdr b nd0 ABI.accDataLenOffset 8 (by decide))
      (FrameAuto.fields_disjoint recHdr256 (o₁ := ABI.accDataLenOffset) (w₁ := 8) (o₂ := 88) (w₂ := 136)
        (by decide) (by decide) (Or.inl (by decide)))
      (FrameAuto.slots_disjoint (within_slot_hdr b nd0 ABI.accDataLenOffset 8 (by decide))
        (within_slot_hdr b nd1 ABI.accLamportsOffset 8 (by decide)) (by decide) nd0 nd1)
      (FrameAuto.fields_disjoint recHdr (o₁ := ABI.accDataLenOffset) (w₁ := 8)
        (o₂ := ABI.accLamportsOffset) (w₂ := 8) (by decide) (by decide) (Or.inr (by decide)))
  obtain ⟨a', post, _, _, _, _, _, read32, _⟩ :=
    b.commitTx_dirty_readback t nd0 old writable keepOwn keepLen
  have fit : InsRecOff.shares.toNat + 8 ≤ a.data.size := size ▸ by decide
  have before := ChainLiveness.serializeTx_slot_readU64_at c metas signers ix progId bounds
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 2) b.hLen) (b.hNonDup 0 nd0) old InsRecOff.shares fit
  have empty : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0 :=
    before.symm.trans ((SlotFrameAuto.readCpi SvmState.readU64 b (b.dataPtr 0 + InsRecOff.shares)).symm.trans zero)
  have accFrame := AgaveAuto.accountFrame_of_avoid bounds rfl full avoid
  refine ⟨b.key 0, a, a', old, post, ao, size, am, empty, ?_, accFrame⟩
  simpa only [Fin.val_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsRecOff.magic] using
    (read32 0 (size ▸ by decide)).trans closed

theorem receipt_bound_frame {layout : ReceiptLayout} {progId pool k : Pubkey} {c post : Chain}
    (pos : 0 < layout.size)
    (present : ∀ a, c.accts k = some a →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (absent : c.accts k = none → ∀ b, post.accts k = some b → b.data.size = 0) :
    isLiveReceiptFor layout progId pool post k ↔ isLiveReceiptFor layout progId pool c k := by
  constructor
  · rintro ⟨b, hb, bo, bs, bm, bv⟩
    cases old : c.accts k with
    | none =>
      have zero := absent old b hb
      omega
    | some a =>
      obtain ⟨d, hd, owner, data⟩ := present a old
      cases Option.some.inj (hb.symm.trans hd)
      exact ⟨a, old, owner ▸ bo, data ▸ bs, data ▸ bm, data ▸ bv⟩
  · rintro ⟨a, ha, ao, az, am, av⟩
    obtain ⟨b, hb, bo, bd⟩ := present a ha
    exact ⟨b, hb, bo.trans ao, bd ▸ az, bd ▸ am, bd ▸ av⟩

private theorem clean_receipt_iff {layout : ReceiptLayout} {progId pool rec k : Pubkey} {c c' : Chain}
    (sizePositive : 0 < layout.size)
    (frame : AgaveAuto.AccountFrame c c' (fun key => key = rec)) (clean : k ≠ rec) :
    isLiveReceiptFor layout progId pool c' k ↔ isLiveReceiptFor layout progId pool c k :=
  receipt_bound_frame sizePositive
    (fun a old =>
      let ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      ⟨b, hb, ho, hd⟩)
    (fun old b hb => (frame.absent k clean old b hb).2)

private theorem ins_shares_eq_clean {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey}
    {dead : Nat} (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    {k : Pubkey} (hk : k ∈ keys) (clean : k ≠ rec) :
    insSharesOf c' k = insSharesOf c k :=
  let ⟨b, hb, _⟩ := inv.receipts.sound k hk
  let ⟨_, hd, _, eq, _⟩ := frame.present k b clean hb
  congrArg (fun d => (byteArrayReadU64 d InsRecOff.shares.toNat).toNat)
    (OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hb hd eq)

private theorem insLedger_of_frame {progId pool rec : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead : Nat}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (different : pool ≠ rec)
    (hRecs : ReceiptEnumeration insReceiptLayout progId pool keys' c')
    (hSub : ∀ k ∈ keys', k ∈ keys)
    (hSum : insSharesSum c' keys' = insSharesSum c keys)
    (hPendRec : rec ∈ keys' → insPendingOf c' rec ≤ insSharesOf c' rec)
    (hDelayRec : rec ∈ keys' → insPendingOf c' rec ≠ 0 → insDelayOf c pool ≠ 0) :
    InsShareLedgerInv progId pool keys' dead c' := by
  obtain ⟨pa, hpa, po, ps, pm⟩ := inv.poolLive
  obtain ⟨pb, hpb, pbo, pbd, _⟩ := frame.present pool pa different hpa
  have poolData : (c'.acctOrEmpty pool).data = (c.acctOrEmpty pool).data :=
    OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hpa hpb pbd
  have total : insTotalShares c' pool = insTotalShares c pool :=
    congrArg (fun d => (byteArrayReadU64 d InsPoolOff.totalShares.toNat).toNat) poolData
  have delay : insDelayOf c' pool = insDelayOf c pool :=
    congrArg (fun d => (byteArrayReadU64 d InsPoolOff.withdrawDelaySlots.toNat).toNat) poolData
  have cleanPend (k : Pubkey) (hk : k ∈ keys') (clean : k ≠ rec) :
      insPendingOf c' k = insPendingOf c k := by
    obtain ⟨b, hb, _⟩ := inv.receipts.sound k (hSub k hk)
    obtain ⟨d, hd, _, eq, _⟩ := frame.present k b clean hb
    exact congrArg (fun x => (byteArrayReadU64 x InsRecOff.pendingWithdrawShares.toNat).toNat)
      (OwnerNiAuto.acctOrEmpty_data_eq_of_lookup hb hd eq)
  refine ⟨hRecs, ⟨pb, hpb⟩, (AgaveAuto.acctOrEmpty_eq_of_lookup hpb).symm ▸ pbo.trans po,
    ⟨pb, hpb, pbo.trans po, pbd ▸ ps, pbd ▸ pm⟩, total ▸ hSum ▸ inv.totalShares_eq, total ▸ inv.phase,
    fun k hk => if eq : k = rec then eq ▸ hPendRec (eq ▸ hk) else
      (cleanPend k hk eq).symm ▸ (ins_shares_eq_clean inv frame (hSub k hk) eq).symm ▸ inv.pending_le k (hSub k hk),
    fun k hk hn => delay.symm ▸ if eq : k = rec then hDelayRec (eq ▸ hk) (eq ▸ hn) else
      inv.pending_delay k (hSub k hk) ((cleanPend k hk eq) ▸ hn)⟩

/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_queue_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat =
      byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat =
      byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat ≤
      (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat)
    (delayPositive : rec ∈ keys → insPendingOf c' rec ≠ 0 → insDelayOf c pool ≠ 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' := by
  have different := inv.poolLive.ne_receipt ⟨a, old, owner, size, magic, rfl⟩
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k := by
    by_cases eq : k = rec
    · subst k
      refine ⟨?_, ?_⟩
      · rintro ⟨b, hb, _, _, _, binding⟩
        cases Option.some.inj (post.symm.trans hb)
        exact ⟨a, old, owner, size, magic, bindingEq.symm.trans binding⟩
      · rintro ⟨b, hb, _, _, _, binding⟩
        cases Option.some.inj (old.symm.trans hb)
        exact ⟨a', post, ownerEq.trans owner, sizeEq.trans size, magicEq.trans magic, bindingEq.trans binding⟩
    · exact clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  have shares (k : Pubkey) (hk : k ∈ keys) : insSharesOf c' k = insSharesOf c k := by
    by_cases eq : k = rec
    · subst k
      simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
        AgaveAuto.acctOrEmpty_eq_of_lookup post, sharesEq]
    · exact ins_shares_eq_clean inv frame hk eq
  refine insLedger_of_frame inv frame different
    ⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
      fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩
    (fun _ hk => hk) (sumMap_congr shares) (fun _ => by
      simpa only [insPendingOf, insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
        AgaveAuto.acctOrEmpty_eq_of_lookup post, sharesEq] using pending)
    delayPositive

/-- Changing only a receipt's timers and clearing its queue preserves every pool's ledger. -/
theorem ins_cancel_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (ownerEq : a'.owner = a.owner) (sizeEq : a'.data.size = a.data.size)
    (magicEq : byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0)
    (bindingEq : byteArrayReadPubkey a'.data InsRecOff.pool.toNat =
      byteArrayReadPubkey a.data InsRecOff.pool.toNat)
    (sharesEq : byteArrayReadU64 a'.data InsRecOff.shares.toNat =
      byteArrayReadU64 a.data InsRecOff.shares.toNat)
    (pending : byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat = 0)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead c' :=
  ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq
    (pending ▸ Nat.zero_le _) (fun _ nonzero => absurd (by
      simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending]
      rfl) nonzero) frame inv

private theorem ins_seed_frame {s t : SvmState} {buf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64}
    (valid : buf.toNat + 176 ≤ 2 ^ 64)
    (run : InsuranceModule.writeInsPoolPdaSeedsD buf mk cd dl bump tag s = .ok () t) :
    memEqOutside t.mem s.mem (inSpanNat buf 176) ∧ MathSpecs.StackStep s t 0 ∧ t.cpiHandler = s.cpiHandler := by
  unfold InsuranceModule.writeInsPoolPdaSeedsD InsuranceModule.writeInsPoolPdaSeeds
    InsuranceModule.writeInsPoolPdaSeeds5 at run
  svm_symexec +split run
  all_goals
    refine ⟨by svm_pres_close, hstack, ?_⟩
    first
    | solve
      | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
        rfl
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      rfl

private theorem ins_sys_cpi_core {progId : Pubkey} {system pool : AccountView}
    {mk cd dl : Ptr} (buf : Ptr) {bump : UInt8} {tag dLen : UInt64} (frameSz seedOff : UInt64)
    {opCode : UInt32} {poolSz : UInt64} {s s₄ t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (poolMem : SpanValid pool poolSz) (poolSzGe : 88 ≤ poolSz.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (prep4 : MemStackOr s s₄ (fun _ => False)) (sp4 : s₄.stackSp = buf)
    (hc4 : s₄.cpiHandler = s.cpiHandler)
    (bufHi : buf.toNat + frameSz.toNat ≤ STACK_MEM_HI.toNat)
    (seedFit : 124 ≤ seedOff.toNat ∧ seedOff.toNat + 176 ≤ frameSz.toNat)
    (op4 : s₄.readU32 (buf + 112) = opCode)
    (run : (do
      CPI.writeMeta (buf + 40) pool 1 1
      CPI.writeAccountInfo (buf + 56) pool
      CPI.writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) dLen
      InsuranceModule.writeInsPoolPdaSeedsD (buf + seedOff) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 56) 1 (buf + seedOff + 80) 1
      SolanaM.require (rc == 0) rc) s₄ = .ok () t) :
    ∃ (s₈ : SvmState) (proposed : Ptr → UInt8),
      let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + seedOff + 80) 1
        s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
        s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
        s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
      MemStackOr s s₈ (fun _ => False) ∧
      isSystemProgInv s₈.mem inv ∧
      memReadU32 s₈.mem inv.dataPtr = opCode ∧
      memReadU64 s₈.mem (inv.dataPtr + 4) = s₄.readU64 (buf + 112 + 4) ∧
      inv.dataLen = dLen ∧
      resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) pool] ∧
      defaultCpiHandler s₈.mem inv = (0, proposed) ∧
      (∀ x, t.mem x = if cpiAddrWritable s₈.mem proposed inv x (cpiModeOf s₈ inv) = true
        then proposed x else s₈.mem x) ∧
      t.stackSp = buf ∧ t.cpiHandler = s.cpiHandler := by
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨⟨⟩, s₅, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₆, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₇, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s₈, h8, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp5, hc5, _, _, mk5, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨sp6, hc6, _, _, _, _, _, _, _, _, _, fr6⟩ :=
    writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨sp7, hc7, _, _, pk7, mp7, ml7, dp7, dl7, fr7⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have fr5' : memEqOutside s₅.mem s₄.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s₆.mem s₅.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s₇.mem s₆.mem (inSpanNat buf 40) := fr7
  have sp7Eq : s₇.stackSp = buf := by rw [sp7, sp6, sp5, sp4]
  obtain ⟨sf8, st8, hc8⟩ := ins_seed_frame (by svm_frame_arith) h8
  have fr8 : memEqOutside s₈.mem s₇.mem (inSpanNat (buf + seedOff) 176) := sf8
  have fr4 : memEqOutside s₄.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
    fun x hx => prep4 x (fun h => h.elim (Nat.not_lt_of_ge (Nat.le_of_not_lt hx)) id)
  have prep : MemStackOr s s₈ (fun _ => False) := by svm_pres_close
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56)
    (.of_inAccMem (n := poolSz.toNat) ⟨poolMem.1, poolMem.2⟩ poolSzGe)
    (fun x hx => (by svm_frame_close : memEqOutside s₅.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat))
      x (Nat.not_lt.mpr hx))
  have infos := CpiInvokeAuto.infoCons (u := s₈) h6 (by svm_frame_arith) (by svm_frame_close) orig (n := 0) rfl
  obtain ⟨rc, u, invoke, guard⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rcZero, rfl⟩ := (require_ok_iff ..).mp guard
  have invoke0 := (beq_iff_eq.mp rcZero) ▸ invoke
  let inv := decodeCpiInvocation s₈.mem buf (buf + 56) 1 (buf + seedOff + 80) 1
    s₈.callerProgramId s₈.txDataAllocated s₈.callerSlotPrivileges
    s₈.slot s₈.epochStartTimestamp s₈.epoch s₈.leaderScheduleEpoch
    s₈.unixTimestamp s₈.rent s₈.callerSlotOrigDataLens
  have dataPtr : inv.dataPtr = buf + 112 :=
    (show s₈.readU64 (buf + 24) = s₇.readU64 (buf + 24) by svm_frame_close).trans dp7
  have systemKey : readPubkey s₈ system.keyPtr = systemProgId :=
    (prep.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId
  have invProgKey : readPubkey s₈ inv.progKeyPtr = systemProgId := by
    have pkEq : s₈.readU64 buf = system.keyPtr :=
      (show s₈.readU64 buf = s₇.readU64 buf by svm_frame_close).trans pk7
    simpa only [inv, decodeCpiInvocation, memReadU64_eq_readU64, pkEq] using systemKey
  have systemInv : isSystemProgInv s₈.mem inv :=
    (isSystemProgInv_iff_readPubkey s₈ inv).mpr invProgKey
  have handler : s₈.cpiHandler = s.cpiHandler := by rw [hc8, hc7, hc6, hc5, hc4]
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ invoke0
  have metadata := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ invoke0
  have hMLen : inv.metasLen = 1 :=
    (show s₈.readU64 (buf + 16) = s₇.readU64 (buf + 16) by svm_frame_close).trans ml7
  have hMPtrEq : inv.metasPtr = buf + 40 :=
    (show s₈.readU64 (buf + 8) = s₇.readU64 (buf + 8) by svm_frame_close).trans mp7
  have hMPtrNe0 : inv.metasPtr ≠ 0 := by
    have h40 : (buf + 40).toNat = buf.toNat + 40 := by svm_frame_arith
    have hz : (0 : UInt64).toNat = 0 := rfl
    intro h0
    have := congrArg UInt64.toNat (hMPtrEq.symm.trans h0)
    omega
  have hMeta0Key : memReadU64 s₈.mem inv.metasPtr = pool.keyPtr := by
    rw [hMPtrEq, memReadU64_eq_readU64]
    exact (show s₈.readU64 (buf + 40) = s₅.readU64 (buf + 40) by svm_frame_close).trans mk5
  have hResolved : resolveDefaultCpiInfos s₈.mem inv = some [expectedCpiInfo s (buf + 56) pool] :=
    resolveDefaultCpiInfos_metas1 s₈.mem inv (expectedCpiInfo s (buf + 56) pool) [] infos
      hMLen hMPtrNe0 (hMeta0Key.symm ▸ (memEq32_iff_readPubkey s₈ _ _).mpr rfl)
  refine ⟨s₈, proposed, prep, systemInv, ?_, ?_,
    (show s₈.readU64 (buf + 32) = s₇.readU64 (buf + 32) by svm_frame_close).trans dl7,
    hResolved, (policy.1 _ _ (Or.inr systemInv)).symm.trans (handler ▸ callback), writeback, ?_,
    metadata.2.2.2.2.2.2.2.2.trans handler⟩
  · rw [dataPtr, memReadU32_eq_readU32]
    exact (by svm_frame_close : s₈.readU32 (buf + 112) = s₄.readU32 (buf + 112)).trans op4
  · rw [dataPtr, memReadU64_eq_readU64]
    svm_frame_close
  · have sp8 : s₈.stackSp = s₇.stackSp :=
      UInt64.toNat_inj.mp (Nat.le_antisymm st8.2 (by simpa only [Nat.sub_zero] using st8.1))
    rw [metadata.1, sp8, sp7Eq]

private theorem writeback_memStackOr {s8 t : SvmState} {proposed : Ptr → UInt8}
    {inv : CpiInvocation} {W W' : Ptr → Prop}
    (writeback : ∀ x, t.mem x = if cpiAddrWritable s8.mem proposed inv x (cpiModeOf s8 inv) = true
      then proposed x else s8.mem x)
    (proposalFrame : memEqOutside proposed s8.mem W')
    (hSub : ∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨ W x) → ¬ W' x) :
    MemStackOr s8 t W := fun x hx => by
  rw [writeback x]
  split
  · exact proposalFrame x (hSub x hx)
  · rfl

private theorem bufHi_sub {p stk k : Ptr} (hk : k.toNat ≤ stk.toNat)
    (hi : stk.toNat ≤ STACK_MEM_HI.toNat) (hp : p = stk - k) :
    p.toNat + k.toNat ≤ STACK_MEM_HI.toNat := by
  rw [hp, u64_sub_toNat_noWrap hk]
  omega

private theorem ins_allocate_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 312) (poolMem : SpanValid pool 256) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size mk cd delay bump tag s =
      .ok () t) :
    MemStackOr s t (fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨
      inSpan pool.dataPtr InsPoolOff.size x) ∧ t.stackSp = s.stackSp - 312 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have poolHi : pool.toNat + 256 < 2 ^ 64 := poolMem.2
  unfold InsuranceModule.systemAllocateInsPoolSigned at run
  svm_symexec run 4
  have sp4 : s₄.stackSp = buf := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  have hc4 : s₄.cpiHandler = s.cpiHandler := by
    rw [hs₄, hs₃, hs₂, hs₁]
    rfl
  simp only [u64_add_0] at hs₃
  have op4 : s₄.readU32 (buf + 112) = 8 := by svm_frame_close
  have space4 : s₄.readU64 (buf + 112 + 4) = InsPoolOff.size := by svm_frame_close
  obtain ⟨s8, proposed, prep, systemInv, op, space, dataLen, infos, canonical, writeback, spEq, hcEq⟩ :=
    ins_sys_cpi_core buf 312 128 policy poolMem (by decide) sysMem sysId (by svm_pres_close) sp4 hc4
      (bufHi_sub (by exact room.1) room.2 hbuf) ⟨by decide, by decide⟩ op4 run
  rw [space4] at space
  obtain ⟨_, _, _, _, _, _, _, proposalFrame⟩ := defaultCpiHandler_systemAllocate_frame_ok
    s8.mem proposed _ _ [] systemInv (by
      rw [dataLen]
      decide) op infos
    (by
      change (buf + 56 + 16).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      change (pool + 72 + 8).toNat + 8 ≤ 2 ^ 64
      svm_frame_arith)
    (by
      rw [space]
      have pd := dataPtr_toNat_of_lt (a := pool) (by omega)
      change (AccountView.dataPtr pool).toNat + 168 ≤ 2 ^ 64
      rw [pd]
      omega)
    canonical
  simp only [u64_add_assoc, UInt64.reduceAdd] at space proposalFrame
  simp only [space, expectedCpiInfo] at proposalFrame
  have cpiFrame := writeback_memStackOr
    (W := fun x => inSpan (pool + ABI.accDataLenOffset) 8 x ∨ inSpan pool.dataPtr InsPoolOff.size x)
    writeback proposalFrame fun x hx => by
      rintro (scratch | length | data)
      · have low : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt (fun h => hx (Or.inl h))
        have ptr : (buf + 72).toNat = buf.toNat + 72 := by svm_frame_arith
        unfold inSpan at scratch
        simp only [u64_add_assoc, UInt64.reduceAdd] at scratch
        rw [ptr] at scratch
        change _ ∧ x.toNat < buf.toNat + 72 + 8 at scratch
        omega
      · exact hx (Or.inr (Or.inl (by
          simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl] using length)))
      · exact hx (Or.inr (Or.inr data))
  exact ⟨MemStackOr.stack_then prep cpiFrame, spEq.trans hbuf, hcEq⟩

private theorem ins_assign_frame {progId : Pubkey} {system pool : AccountView}
    {mk cd newOwner : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (policy : CpiPolicyAgave progId s.cpiHandler)
    (room : MathSpecs.StackRoom s 336) (poolMem : SpanValid pool 88) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : InsuranceModule.systemAssignInsPoolSigned system pool newOwner mk cd delay bump tag s =
      .ok () t) :
    MemStackOr s t (inSpan pool.ownerPtr 32) ∧ t.stackSp = s.stackSp - 336 ∧
      t.cpiHandler = s.cpiHandler := by
  have stackHi := room.2
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  unfold InsuranceModule.systemAssignInsPoolSigned at run
  svm_symexec run 4
  have sp4 : s₄.stackSp = buf := by
    rw [PeelFrameAuto.pubkeyCopy_stackSp hcopy, hs₃, hs₂, hs₁]
    rfl
  have hc4 : s₄.cpiHandler = s.cpiHandler := by
    unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at hcopy
    simp only [Bind.bind, SolanaM.bind] at hcopy
    cases hcopy
    rw [hs₃, hs₂, hs₁]
    rfl
  simp only [u64_add_0] at hs₃
  have op4 : s₄.readU32 (buf + 112) = 1 := by svm_frame_close
  obtain ⟨s8, proposed, prep, systemInv, op, _, dataLen, infos, canonical, writeback, spEq, hcEq⟩ :=
    ins_sys_cpi_core buf 336 152 policy poolMem (by decide) sysMem sysId (by svm_pres_close) sp4 hc4
      (bufHi_sub (by exact room.1) room.2 hbuf) ⟨by decide, by decide⟩ op4 run
  have assigned := defaultCpiHandler_systemAssign_exact_ok s8.mem proposed _ _ [] systemInv
    (by
      rw [dataLen]
      decide) op infos canonical
  have proposalFrame : memEqOutside proposed s8.mem (inSpanNat pool.ownerPtr 32) := by
    rcases assigned with same | changed
    · rw [same.2]
      exact fun _ _ => rfl
    · exact changed.2.2.2.2
        (poolMem.field_noWrap (by decide : (40 : UInt64).toNat + (32 : UInt64).toNat ≤ 88)).2.1
  exact ⟨MemStackOr.stack_then prep
    (writeback_memStackOr writeback proposalFrame fun _ hx hit => hx (Or.inr hit)),
    spEq.trans hbuf, hcEq⟩

private theorem optional_u64 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (run : (if cond then loadU64 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, SvmPeel.bind_loadU64_ok run⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩

private theorem optional_u8 {β : Type} {s t : SvmState} {cond : Prop} [Decidable cond]
    {p : Ptr} {off : UInt64} {f : UInt8 → SolanaM β} {r : β}
    (run : (if cond then loadU8 p off >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ v, f v s = .ok r t := by
  by_cases hc : cond
  · simp only [hc, ite_true] at run
    exact ⟨_, SvmPeel.bind_loadU8_ok run⟩
  · exact ⟨0, by simpa only [hc, ite_false, pure_bind] using run⟩

private def ins_fill (pool market dex mint core : AccountView) (bump kind : UInt8)
    (cooldown delay marketId : UInt64) : SolanaM Unit := do
  let data := pool.dataPtr
  CPI.zeroWords data 0 (InsPoolOff.size >>> 3)
  storeU32 data InsPoolOff.magic MAGIC_INS_POOL
  storeU8 data InsPoolOff.bump bump
  storeU8 data InsPoolOff.poolKind kind
  storeU64 data InsPoolOff.cooldownSlots cooldown
  storeU64 data InsPoolOff.totalShares 0
  storeU64 data InsPoolOff.withdrawDelaySlots delay
  storeU64 data InsPoolOff.marketId marketId
  pubkeyCopy (data + InsPoolOff.percolatorProg) core.keyPtr
  pubkeyCopy (data + InsPoolOff.dex) dex.keyPtr
  pubkeyCopy (data + InsPoolOff.market) market.keyPtr
  pubkeyCopy (data + InsPoolOff.quoteMint) mint.keyPtr
  log64 EVT_INS_INIT cooldown bump.toUInt64 delay 0

private theorem ins_fill_frame {pool market dex mint core : AccountView} {bump kind : UInt8}
    {cooldown delay marketId : UInt64} {s t : SvmState} (valid : SpanValid pool.dataPtr InsPoolOff.size)
    (run : ins_fill pool market dex mint core bump kind cooldown delay marketId s = .ok () t) :
    MemStackOr s t (inSpan pool.dataPtr InsPoolOff.size) ∧
      t.readU32 (pool.dataPtr + InsPoolOff.magic) = MAGIC_INS_POOL := by
  unfold ins_fill at run
  svm_symexec run
  exact ⟨by svm_pres_close, by svm_pres_close⟩

private theorem strict7_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool payer market dex mint core system : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok
        (pool, payer, market, dex, mint, core, system, slice, pid)
        (serializeTxWithCpi c metas signers ix progId hCpi)) :
    ∃ b : TxSlotBundle c metas signers ix progId 7,
      (∀ i, b.nonDup i = true) ∧ pool = b.slotPtr 0 ∧ payer = b.slotPtr 1 ∧ system = b.slotPtr 6 := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, _, _, rfl, _, _, nd0, nd1, nd2, nd3, nd4, nd5, nd6⟩ :=
    valid.parseStrict7_ok parsed
  obtain ⟨b, nd⟩ := strict_bundle_exists bounds 7 count
    (fun i => match i with
      | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3
      | ⟨4, _⟩ => nd4 | ⟨5, _⟩ => nd5 | ⟨6, _⟩ => nd6)
  exact ⟨b, nd, rfl, rfl, rfl⟩

private theorem init_key_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 7) (nd : ∀ i, b.nonDup i = true)
    {s u : SvmState} (fr : MemStackOr s u (b.inDirtySlots [0, 1])) :
    accKey u (b.slotPtr 6) = accKey s (b.slotPtr 6) := by
  have kept := (b.slot_unchanged_of_memStackOr fr (nd 6) (by decide)).1
  have valid := (b.slot_spanValid (nd 6)).2
  have sz := (b.slot_info (nd 6)).2.1
  exact (kept.readPubkey valid (off := ABI.accKeyOffset) (by
    change 8 + 32 ≤ (UInt64.ofNat (88 + (b.acct 6).data.size)).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega)).symm

private theorem stackRoom_sub {s u : SvmState} {need k next : Nat}
    (room : MathSpecs.StackRoom s need) (hsp : u.stackSp = s.stackSp - UInt64.ofNat k)
    (hk : k ≤ need) (hnext : next + k ≤ need) : MathSpecs.StackRoom u next := by
  have hk64 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by
    have := s.stackSp.toNat_lt
    have := room.1
    change k < 2 ^ 64
    omega)
  have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := UInt64.ofNat k)
    (Nat.le_trans (by
      rw [hk64]
      exact hk) room.1)
  unfold MathSpecs.StackRoom at room ⊢
  rw [hsp, sub, hk64]
  exact ⟨by omega, Nat.le_trans (Nat.sub_le _ _) room.2⟩

private theorem ins_init_split {input : Ptr} {s t : SvmState}
    (run : InsuranceModule.handleInitPool input s = .ok () t) :
    ∃ (pool payer market dex mint core system : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, market, dex, mint, core, system, ix, pid) s ∧
      s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0 ∧ accKey s system = systemProgId ∧
      s.readU64 (pool + ABI.accDataLenOffset) = 0 ∧
      ∃ (delay : UInt64) (kind : UInt8) (top allocated assigned : SvmState),
        (if s.readU64 (pool + ABI.accLamportsOffset) < s.readU64 (ix.ptr + 10) then
          CPI.systemTransfer system payer pool
            (s.readU64 (ix.ptr + 10) - s.readU64 (pool + ABI.accLamportsOffset)) s = .ok () top
        else top = s) ∧
        InsuranceModule.systemAllocateInsPoolSigned system pool InsPoolOff.size market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) top = .ok () allocated ∧
        InsuranceModule.systemAssignInsPoolSigned system pool pid market.keyPtr (ix.ptr + 2)
          delay (s.readU8 (ix.ptr + 1)) (poolTag kind) allocated = .ok () assigned ∧
        ins_fill pool market dex mint core (s.readU8 (ix.ptr + 1)) kind
          (s.readU64 (ix.ptr + 2)) delay (s.readU64 (market.dataPtr + MktOff.marketId)) assigned = .ok () t := by
  unfold InsuranceModule.handleInitPool at run
  svm_symexec run
  obtain ⟨delay, run⟩ := optional_u64 run
  obtain ⟨kind, run⟩ := optional_u8 run
  svm_symexec run
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hreq_2, hsysProg,
    hreq_10, delay, kind, ?_⟩
  split at run
  · rename_i hc
    obtain ⟨⟨⟩, top, transfer, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨top, allocated, assigned, by simpa only [hc, ite_true] using transfer, allocate, assign, fill⟩
  · rename_i hc
    obtain ⟨⟨⟩, allocated, allocate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, assigned, assign, fill⟩ := (bind_ok_iff ..).mp run
    exact ⟨s, allocated, assigned, by simp only [hc, ite_false], allocate, assign, fill⟩

private theorem ins_init_commit_effect {progId trackedPool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (run : InsuranceModule.handleInitPool ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    ∃ fresh, (c.acctOrEmpty fresh).data.size = 0 ∧
      (¬ InsRecBound progId trackedPool (commitTx c metas signers t) fresh) ∧
      AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = fresh) := by
  obtain ⟨pool, payer, market, dex, mint, core, system, slice, pid, parsed, writableGuard, sysId, empty,
    delay, kind, top, allocated, assigned, topup, allocate, assign, fill⟩ := ins_init_split run
  obtain ⟨b, nd, rfl, rfl, rfl⟩ := strict7_bundle bounds parsed
  have room : MathSpecs.StackRoom (serializeTxWithCpi c metas signers ix progId hCpi) 848 :=
    cpi_stackRoom (by decide)
  have header (i : Fin 7) : SpanValid (b.slotPtr i.val) 88 := slot_pfx_span b (nd i) 88 (by decide)
  have poolMem : SpanValid (b.slotPtr 0) 256 := slot_pfx_span b (nd 0) 256 (by decide)
  have dSz : (168 : UInt64).toNat ≤ (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat := by
    change 168 ≤ _ + 10240
    omega
  have wDat0 := FrameAuto.slot_data_span (b := b) (i := 0) (nd 0) dSz
  have poolData : SpanValid (b.dataPtr 0) InsPoolOff.size := FrameAuto.slot_spanValid wDat0 (nd 0)
  let W := fun x => b.inDirtySlots [0] x ∨ inSpan (b.slotPtr 1 + ABI.accLamportsOffset) 8 x
  have inSlot {i : Fin 7} (p w : UInt64) (fit : FrameAuto.WithinSlot b i p w) {x : Ptr} (hx : inSpan p w x) :
      b.inDirtySlots [i.val] x :=
    ⟨i, List.mem_singleton.mpr rfl, nd i, Nat.le_trans fit.1 hx.1, Nat.lt_of_lt_of_le hx.2 fit.2⟩
  have to01 {x : Ptr} (hx : W x) : b.inDirtySlots [0, 1] x := by
    rcases hx with ⟨i, hi, hn, lo, lt⟩ | lam1
    · exact ⟨i, (List.mem_singleton.mp hi) ▸ (by decide : (0 : Nat) ∈ [0, 1]), hn, lo, lt⟩
    · have w1 := within_slot_hdr b (nd 1) ABI.accLamportsOffset 8 (by decide)
      exact ⟨1, by decide, nd 1, Nat.le_trans w1.1 lam1.1, Nat.lt_of_lt_of_le lam1.2 w1.2⟩
  have topEffect : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) top W ∧
      MathSpecs.StackRoom top 648 ∧ top.cpiHandler = hCpi := by
    split at topup
    · have hKey10 : accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 1) ≠
          accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0) := by
        rw [serializeTxWithCpi_accKey, serializeTxWithCpi_accKey]
        intro he
        exact b.key_ne (by decide : (1 : Fin 7) ≠ 0) (nd 1) (nd 0)
          ((b.slot_info (nd 1)).2.2.2.1.symm.trans (he.trans (b.slot_info (nd 0)).2.2.2.1))
      obtain ⟨stackEq, hc, _, _, _, _, _, _, _, _, _, fr⟩ := systemTransfer_ok policy rfl
        (Nat.le_trans (by decide) room.1) room.2 (b.slot_info (nd 6)).1 (Nat.le_of_lt (header 6).2)
        sysId (b.slot_info (nd 1)).1 (Nat.le_of_lt (header 1).2) (b.slot_info (nd 0)).1
        (Nat.le_of_lt (header 0).2)
        (FrameAuto.slots_disjoint (within_slot_hdr b (nd 1) ABI.accLamportsOffset 8 (by decide))
          (within_slot_hdr b (nd 0) ABI.accLamportsOffset 8 (by decide)) (by decide) (nd 1) (nd 0)) hKey10 topup
      exact ⟨fr.weaken fun _ h =>
        h.elim Or.inr fun h0 => Or.inl
          (inSlot (b.slotPtr 0 + ABI.accLamportsOffset) 8
            (within_slot_hdr b (nd 0) ABI.accLamportsOffset 8 (by decide)) h0),
        stackRoom_sub room stackEq (by decide) (by decide), hc⟩
    · subst top
      exact ⟨MemStackOr.refl _ _, ⟨Nat.le_trans (by decide) room.1, room.2⟩, rfl⟩
  obtain ⟨topW, topRoom, topHandler⟩ := topEffect
  have sysTop := (init_key_frame b nd (topW.weaken fun _ h => to01 h)).trans sysId
  obtain ⟨allocFrame, allocSp, allocHandler⟩ := ins_allocate_frame (topHandler ▸ policy)
    ⟨Nat.le_trans (by decide) topRoom.1, topRoom.2⟩ poolMem (header 6) sysTop allocate
  have sAlloc := topW.trans_same (allocFrame.weaken fun _ hit =>
    Or.inl (hit.elim
      (inSlot (b.slotPtr 0 + ABI.accDataLenOffset) 8 (within_slot_hdr b (nd 0) ABI.accDataLenOffset 8 (by decide)))
      (inSlot (b.dataPtr 0) InsPoolOff.size wDat0)))
  have sysAllocated := (init_key_frame b nd (sAlloc.weaken fun _ h => to01 h)).trans sysId
  obtain ⟨assignFrame, _, _⟩ := ins_assign_frame ((allocHandler.trans topHandler) ▸ policy)
    (stackRoom_sub topRoom allocSp (by decide) (by decide)) (header 0) (header 6) sysAllocated assign
  obtain ⟨fillFrame, magic⟩ := ins_fill_frame poolData fill
  have allFrame : MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t W := (sAlloc.trans_same
    (assignFrame.weaken fun _ h => Or.inl (inSlot (b.slotPtr 0 + ABI.accOwnerOffset) 32
      (within_slot_hdr b (nd 0) ABI.accOwnerOffset 32 (by decide)) h))).trans_same
    (fillFrame.weaken fun _ h => Or.inl (inSlot (b.dataPtr 0) InsPoolOff.size wDat0 h))
  have avoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.key 0) W :=
    (AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (slots := [0])
      (dirty := fun k => k = b.key 0) fun i hi =>
        congrArg b.key (Fin.ext (List.mem_singleton.mp hi))).union (TypedSimpleWire.lamports_avoid b (nd 1))
  have wrPre : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← SlotFrameAuto.readCpi SvmState.readU8 b (b.slotPtr 0 + ABI.accIsWritableOffset)
      (hCpi := hCpi)]
    exact writableGuard
  have writable : metaIsWritable metas (b.key 0) = true :=
    (b.slot_info (nd 0)).2.2.2.2.2.2.2.2.1.mp wrPre
  have initialSize : (b.acct 0).data.size = 0 := by
    have lenEq := (b.slot_info (nd 0)).2.2.2.2.2.2.1
    simp only [Fin.val_zero] at lenEq
    have sizeBound := bounds.2.1 (b.accMeta 0)
      (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen))
    change (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at sizeBound
    have natLen := congrArg UInt64.toNat
      ((SlotFrameAuto.readCpi SvmState.readU64 b (b.slotPtr 0 + ABI.accDataLenOffset)).symm.trans empty)
    rwa [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at natLen
  refine ⟨b.key 0, initialSize, ?_, AgaveAuto.accountFrame_of_avoid bounds rfl allFrame avoid⟩
  rintro ⟨a, post, _, size, receiptMagic, _⟩
  have read := commitTx_slot_readU32 c metas signers t
    (j := 0) (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) rfl (b.hNonDup 0 (nd 0)) writable post
    0 (size ▸ by decide) (by
      change (b.dataPtr 0).toNat + a.data.size < 2 ^ 64
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : insReceiptLayout.size ≤
        InsPoolOff.size.toNat) _) poolData.2)
  have poolMagic : byteArrayReadU32 a.data 0 = MAGIC_INS_POOL := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, InsPoolOff.magic] using read.trans magic
  exact (by decide : MAGIC_INS_POOL ≠ MAGIC_INS_RECPT) (poolMagic ▸ receiptMagic)

/-- Initializing an empty account frames every pre-existing live pool and receipt. -/
theorem ins_init_ledger {progId pool fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (empty : (c.acctOrEmpty fresh).data.size = 0)
    (noReceipt : ¬ InsRecBound progId pool c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : InsShareLedgerInv progId pool keys dead c) : InsShareLedgerInv progId pool keys dead c' := by
  have notReceipt : ¬ InsRecBound progId pool c fresh := fun ⟨a, old, _, size, _, _⟩ => by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
    exact (by decide : InsRecOff.size.toNat ≠ 0) empty
  have different : pool ≠ fresh := fun eq => by
    obtain ⟨pa, hpa, _, ps, _⟩ := inv.poolLive
    rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup hpa] at empty
    change pa.data.size = 168 at ps
    omega
  have equiv (k : Pubkey) : InsRecBound progId pool c' k ↔ InsRecBound progId pool c k :=
    if eq : k = fresh then eq ▸ iff_of_false noReceipt notReceipt
    else clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame eq
  refine insLedger_of_frame inv frame different
    ⟨inv.receipts.nodup, fun k hk => (equiv k).mpr (inv.receipts.sound k hk),
      fun k hk => inv.receipts.complete k ((equiv k).mp hk)⟩
    (fun _ hk => hk)
    (sumMap_congr fun k hk => ins_shares_eq_clean inv frame hk (fun h => notReceipt (h ▸ inv.receipts.sound k hk)))
    (fun hf => False.elim (notReceipt (inv.receipts.sound _ hf)))
    (fun hf _ => False.elim (notReceipt (inv.receipts.sound _ hf)))

private theorem ins_dispatch_peel {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (run : InsuranceModule.dispatch input s = .ok () t) :
    (if s.readU8 ix.ptr == 0 then InsuranceModule.handleInitPool input
     else if s.readU8 ix.ptr == 1 then InsuranceModule.handleDeposit input
     else if s.readU8 ix.ptr == 2 then InsuranceModule.handleWithdraw input
     else if s.readU8 ix.ptr == 3 then InsuranceModule.handleCloseReceipt input
     else if s.readU8 ix.ptr == 4 then InsuranceModule.handleRequestWithdraw input
     else if s.readU8 ix.ptr == 5 then InsuranceModule.handleCancelWithdraw input
     else SolanaM.fail PErr.invalidInstruction) s = .ok () t := by
  unfold InsuranceModule.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  simpa [u64_add_0] using tail

private theorem ins_compiled_op_elim {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {op : UInt8} {handler : Ptr → SolanaM Unit}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op)
    (dispatchRun : ∀ {n first slice pid s t},
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, slice, pid) s →
      s.readU8 slice.ptr = op → InsuranceModule.dispatch ACC_MEM_LO s = .ok () t →
      handler ACC_MEM_LO s = .ok () t)
    {P : Chain → Prop} (hErr : P c)
    (hOk : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      P (commitTx c metas signers t)) :
    P (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact hErr
  | ok result t =>
    cases result
    exact hOk t (dispatchRun parsed read run)

/-- Successful dispatch of opcode 0 reaches exactly the initialization handler. -/
theorem ins_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleInitPool input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run

/-- Op 0 leaves every existing pool ledger intact, with the same keys and exact dead shares. -/
theorem ins_compiled_init_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_init_run p op r) inv
    fun _ selected =>
      let ⟨_, empty, noReceipt, frame⟩ := ins_init_commit_effect (trackedPool := pool) bounds policy selected
      ins_init_ledger empty noReceipt frame inv

private theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (zero : f k = 0) : ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons a tail ih =>
    by_cases eq : a = k
    · simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, zero, Nat.zero_add, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr eq, ite_true, List.map_cons, List.sum_cons, ih]

/-- Closing a zero-share receipt removes exactly that key and keeps the exact dead-share amount. -/
theorem ins_close_ledger {progId pool rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a a' : ChainAcct} (old : c.accts rec = some a) (post : c'.accts rec = some a')
    (owner : a.owner = progId) (size : a.data.size = InsRecOff.size.toNat)
    (magic : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT)
    (zero : byteArrayReadU64 a.data InsRecOff.shares.toNat = 0)
    (closed : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec))
    (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool (keys.filter (fun x => x != rec)) dead c' ∧
      (byteArrayReadPubkey a.data InsRecOff.pool.toNat ≠ pool →
        keys.filter (fun x => x != rec) = keys) := by
  have different := inv.poolLive.ne_receipt ⟨a, old, owner, size, magic, rfl⟩
  have retired : ¬ InsRecBound progId pool c' rec := fun ⟨b, hb, _, _, m, _⟩ => by
    cases Option.some.inj (post.symm.trans hb)
    exact (by decide : MAGIC_CLOSED ≠ MAGIC_INS_RECPT) (closed ▸ m)
  have shares (k : Pubkey) (member : k ∈ keys.filter (fun x => x != rec)) :
      insSharesOf c' k = insSharesOf c k :=
    let ⟨mem, neq⟩ := List.mem_filter.mp member
    ins_shares_eq_clean inv frame mem (bne_iff_ne.mp neq)
  have zeroShares : insSharesOf c rec = 0 := by
    simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero, UInt64.reduceToNat]
  refine ⟨insLedger_of_frame inv frame different
    (inv.receipts.close retired (fun k clean => clean_receipt_iff (by decide : 0 < insReceiptLayout.size) frame clean))
    (fun _ hk => (List.mem_filter.mp hk).1)
    ((sumMap_congr shares).trans (sumMap_filter_zero zeroShares))
    (fun hr => absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hr).2))
    (fun hr _ => absurd rfl (bne_iff_ne.mp (List.mem_filter.mp hr).2)), fun otherPool =>
      List.filter_eq_self.mpr fun k member => bne_iff_ne.mpr fun eq => by
        obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec (eq ▸ member)
        cases Option.some.inj (old.symm.trans hb)
        exact otherPool binding⟩

/-- Successful dispatch of opcode 3 reaches exactly the close handler. -/
theorem ins_dispatch_close_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 3) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCloseReceipt input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run

/-- Op 3 preserves the ledger, removing only a successfully closed zero-share receipt. -/
theorem ins_compiled_close_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', (keys' = keys ∨ ∃ rec, insSharesOf c rec = 0 ∧
      keys' = keys.filter (fun x => x != rec) ∧ (¬ InsRecBound progId pool c rec → keys' = keys)) ∧
      InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim (P := fun c' => ∃ keys',
      (keys' = keys ∨ ∃ rec, insSharesOf c rec = 0 ∧
        keys' = keys.filter (fun x => x != rec) ∧ (¬ InsRecBound progId pool c rec → keys' = keys)) ∧
      InsShareLedgerInv progId pool keys' dead c')
    bounds nonempty opcode (fun p op r => ins_dispatch_close_run p op r)
    ⟨keys, Or.inl rfl, inv⟩ fun _ selected => by
      obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ :=
        ins_close_commit_effect bounds selected
      obtain ⟨ledger, other⟩ := ins_close_ledger old post owner size magic zero closed frame inv
      exact ⟨_, Or.inr ⟨rec, by simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero,
        UInt64.reduceToNat], rfl, fun absent => other (fun b => absent ⟨a, old, owner, size, magic, b⟩)⟩,
        ledger⟩

/-- Successful dispatch of opcode 5 reaches exactly the cancellation handler. -/
theorem ins_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleCancelWithdraw input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run

/-- Op 5 preserves the complete share ledger, with the same keys and exact dead-share slack. -/
theorem ins_compiled_cancel_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_cancel_run p op r) inv
    fun _ selected =>
      let ⟨_, _, _, old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
        sharesEq, pending, frame, _⟩ := ins_cancel_commit_effect bounds selected
      ins_cancel_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending frame inv

/-- Successful dispatch of opcode 4 reaches exactly the request handler. -/
theorem ins_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : InsuranceModule.dispatch input s = .ok () t) :
    InsuranceModule.handleRequestWithdraw input s = .ok () t := by
  simpa [opcode] using ins_dispatch_peel parsed run

private theorem peek_readonly {input : Ptr} {s t : SvmState} {v : UInt8}
    (run : InsuranceModule.peekPoolKind input s = .ok v t) : t = s := by
  unfold InsuranceModule.peekPoolKind at run
  svm_symexec run
  split at run
  · svm_symexec run
    exact hpost
  · cases run
    rfl

/-- Op 4 preserves every pool ledger with exactly the same keys and dead-share slack. -/
theorem ins_compiled_request_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    InsShareLedgerInv progId pool keys dead
      (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) :=
  ins_compiled_op_elim bounds nonempty opcode (fun p op r => ins_dispatch_request_run p op r) inv
    fun _ selected => by
      obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
      cases peek_readonly peek
      obtain ⟨rec, a, a', old, post, owner, size, magic, ownerEq, sizeEq, magicEq, bindingEq,
        sharesEq, pending, delay, frame, _, _⟩ := ins_request_commit_effect bounds handler
      refine ins_queue_ledger old post owner size magic ownerEq sizeEq magicEq bindingEq sharesEq pending
        (fun bound _ => by
          obtain ⟨b, hb, _, _, _, binding⟩ := inv.receipts.sound rec bound
          cases Option.some.inj (old.symm.trans hb)
          exact Nat.ne_of_gt (binding ▸ delay))
        frame inv

/-- The strict compiled-step relation admits cancellation and invalid instructions,
    and both preserve the ledger with exactly the same keys and dead-share amount. -/
theorem ins_noSelf_cancel_or_invalid_preserves {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (tokenDistinct : progId ≠ splTokenProgId)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ 6 ≤ (byteArrayRead ix 0).toNat)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let c' := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    InsCompiledStepNoSelf progId c c' ∧ InsShareLedgerInv progId pool keys dead c' := by
  refine ⟨.execute c metas signers ix hCpi bounds env tokenDistinct, ?_⟩
  rcases opcode with short | cancel | unsupported
  · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  · by_cases short : ix.size = 0
    · rw [ins_compiled_invalid_eq bounds (Or.inl short)]
      exact inv
    · exact ins_compiled_cancel_preserves bounds (by omega) cancel inv
  · rw [ins_compiled_invalid_eq bounds (Or.inr unsupported)]
    exact inv

/-- Commit frames give exact aggregate queue accounting, including targets outside the tracked pool. -/
theorem insPendingSum_accountFrame {progId pool : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat} {rec : Pubkey}
    (inv : InsShareLedgerInv progId pool keys dead c)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = rec)) :
    insPendingSum c' keys + (if rec ∈ keys then insPendingOf c rec else 0) =
      insPendingSum c keys + (if rec ∈ keys then insPendingOf c' rec else 0) := by
  apply insPendingSum_delta inv.receipts.nodup
  intro k hk different
  obtain ⟨a, old, _⟩ := inv.receipts.sound k hk
  obtain ⟨b, post, _, data, _⟩ := frame.present k a different old
  unfold insPendingOf
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup old, AgaveAuto.acctOrEmpty_eq_of_lookup post, data]

/-- A queue account frame preserves every other account's interpreted pending word. -/
theorem insPendingOf_accountFrame {c post : Chain} {rec k : Pubkey}
    (frame : AgaveAuto.AccountFrame c post (fun x => x = rec)) (different : k ≠ rec) :
    insPendingOf post k = insPendingOf c k := by
  cases old : c.accts k with
  | some a =>
    obtain ⟨a', lookup, _, data, _⟩ := frame.present k a different old
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup old,
      AgaveAuto.acctOrEmpty_eq_of_lookup lookup, data]
  | none =>
    cases lookup : post.accts k with
    | none => simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
    | some a =>
      have empty := (frame.absent k different old a lookup).2
      simp only [insPendingOf, Chain.acctOrEmpty, old, lookup]
      simp [byteArrayReadU64, byteArrayReadU32, byteArrayRead, empty]

/-- Initialization frames every listed receipt, so the aggregate queue is unchanged. -/
theorem ins_compiled_init_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys =
      insPendingSum c keys :=
  ins_compiled_op_elim (P := fun c' => insPendingSum c' keys = insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_init_run p op r) rfl
    fun _ selected => by
      obtain ⟨fresh, empty, _, frame⟩ := ins_init_commit_effect (trackedPool := pool) bounds policy selected
      refine sumMap_congr fun k member => insPendingOf_accountFrame frame fun eq => ?_
      obtain ⟨a, old, _, size, _⟩ := inv.receipts.sound k member
      rw [← eq, AgaveAuto.acctOrEmpty_eq_of_lookup old, size] at empty
      contradiction

/-- Close removes a zero-pending receipt and preserves the aggregate on the remaining keys. -/
theorem ins_compiled_close_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 3) (inv : InsShareLedgerInv progId pool keys dead c) :
    ∃ keys', InsShareLedgerInv progId pool keys' dead
        (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) ∧
      insPendingSum (executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi) keys' =
        insPendingSum c keys :=
  ins_compiled_op_elim (P := fun c' =>
      ∃ keys', InsShareLedgerInv progId pool keys' dead c' ∧ insPendingSum c' keys' = insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_close_run p op r)
    ⟨keys, inv, rfl⟩ fun _ selected => by
      obtain ⟨rec, a, a', old, post, owner, size, magic, zero, closed, frame⟩ :=
        ins_close_commit_effect bounds selected
      refine ⟨keys.filter (fun x => x != rec),
        (ins_close_ledger old post owner size magic zero closed frame inv).1, ?_⟩
      unfold insPendingSum
      rw [sumMap_congr fun k member =>
        insPendingOf_accountFrame frame (bne_iff_ne.mp (List.mem_filter.mp member).2)]
      by_cases member : rec ∈ keys
      · have shares : insSharesOf c rec = 0 := by
          simp only [insSharesOf, AgaveAuto.acctOrEmpty_eq_of_lookup old, zero, UInt64.reduceToNat]
        exact sumMap_filter_zero (Nat.eq_zero_of_le_zero (shares ▸ inv.pending_le rec member))
      · have flt : keys.filter (fun x => x != rec) = keys :=
          List.filter_eq_self.mpr fun k hk => bne_iff_ne.mpr fun eq => member (eq ▸ hk)
        rw [flt]

/-- Successful requests bind the actual receipt and the exact instruction amount, including other pools. -/
theorem ins_compiled_request_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {kind : UInt8} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleRequestWithdrawK kind ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[1]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
        insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, _, _, frame, target, amount⟩ :=
    ins_request_commit_effect bounds run
  have exactAmount : insPendingOf (commitTx c metas signers t) receiptKey = (byteArrayReadU64 ix 1).toNat := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, amount]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, exactAmount, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [exactAmount] using insPendingSum_accountFrame inv frame

/-- Successful cancellation binds metadata slot zero and removes exactly its old pending amount. -/
theorem ins_compiled_cancel_pendingSum {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : InsShareLedgerInv progId pool keys dead c) :
    let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
    (metas[0]?).map TxAccMeta.key = some receiptKey ∧
      insPendingOf (commitTx c metas signers t) receiptKey = 0 ∧
      (∀ k, k ≠ receiptKey → insPendingOf (commitTx c metas signers t) k = insPendingOf c k) ∧
      insPendingSum (commitTx c metas signers t) keys +
        (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) = insPendingSum c keys := by
  obtain ⟨receiptKey, a, a', _, post, _, _, _, _, _, _, _, _, pending, frame, target⟩ :=
    ins_cancel_commit_effect bounds run
  have zero : insPendingOf (commitTx c metas signers t) receiptKey = 0 := by
    simp only [insPendingOf, AgaveAuto.acctOrEmpty_eq_of_lookup post, pending, UInt64.reduceToNat]
  dsimp only
  rw [target]
  dsimp only [Option.getD]
  refine ⟨rfl, zero, fun k different => insPendingOf_accountFrame frame different, ?_⟩
  simpa only [zero, ite_self, Nat.add_zero] using insPendingSum_accountFrame inv frame

private theorem ins_dispatch_match_elim {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {op : UInt8} {handler : Ptr → SolanaM Unit}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op)
    (dispatchRun : ∀ {n first slice pid s t},
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, first, slice, pid) s →
      s.readU8 slice.ptr = op → InsuranceModule.dispatch ACC_MEM_LO s = .ok () t →
      handler ACC_MEM_LO s = .ok () t)
    {Q : Chain → Prop}
    (hOk : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      Q (commitTx c metas signers t)) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ => Q post := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact ⟨rfl, rfl⟩
  | ok result t =>
    cases result
    exact hOk t (dispatchRun parsed read run)

/-- Request dispatch either rolls back completely or satisfies exact target and amount accounting. -/
theorem ins_compiled_request_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 4) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        insPendingOf post receiptKey = (byteArrayReadU64 ix 1).toNat ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0) :=
  ins_dispatch_match_elim
    (Q := fun post =>
      let receiptKey := ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[1]?).map TxAccMeta.key = some receiptKey ∧
        insPendingOf post receiptKey = (byteArrayReadU64 ix 1).toNat ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys + (if receiptKey ∈ keys then (byteArrayReadU64 ix 1).toNat else 0))
    bounds nonempty opcode (fun p op r => ins_dispatch_request_run p op r)
    fun _ selected => by
      obtain ⟨kind, u, peek, handler⟩ := (bind_ok_iff ..).mp selected
      cases peek_readonly peek
      exact ins_compiled_request_pendingSum bounds handler inv

/-- Cancellation dispatch either rolls back or clears the actual target, framing every other word. -/
theorem ins_compiled_cancel_pendingSum_delta {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : InsShareLedgerInv progId pool keys dead c) :
    let post := executeChainTxnWithCpi c progId InsuranceModule.dispatch metas signers ix hCpi
    match InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
    | .err _ _ => post = c ∧ insPendingSum post keys = insPendingSum c keys
    | .ok _ _ =>
      let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some receiptKey ∧ insPendingOf post receiptKey = 0 ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys :=
  ins_dispatch_match_elim
    (Q := fun post =>
      let receiptKey := ((metas[0]?).map TxAccMeta.key).getD Pubkey.zero
      (metas[0]?).map TxAccMeta.key = some receiptKey ∧ insPendingOf post receiptKey = 0 ∧
        (∀ k, k ≠ receiptKey → insPendingOf post k = insPendingOf c k) ∧
        insPendingSum post keys + (if receiptKey ∈ keys then insPendingOf c receiptKey else 0) =
          insPendingSum c keys)
    bounds nonempty opcode (fun p op r => ins_dispatch_cancel_run p op r)
    fun _ selected => ins_compiled_cancel_pendingSum bounds selected inv

/-- Slot ticks and other account frames preserve the complete aggregate queue. -/
theorem ins_frame_pendingSum {c c' : Chain} (accounts : c'.accts = c.accts) (keys : List Pubkey) :
    insPendingSum c' keys = insPendingSum c keys :=
  sumMap_congr fun k _ => by simp only [insPendingOf, Chain.acctOrEmpty, accounts]

/-- Non-owner external transactions preserve every enumerated pending word and hence their sum. -/
theorem ins_external_pendingSum {progId pool ext : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : InsShareLedgerInv progId pool keys dead c) : insPendingSum c' keys = insPendingSum c keys :=
  sumMap_congr fun k hk => by
    obtain ⟨a, old, owner, _⟩ := inv.receipts.sound k hk
    have own : (c.acctOrEmpty k).owner = progId := (AgaveAuto.acctOrEmpty_eq_of_lookup old).symm ▸ owner
    exact congrArg (fun d => (byteArrayReadU64 d InsRecOff.pendingWithdrawShares.toNat).toNat)
      (external_owned_data different run own ⟨a, old⟩).2

/-- A nonzero supply cannot return to the virgin phase while exact dead shares
    remain fixed and the complete live receipt sum is nonnegative. -/
theorem deadPhase_supply_positive {minimum total dead : Nat}
    (phase : DeadPhase minimum total dead)
    (totalPositive : 0 < total) : minimum ≤ dead := by
  rcases phase with virgin | fixed
  · omega
  · exact fixed

/-- Once the dead-share amount is fixed, no burn covered by live shares can
    reduce the supply below that amount. -/
theorem covered_burn_keeps_dead {total live dead burn : Nat}
    (supply : total = live + dead) (covered : burn ≤ live) :
    total - burn = (live - burn) + dead := by
  omega

/-! ### Shared Cross-Tower CPI Frame, Readback, and External-Assignment Helpers -/

theorem zeroWords_linked (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs :=
  ((LeanSVM.Verify.LinkedCpiAuto.SwapCpiFree.zeroWords base off count).preserves_cfg run).2

private theorem inSlotHeaderOrData_facts {a : AccountView} {sz : Nat} {x : Ptr}
    (wm : WireAuto.CpiBufAuto.inAccMem a 88)
    (hx : inSlotHeaderOrData a sz x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 88 + sz ∧
      (x.toNat < (a + ABI.accLamportsOffset).toNat ∨
        (a + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) := by
  have ⟨hl, ho, hd, hp⟩ := CpiInvokeAuto.AccWindow.field_addrs wm
  simp only [inSlotHeaderOrData, inSpanNat, AccountView.ownerPtr, AccountView.dataPtr] at hx ho hp
  have hdl : (a + 80).toNat = a.toNat + 80 := by
    simpa only [u64_add_assoc, show ABI.accLamportsOffset + 8 = 80 from rfl] using hd
  rcases hx with h | h | h
  · rw [ho] at h
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · rw [hdl] at h
    exact ⟨by omega, by omega, Or.inr (by omega)⟩
  · rw [hp] at h
    exact ⟨by omega, by omega, Or.inr (by omega)⟩

theorem cpi_noncallee_span {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nd : b.nonDup j = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct)
    (valid : SpanValid p len)
    (inside : ∀ x, inSpan p len x →
      inSlotHeaderOrData (b.slotPtr j.val) (b.acct j).data.size x) :
    AccMemUnchanged s t p len := by
  have slotJ := (b.slot_info nd).2.1
  have memOf {i : Fin n} (ndi : b.nonDup i = true) :
      WireAuto.CpiBufAuto.inAccMem (b.slotPtr i.val) 88 :=
    (WireAuto.CpiBufAuto.inAccMem_slot ndi).mono (by
      have := (b.slot_info ndi).2.1
      change 88 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  apply wire.preserve_window frame hi (Nat.le_trans hi valid.1) valid.1 fun a ha =>
    let ⟨i, ndi, eq⟩ := mapped a ha
    CpiInvokeAuto.AccWindow.of_inAccMem (eq ▸ memOf ndi)
  intro a ha x hx
  obtain ⟨i, ndi, rfl⟩ := mapped a ha
  have slotI := (b.slot_info ndi).2.1
  have mi := memOf ndi
  have loc := inSlotHeaderOrData_facts (memOf nd) (inside x hx)
  have dlNat : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [(b.slot_hdr_info_of_unchanged ndi (headers i ndi)).2.2.1]
    exact UInt64.toNat_ofNat_of_lt' (by
      change (b.acct i).data.size < 2 ^ 64
      omega)
  have dataBound : (AccountView.dataPtr (b.slotPtr i.val)).toNat +
      (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [dlNat, (CpiInvokeAuto.AccWindow.field_addrs mi).2.2.2]
    exact slotI
  right
  by_cases eq : i = j
  · subst i
    exact ⟨loc.2.2, Or.inl ⟨wire.not_owned_of_accOwner hi (CpiInvokeAuto.AccWindow.of_inAccMem mi)
      programWindow notOwned, direct⟩⟩
  · rcases TxCommitFrame.slotDisjoint (b := b) eq ndi nd with before | after
    · exact CpiInvokeAuto.AccWindow.disjoint_above mi dataBound (by
        rw [(CpiInvokeAuto.AccWindow.field_addrs mi).2.2.2, dlNat]
        exact Nat.le_trans before loc.1) (cpiModeOf u (call.inv u))
    · exact CpiInvokeAuto.AccWindow.disjoint_below mi (by
        have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        omega) dataBound (cpiModeOf u (call.inv u))

theorem cpi_noncallee_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program)
    (notOwned : accOwner s (b.slotPtr j.val) ≠ accKey s program)
    (direct : cpiModeOf u (call.inv u) = .direct) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  have nd := writable.1
  have slot := (b.slot_info nd).2.1
  have hdr := b.slot_hdr_info_of_unchanged nd (headers j nd)
  have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      omega)
  have ownerSpan : SpanValid (b.slotPtr j.val + 40) 32 :=
    FrameAuto.slot_spanValid (within_slot_hdr b nd 40 32 (by decide)) nd
  have lengthSpan : SpanValid (b.slotPtr j.val + 80) 8 :=
    FrameAuto.slot_spanValid (within_slot_hdr b nd 80 8 (by decide)) nd
  refine ⟨TxCommitFrame.readback_of_fields writable ?_ ?_,
    cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
      (b.slot_spanValid nd).1 fun _ hx => Or.inr (Or.inr (by
        change (b.dataPtr j.val).toNat ≤ _ ∧ _ < (b.dataPtr j.val).toNat + (b.acct j).data.size
        simpa only [inSpan, sizeNat] using hx))⟩
  · have eq := ((cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
        ownerSpan fun _ hx => Or.inl hx).readPubkey ownerSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at eq
    exact eq.trans hdr.2.1
  · have length := ((cpi_noncallee_span b j wire frame hi nd headers mapped programWindow notOwned direct
        lengthSpan fun _ hx => Or.inr (Or.inl hx)).readU64 lengthSpan (off := 0) (by decide)).symm
    simp only [u64_add_0] at length
    change t.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
      s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) at length
    rw [length, hdr.2.2.1, sizeNat]

theorem cpi_info_member (s : SvmState) (p : Ptr) (views : List AccountView)
    {a : AccountView} (member : a ∈ views) :
    ∃ q, expectedCpiInfo s q a ∈ expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => exact (List.not_mem_nil member).elim
  | cons _ _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p, List.mem_cons_self⟩
    · obtain ⟨q, found⟩ := ih (p + 56) tail
      exact ⟨q, List.mem_cons_of_mem _ found⟩

theorem cpi_readonly_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (signed : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (writable : TxCommitFrame.WritableSlot b j)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin n, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (readonly : ∀ p, expectedCpiInfo s p (b.slotPtr j.val) ∈ (call.inv u).infos →
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p (b.slotPtr j.val)) ≠ true) :
    TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  let dirty := ((List.finRange n).filter (fun i => decide (i ≠ j))).map Fin.val
  have frame := wire.frameSlots signed b (dirty := dirty) hi fun a ha p wr => by
    obtain ⟨i, nd, eq⟩ := mapped a ha
    have ne : i ≠ j := fun h => by
      subst i
      obtain ⟨q, found⟩ := cpi_info_member s call.infosPtr views ha
      exact readonly q (eq ▸ wire.infos ▸ found) (eq ▸ wr)
    exact ⟨i, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ne⟩, rfl⟩,
      nd, eq, eq ▸ (b.slot_hdr_info_of_unchanged nd (headers i nd)).2.2.1⟩
  have clean : j.val ∉ dirty := fun member => by
    obtain ⟨i, member, eq⟩ := List.mem_map.mp member
    exact (of_decide_eq_true (List.mem_filter.mp member).2) (Fin.ext eq)
  obtain ⟨full, bytes⟩ := b.slot_unchanged_of_memStackOr frame writable.1 clean
  have slot := (b.slot_info writable.1).2.1
  have len : (UInt64.ofNat (88 + (b.acct j).data.size)).toNat = 88 + (b.acct j).data.size :=
    UInt64.toNat_ofNat_of_lt' (by
      change 88 + (b.acct j).data.size < 2 ^ 64
      omega)
  have header : AccMemUnchanged b.sPre t (b.slotPtr j.val) 88 := (headers j writable.1).trans fun x hit =>
    full x (by
      simp only [inSpan, len]
      exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (by
        change (b.slotPtr j.val).toNat + 88 ≤ (b.slotPtr j.val).toNat + (88 + (b.acct j).data.size)
        omega)⟩)
  exact ⟨(TxCommitFrame.readback_of_header writable header).1, bytes⟩

theorem cpi_other_accounts {layout : ReceiptLayout} {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (s0 s1 : Fin n) {s t : SvmState}
    (pos : 0 < layout.size)
    (nd : ∀ i, b.nonDup i = true)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (before : AgaveAuto.AccountFrame c (commitTx c metas signers s)
      (fun k => k = b.key s0 ∨ k = b.key s1))
    (outside : AgaveAuto.AccountFrame c (commitTx c metas signers t)
      (fun k => ∃ i : Fin n, k = b.key i))
    (slots : ∀ j, TxCommitFrame.WritableSlot b j →
      (TxCommitFrame.SlotReadback b t j ∧
        AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∨
        ((b.acct j).owner ≠ progId ∧
          ¬ isLiveReceiptFor layout progId pool (commitTx c metas signers t) (b.key j))) :
    (∀ k, k ≠ b.key s0 → k ≠ b.key s1 →
      (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔
        isLiveReceiptFor layout progId pool c k)) ∧
    (∀ k a, k ≠ b.key s0 → k ≠ b.key s1 → c.accts k = some a → a.owner = progId →
      ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
  have perKey (k : Pubkey) (not0 : k ≠ b.key s0) (not1 : k ≠ b.key s1) :
      (isLiveReceiptFor layout progId pool (commitTx c metas signers t) k ↔
        isLiveReceiptFor layout progId pool c k) ∧
      (∀ a, c.accts k = some a → a.owner = progId →
        ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) := by
    by_cases writable : metaIsWritable metas k = true
    · by_cases parsed : ∃ j : Fin n, k = b.key j
      · obtain ⟨j, rfl⟩ := parsed
        rcases slots j ⟨nd j, writable⟩ with ⟨post, bytes⟩ | ⟨foreign, noReceipt⟩
        · have pre := (TxCommitFrame.readback_of_header ⟨nd j, writable⟩ (headers j (nd j))).1
          have slotJ := (b.slot_info (nd j)).2.1
          have sizeNat : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
            UInt64.toNat_ofNat_of_lt' (by
              change (b.acct j).data.size < 2 ^ 64
              omega)
          have sameData : ((commitTx c metas signers t).acctOrEmpty (b.key j)).data =
              ((commitTx c metas signers s).acctOrEmpty (b.key j)).data := by
            rw [post.data_eq, pre.data_eq]
            exact DispatchFrameTactic.memEqOutside_readByteArray
              (R := fun x => ¬ inSpanNat (b.dataPtr j.val) (b.acct j).data.size x)
              (fun x hx => (bytes x (by
                unfold inSpan
                rw [sizeNat]
                exact Classical.not_not.mp hx)).symm)
              (by
                have := post.span_valid.2
                omega)
              (fun _ hx h => h hx)
          have present (a : ChainAcct) (old : c.accts (b.key j) = some a) :
              ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧
                a'.owner = a.owner ∧ a'.data = a.data := by
            obtain ⟨mid, lookup, owner, data, _⟩ := before.present _ a (fun hit => hit.elim not0 not1) old
            have eq := Option.some.inj (pre.lookup.symm.trans lookup)
            exact ⟨_, post.lookup, post.owner_eq.trans (pre.owner_eq.symm.trans (eq ▸ owner)),
              sameData.trans (eq ▸ data)⟩
          have absent (old : c.accts (b.key j) = none) (a' : ChainAcct)
              (lookup : (commitTx c metas signers t).accts (b.key j) = some a') : a'.data.size = 0 :=
            Option.some.inj (post.lookup.symm.trans lookup) ▸
              (sameData ▸ (before.absent _ (fun hit => hit.elim not0 not1) old _ pre.lookup).2)
          exact ⟨receipt_bound_frame pos present absent, fun a old _ => present a old⟩
        · have foreignOwner {a} (old : c.accts (b.key j) = some a) (owner : a.owner = progId) : False :=
            foreign ((show (b.acct j).owner = a.owner from
              AgaveAuto.acctOrEmpty_eq_of_lookup old ▸ rfl).trans owner)
          exact ⟨iff_of_false noReceipt (fun ⟨_, old, owner, _⟩ => foreignOwner old owner),
            fun _ old owner => (foreignOwner old owner).elim⟩
      · have present (a : ChainAcct) (old : c.accts k = some a) :
            ∃ a', (commitTx c metas signers t).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
          let ⟨a', lk, ow, dt, _⟩ := outside.present k a parsed old
          ⟨a', lk, ow, dt⟩
        exact ⟨receipt_bound_frame pos present
          (fun old a' lookup => (outside.absent k parsed old a' lookup).2),
          fun a old _ => present a old⟩
    · have same := commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr writable)
      refine ⟨?_, fun a old _ => ⟨a, same.trans old, rfl, rfl⟩⟩
      change (∃ a, (commitTx c metas signers t).accts k = some a ∧ _) ↔ _
      rw [same]
      rfl
  exact ⟨fun k h0 h1 => (perKey k h0 h1).1, fun k a h0 h1 old owner => (perKey k h0 h1).2 a old owner⟩

private theorem cpi_owned_writeback_pt {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) {x : Ptr}
    (inside : x - info.ownerPtr < 32 ∨ x - (info.lamportsPtr + 8) < 8 ∨
      x - info.dataPtr < cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))) :
    t.mem x = CpiInvokeAuto.proposal call s x := by
  have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s) x = true := by
    refine List.any_eq_true.mpr ⟨info, member, ?_⟩
    simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
      Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains, Bool.true_and]
    rcases inside with h | h | h
    all_goals simp [h]
  rw [ok.writeback x, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
  rfl

private theorem u64_sub_lt_of_inSpan {p x w : Ptr} (hx : inSpanNat p w.toNat x) : x - p < w := by
  have h1 := hx.1
  have h2 := hx.2
  rw [UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap h1]
  omega

theorem cpi_owned_header_shared {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) =
        memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) :=
  ⟨readPubkey_eq_of_memEqRange ownerFit fun _ hx =>
      cpi_owned_writeback_pt ok member writable owned (Or.inl (u64_sub_lt_of_inSpan hx)),
    readU64_eq_of_memEqRange (s2 := { mem := CpiInvokeAuto.proposal call s }) lengthFit fun _ hx =>
      cpi_owned_writeback_pt ok member writable owned (Or.inr (Or.inl (u64_sub_lt_of_inSpan hx)))⟩

theorem external_cpi_assigned_zero_shared {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := cpi_owned_header_shared ok member writable owned ownerFit lengthFit
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    notSystem notToken ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← lengths.1.1.2]
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      exact lengths.1.2
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, lengths.2]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, lengths.1.1.1.2, ite_true]
      apply UInt64.le_iff_toNat_le.mpr
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grow
      omega
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat :=
        header.2 ▸ fit
      have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
        change j < 2 ^ 64
        have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
        omega)
      have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
          cpiWritebackDataLen info.dataLen
            (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, j64]
        exact Nat.lt_of_lt_of_le jFit (UInt64.le_iff_toNat_le.mp bound)
      rw [byteArrayRead_readByteArray _ _ _ _ fit]
      exact (cpi_owned_writeback_pt ok member writable owned (Or.inr (Or.inr inside))).trans (zero j jFit)
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl

theorem external_cpi_commit_zero_shared {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (notToken : ¬ isSplTokenV1Inv s.mem (call.inv s))
    (notSystem : ¬ isSystemProgInv s.mem (call.inv s))
    (nd : b.nonDup j = true)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hdr : AccMemUnchanged b.sPre s (b.slotPtr j.val) 88)
    (foreign : (b.acct j).owner ≠ progId)
    {a : ChainAcct} (lookup : (commitTx c metas signers t).accts (b.key j) = some a)
    (owner : a.owner = progId) :
    byteArrayReadU32 a.data 0 = 0 := by
  by_cases wr : metaIsWritable metas (b.key j) = true
  · rw [commitTx_writable_at_slot c metas signers t wr
      (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nd)] at lookup
    cases lookup
    have infoHdr := b.slot_hdr_info_of_unchanged nd hdr
    have slot := (b.slot_info nd).2.1
    have hdrEnd : (b.slotPtr j.val).toNat + 88 < 2 ^ 64 := by omega
    have dataNat : info.dataLen.toNat = (b.acct j).data.size :=
      dataLen ▸ UInt64.toNat_ofNat_of_lt' (by
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have op := ownerPtr ▸ FrameAuto.ownerPtr_noWrap hdrEnd
    have lp : (info.lamportsPtr + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
      rw [lamportsPtr, u64_add_assoc]
      exact FrameAuto.dataLenOffset_noWrap hdrEnd
    have dp : info.dataPtr.toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr ▸ FrameAuto.dataPtr_noWrap hdrEnd
    have before : readPubkey s info.ownerPtr ≠ progId := by
      rw [ownerPtr]
      change accOwner s (b.slotPtr j.val) ≠ progId
      rw [infoHdr.2.1]
      exact foreign
    have zero := external_cpi_assigned_zero_shared env ok notToken notSystem member writable owned
      (by
        change info.ownerPtr.toNat + 32 ≤ 2 ^ 64
        rw [op]
        change (b.slotPtr j.val).toNat + 40 + 32 ≤ 2 ^ 64
        omega)
      (by
        rw [lp]
        omega)
      (by
        rw [dp, dataNat]
        exact slot)
      before (ownerPtr ▸ owner)
    simpa only [readChainAcctFromSlot, dataPtr, lamportsPtr, u64_add_assoc,
      show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl,
      TxSlotBundle.dataPtr, TxSlotBundle.slotPtr, TxSlotBundle.specs] using zero
  · rw [commitTx_readOnly_eq c metas signers t (Bool.eq_false_iff.mpr wr)] at lookup
    have oldForeign : (c.acctOrEmpty (b.key j)).owner ≠ progId := foreign
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup] at oldForeign
    exact (oldForeign owner).elim

end Percolator.Verify.TypedShareLedgerOps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerOps."
