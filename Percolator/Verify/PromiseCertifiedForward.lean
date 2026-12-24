/-
Handler success lifts to a checked machine run and identical account memory and commit, for every indexed target.
The theorems assume a checked artifact or replay with source correspondence, per-input runtime
obligations, commit slot bounds and, for canonical execution, stack agreement. Helper calls
need serializeTxWithCpiSp: with the stack pointer at the top of the stack no call has room for its frame.
Existence of a successful handler run and construction of the runtime certificates remain separate obligations.
-/
import Percolator.Verify.TypedCertifiedIndex

set_option autoImplicit false
namespace Percolator.Verify.PromiseCertifiedForward
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Verify.CheckedDispatch Percolator.Verify.TypedCertifiedIndex

/-! ## 1. Entrypoint bodies and opcode routing of the certified targets -/

/-- The source program each certified ELF was compiled from (the body run by `t.entry`). -/
def dispatchOf : CertifiedTarget → Ptr → SolanaM Unit
  | .core => Percolator.Core.program
  | .insuranceModule => InsuranceModule.dispatch
  | .rewardModule => Reward.Handlers.dispatch
  | .governanceModule => GovernanceModule.dispatch
  | .incentivesModule => IncentivesModule.dispatch
  | .oracleAdapter => Oracle.Adapter.dispatch
  | .ewmaOracle => EwmaOracle.dispatch
  | .propAmm => PropAmm.entry
  | .limitBook => LimitBook.entry

/-- Opcode rows `(opcode, handler)` of each program; all dispatch on the first data byte. -/
def table : CertifiedTarget → OpcodeRows
  | .core => TypedCertifiedCore.rows
  | .insuranceModule => TypedCertifiedInsuranceModule.rows
  | .rewardModule => TypedCertifiedRewardModule.rows
  | .governanceModule => TypedCertifiedGovernanceModule.rows
  | .incentivesModule => TypedCertifiedIncentivesModule.rows
  | .oracleAdapter => TypedCertifiedOracleAdapter.rows
  | .ewmaOracle => TypedCertifiedEwmaOracle.rows
  | .propAmm => TypedCertifiedPropAmm.rows
  | .limitBook => TypedCertifiedLimitBook.rows

/-- `h` is the handler that target `t` routes the parsed input `(input, s)` to. -/
def Routes (t : CertifiedTarget) (input : Ptr) (s : SvmState) (h : Ptr → SolanaM Unit) : Prop :=
  ∃ op : UInt8, OpcodeInput op input s ∧ (op, h) ∈ table t

/-- The dispatchers are the table interpreter, including their individual error codes. Each opcode occurs at
    most once in its own program. -/
theorem program_table (t : CertifiedTarget) :
    (table t |>.map Prod.fst).Nodup ∧ ∃ bad, dispatchOf t = dispatchRows (table t) bad := by
  cases t
  case core => exact ⟨by decide, Err.invalidInstructionData, rfl⟩
  case incentivesModule => exact ⟨by decide, Err.invalidInstructionData, rfl⟩
  case governanceModule => exact ⟨by decide, GovernanceModule.GErr.badOp, rfl⟩
  all_goals exact ⟨by decide, PErr.invalidInstruction, rfl⟩

/-- Every successful dispatch selects a listed handler and conversely, with the same post-state. -/
theorem dispatch_iff_routes {t : CertifiedTarget} {input : Ptr} {s post : SvmState} :
    dispatchOf t input s = .ok () post ↔ ∃ h, Routes t input s h ∧ h input s = .ok () post := by
  obtain ⟨unique, bad, eq⟩ := program_table t
  rw [eq, dispatchRows_iff unique]
  rfl

theorem routes_dispatch_ok {t : CertifiedTarget} {input : Ptr} {s post : SvmState} {h : Ptr → SolanaM Unit}
    (hR : Routes t input s h) (hRun : h input s = .ok () post) : dispatchOf t input s = .ok () post :=
  dispatch_iff_routes.mpr ⟨h, hR, hRun⟩

/-! ## 2. Handler success implies the certified ELF halts with the same post-state -/

/-- One commit lift for every target with a checked cursor artifact. -/
theorem certified_chain_txn_commit (t : CertifiedTarget) (art : CheckedArtifact t.expectedSize t.expectedDigest) :
    CursorChainCommit art (dispatchOf t) := lift_chain_txn_cursor_to_checked_elf art

section Forward
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {x : Input} {s post : SvmState}
  {h : Ptr → SolanaM Unit}

/-- **Cursor-scratch forward headline** (obligations of the all targets). A handler success lifts to
    the checked ELF: it halts with return code `0`, never traps, is deterministic, and its final account
    memory and observable host state are those of the handler post-state `post`. -/
theorem certified_handler_forward (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x s)
    (hR : Routes t x.ptr s h) (hRun : h x.ptr s = .ok () post) :
    SolanaM.runEntry (dispatchOf t x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  have hOk := routes_dispatch_ok hR hRun
  ⟨runEntry_ok_iff.mpr hOk, checked_cursor_refines_dispatch_ok art obs hOk⟩

end Forward

section Commit
variable {t : CertifiedTarget} {lowerPriv : Input → Ptr → Prop} {c : Chain} {progId : Pubkey}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {x : Input}
  {post : SvmState} {h : Ptr → SolanaM Unit}

/-- **Committed-state forward headline** (cursor-scratch, all targets). For a transaction
    serialized at stack pointer `initSp`, a handler success makes the checked ELF halt and commit exactly the
    handler post-state: the chain written back from
    the machine's final memory is `commitTx c metas signers post`. -/
theorem certified_handler_forward_commit {initSp : UInt64} (art : CheckedArtifact t.expectedSize t.expectedDigest)
    (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi initSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
        commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_cursor_to_checked_elf art hPtr obs hOk hFit
  have hExec : executeChainTxnWithCpiSp c progId (dispatchOf t) metas signers ix cpi initSp =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpiSp, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Canonical-chain forward headline** (cursor-scratch, all targets). A handler success on
    the canonical `serializeTxWithCpi` state, the state every `executeChainTxnWithCpi` trace theorem of this
    repository is about, makes the checked ELF
    commit exactly that transaction's result. The ELF itself runs on the `initSp` serialization, the two
    runs are tied by the hypothesis `StackSpAccAgreement`. -/
theorem certified_handler_forward_canonical_commit {initSp : UInt64}
    (art : CheckedArtifact t.expectedSize t.expectedDigest) (hPtr : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art (dispatchOf t) lowerPriv x
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hAgree : StackSpAccAgreement (dispatchOf t) ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi)
      (serializeTxWithCpiSp c metas signers ix progId cpi initSp))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post ∧
      executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSz, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    lift_chain_txn_canon_cursor_to_checked_elf art hPtr obs hOk hAgree hFit
  have hExec : executeChainTxnWithCpi c progId (dispatchOf t) metas signers ix cpi =
      commitTx c metas signers post := by
    simp only [executeChainTxnWithCpi, hOk]
  exact ⟨a, z, ⟨hBytes, hSz, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hCommit.trans hExec, hExec⟩

/-- **Replay-certificate forward headline** (cursor-scratch, all targets). The same committed-state
    statement directly from a `FullCursorReplayCertificate` whose size and digest are the pinned ones of target
    `t`, with the
    source-simulation hypothesis `SourceCorrespondenceOn` instead of a pre-built `CheckedArtifact`. -/
theorem certified_handler_forward_replay_commit (cert : FullCursorReplayCertificate)
    (hRegFacts :
      cert.lowerReplay.regFacts.cert = LowerRegFacts.computeRegFacts cert.lowerReplay.target)
    (hNarrowFacts :
      cert.lowerReplay.narrowFacts.cert =
        LowerNarrowMask.computeNarrowFacts cert.lowerReplay.target)
    (hSz : cert.expectedSize = t.expectedSize) (hHex : cert.expectedSha256Hex = t.expectedDigest)
    (hSource : SourceCorrespondenceOn RuntimeInputContract (dispatchOf t) cert.lowerReplay.monoProg
      cert.lowerReplay.rodata)
    (hIn : CursorRuntimeInput cert x)
    (contract : RuntimeInputContract x (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp))
    (hSrc : CursorSourceObligations cert.cursorBundle cert.lowerReplay.ctx (abiObservationInput x))
    (hR : Routes t ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) h)
    (hRun : h ACC_MEM_LO (serializeTxWithCpiSp c metas signers ix progId cpi sbpfInitStackSp) = .ok () post)
    (hFit : CommitSlotsInAccMem c metas signers post) :
    ∃ (a : LoadedArtifact) (z : Output),
      CheckedElfExec (cert.toCheckedArtifact hRegFacts hNarrowFacts) x a z ∧
      a.elfBytes.size = t.expectedSize ∧ a.sha256Hex = t.expectedDigest ∧
      commitTx c metas signers (machineSvmState z) = commitTx c metas signers post := by
  have hOk := routes_dispatch_ok hR hRun
  obtain ⟨a, z, hBytes, hSzE, hSha, hBind, hHalts, hRc, hCommit, hNoTrap, hDet⟩ :=
    fullCursorReplay_chain_step cert c progId (dispatchOf t) hSource hIn contract hSrc hOk hFit
  refine ⟨a, z, ⟨hBytes, hSzE, hSha, hBind, hHalts, hRc, hNoTrap, hDet⟩, hSzE.trans hSz, hSha.trans hHex, ?_⟩
  rw [hCommit]
  simp only [executeChainTxnWithCpiSp, hOk]

end Commit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCertifiedForward."

end Percolator.Verify.PromiseCertifiedForward
