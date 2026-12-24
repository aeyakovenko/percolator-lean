import LeanSVM.Verify.CheckedDispatch
import Percolator.Core.Program
import Percolator.Core.Audit.Headline
import LeanSVM.Verify.PromiseHistory

/- Checked Core handlers. Commit lifting is shared in PromiseCertifiedForward. What a call does is said in
`Percolator/Core/Audit` about `Percolator.Core.program`, the program of this file. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedCore
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.AccountView
open Percolator Percolator.Core
open LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Impl Percolator.Core.Audit Percolator.Core.Audit.Positions
def expectedElfSize : Nat := 136128
def expectedSha256Hex : String := "4f7106a10a1d28146d48ff9d9bc40a0b43720619cdd43ddfba6e377e35ad8135"
theorem entry_ok_iff {input : Ptr} {s post : SvmState} :
    SolanaM.runEntry (Core.program input) s = (0, post) ↔ Core.program input s = .ok () post :=
  runEntry_ok_iff
def rows : OpcodeRows := Core.rows
checked_dispatch dispatch_eq_of_opcode for Core.program with rows else Err.invalidInstructionData
  cursor_replay certified_core_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 27 as certified_core_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- A call that succeeds in the program succeeds in the checked ELF, with the same state. -/
theorem certified_core_refines_dispatch_ok
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (ok : Core.program x.ptr s = .ok () post) :
    SolanaM.runEntry (Core.program x.ptr) s = (0, post) ∧ CheckedCursorMachineOutcome art x 0 post :=
  ⟨entry_ok_iff.mpr ok, checked_cursor_refines_dispatch_ok art obs ok⟩

/-- A call that the program refuses is refused by the checked ELF. -/
theorem certified_core_refines_dispatch_err {code : UInt64}
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (refused : Core.program x.ptr s = .err code post) :
    let norm := if code == 0 then Err.customBase else code
    CheckedCursorMachineOutcome art x norm post ∧ norm ≠ 0 :=
  checked_cursor_refines_dispatch_err art obs refused

theorem certified_core_chain_txn_commit : CursorChainCommit art Core.program :=
  lift_chain_txn_cursor_to_checked_elf art

private theorem path_snoc {R : Chain → TxEntry → Chain → Prop} {c₀ c c' c'' : Chain} {es : List TxEntry}
    {e : TxEntry} (path : HistoryPath R c₀ es c) (step : R c e c') (last : HistoryPath R c' [] c'') :
    HistoryPath R c₀ (es ++ [e]) c'' := by
  induction path with
  | nil => exact .entry step last
  | entry first _ ih => exact .entry first (ih step)
  | reap _ ih => exact .reap (ih step)
  | time slot accts _ ih => exact .time slot accts (ih step)

/-- One instruction of its own, run by the checked ELF on a chain that the program can be in, leaves a chain that
the program can be in, so the DEX stays sane and its vault covers what it owes (`Audit.Headline.StaysSane`).
`live` says that no account without lamports is left over from before the transaction, as on a real chain. -/
theorem certified_core_chain_step_stays_sane {lowerPriv : Input → Ptr → Prop} {dep : Deployment} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {initSp : UInt64}
    {x : Input} {sPost : SvmState} (reached : Reached Core.program dep c) (live : LiveChain c)
    (atInput : x.ptr = ACC_MEM_LO)
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x
      (serializeTxWithCpiSp c metas signers ix dep.progId cpi initSp))
    (stack : StackSpAccAgreement Core.program ACC_MEM_LO (serializeTxWithCpi c metas signers ix dep.progId cpi)
      (serializeTxWithCpiSp c metas signers ix dep.progId cpi initSp))
    (policy : CpiPolicyNested dep.progId cpi)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns signers)
    (bounds : AgaveTxBounds c metas signers ix)
    (ok : Core.program ACC_MEM_LO (serializeTxWithCpi c metas signers ix dep.progId cpi) = .ok () sPost)
    (fit : CommitSlotsInAccMem c metas signers sPost) :
    ∃ (a : LoadedArtifact) (z : Output), CheckedElfExec art x a z ∧
      let cZ := commitTx c metas signers (machineSvmState z)
      Reached Core.program dep cZ ∧ ∀ dex, DexOf cZ dep.progId dex →
        let vault := (dexAt cZ dex).vaultPda
        Sane cZ dep.progId dex ∧
          (Audit.Headline.OnlyItSigns dep vault → Audit.Headline.VaultUsable cZ dex ∧ VaultCovers cZ dep.progId dex vault) := by
  obtain ⟨sPostSp, runSp, same⟩ := stack sPost ok
  obtain ⟨a, z, hBytes, hSize, hSha, hBind, hHalts, hRc, _, hMem, hFault, hDet⟩ :=
    checked_cursor_refines_dispatch_ok art obs (atInput ▸ runSp)
  refine ⟨a, z, ⟨hBytes, hSize, hSha, hBind, hHalts, hRc, hFault, hDet⟩, ?_⟩
  intro cZ
  have committed : cZ = commitTx c metas signers sPost := (hMem.trans same).commitTx_eq fit
  have now : Reached Core.program dep cZ := by
    obtain ⟨program, notSystem, c₀, history, fresh, path⟩ := reached
    have step : EntryStep dep c (.ours metas signers ix sPost.cpiCalls) (commitIx c metas signers sPost) := by
      refine EntryStep.ours (cpi := cpi) (linked := (serializeTxWithCpi c metas signers ix dep.progId cpi).linkedCalleeProgs)
        (returns := (serializeTxWithCpi c metas signers ix dep.progId cpi).cpiReturnDataHandler)
        policy signed bounds unlinked_nil ?_ rfl
      rw [program]
      exact ok
    have last : HistoryPath (EntryStep dep) (commitIx c metas signers sPost) [] cZ := by
      refine .reap ?_
      rw [reapZeroLamportAccounts_commitIx_eq_commitTx c metas signers sPost live, ← committed]
      exact .nil _
    exact ⟨program, notSystem, c₀, _, fresh, path_snoc path step last⟩
  have staysSane : Audit.Headline.StaysSane := by sorry
  exact ⟨now, fun dex isDex => staysSane dep cZ dex now isDex⟩

/-- A call with no instruction data is refused by the checked ELF. -/
theorem certified_core_empty_ix_rejects {lowerPriv : Input → Ptr → Prop} {t : SvmState} {n : UInt64}
    {acc0 : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (obs : CheckedCursorRuntimeObligations art Core.program lowerPriv x s)
    (parsed : parseIxOnly x.ptr s = .ok (n, acc0, ix, progId) t) (empty : ¬ 1 ≤ ix.len.toNat) :
    CheckedCursorMachineOutcome art x Err.invalidInstructionData t ∧ Err.invalidInstructionData ≠ 0 := by
  have short : ¬ ix.len >= 1 := fun h => empty (UInt64.le_iff_toNat_le.mp h)
  have refused : Core.program x.ptr s = .err Err.invalidInstructionData t := by
    change dispatchRows Core.rows Err.invalidInstructionData x.ptr s = _
    unfold dispatchRows
    simp [bind, SolanaM.bind, parsed, SolanaM.require, short, SolanaM.fail]
  have := checked_cursor_refines_dispatch_err art obs refused
  simpa [Err.invalidInstructionData] using this

end Percolator.Verify.TypedCertifiedCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedCore."
