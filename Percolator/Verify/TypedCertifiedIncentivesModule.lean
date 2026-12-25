import LeanSVM.Verify.CheckedDispatch
import Percolator.IncentivesModule
import Percolator.Incentives.Proofs.Claim

/- Checked IncentivesModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIncentivesModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Incentives LeanSVM.Verify.CheckedDispatch
open Percolator.IncentivesModule (dispatch)

def expectedElfSize : Nat := 68088

def expectedSha256Hex : String := "85e72559dae0ac8793645dc19715e84d2503e24cfc21c949a9c6d38ac287da45"

/-- The operations are those of `Percolator.Incentives.rows`: the numbers 9 to 13 are operations, and 5 is
AddFirst. -/
def rows : OpcodeRows := Percolator.Incentives.rows

checked_dispatch dispatch_eq_of_opcode for IncentivesModule.dispatch with rows else Err.invalidInstructionData
  cursor_replay certified_incentivesModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 14 as certified_incentivesModule_unknown_opcode_rejects

variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState}

/-- A run of the program on a claim that succeeds, from the serialized accounts of `c`, is one `Claim` in the words of
    the promises, it is allowed, and the state it commits is this run's. The called program behaves as Solana allows
    (`CpiPolicyNested`). It takes as given that Solana accepts what the run leaves. -/
theorem claim_of_run {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
    {cpi : VerifyCpiHandler} (policy : CpiPolicyNested pid cpi) (bounds : AgaveTxBounds c metas signers data)
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = 3)
    (ok : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers data pid cpi) = .ok () post)
    (accepted : EndAccepted c metas signers pid post) :
    ∃ d : Claim, d.c = c ∧ d.metas = metas ∧ d.sg = signers ∧ d.ix = data ∧ d.pid = pid ∧
      d.committed = commitIx c metas signers post ∧ d.ok ∧ d.Allowed := by
  have run : dispatchRows Percolator.Incentives.rows Err.invalidInstructionData ACC_MEM_LO
      (serializeTxWithCpi c metas signers data pid cpi) = .ok () post :=
    (congrFun (congrFun entry_rows ACC_MEM_LO) _).symm.trans ok
  have ran : RanCalling (dispatchRows Percolator.Incentives.rows Err.invalidInstructionData)
      c metas signers data pid (commitIx c metas signers post) post.cpiCalls :=
    ⟨serializeTxWithCpi c metas signers data pid cpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy,
      unlinked_nil, run, rfl, rfl⟩
  obtain ⟨-, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  rw [opcode.2] at member
  have claimRow : handler = claimEntry := by
    simp only [Percolator.Incentives.rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first
      | rfl
      | exact absurd h (by decide)
  subst claimRow
  obtain ⟨count, -⟩ := RanCalling.exactly bounds done (by decide)
  let d : Claim :=
    { c := c, pid := pid, sg := signers, ix := data, metas := metas, cpi := cpi,
      linked := (serializeTxWithCpi c metas signers data pid cpi).linkedCalleeProgs,
      returns := (serializeTxWithCpi c metas signers data pid cpi).cpiReturnDataHandler,
      enough := Nat.le_of_eq count.symm, fits := bounds, opcode := opcode, policy := policy,
      unlinked := unlinked_nil }
  have run' : entry ACC_MEM_LO d.start = .ok () post := ok
  have after : d.committed = commitIx c metas signers post := by
    unfold Attempt.committed
    rw [d.result_of_run run' accepted]
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, after, ⟨post, run', accepted⟩,
    claim_onlyIf d ⟨post, run', accepted⟩⟩

/-- Certified-ELF `ClaimEpoch` (Op 3): the deployed program ends with the state of this run, which is that of an
    allowed `Claim`. Everything else about a succeeding claim is `Claim.Effect` and `Claim.Tokens`.
It takes as given that Solana accepts what the run leaves. -/
theorem certified_incentivesModule_claimEpoch_sound
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
    {cpi : VerifyCpiHandler} (atInput : x.ptr = ACC_MEM_LO)
    (start : s = serializeTxWithCpi c metas signers data pid cpi) (policy : CpiPolicyNested pid cpi)
    (bounds : AgaveTxBounds c metas signers data) (opcode : 0 < data.size ∧ byteArrayRead data 0 = 3)
    (ok : dispatch x.ptr s = .ok () post)
    (accepted : EndAccepted c metas signers pid post) :
    HandlerGuarantee IncentivesModule.entrypoint obs post
      (claim_of_run policy bounds opcode (start ▸ atInput ▸ ok) accepted) :=
  .of_dispatch ok

end Percolator.Verify.TypedCertifiedIncentivesModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
