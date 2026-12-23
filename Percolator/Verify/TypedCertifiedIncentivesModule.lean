import LeanSVM.Verify.CheckedDispatch
import Percolator.IncentivesModule
import Percolator.Incentives.Proofs.Claim

/- Checked IncentivesModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedIncentivesModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Incentives LeanSVM.Verify.CheckedDispatch
open Percolator.IncentivesModule (dispatch)

def expectedElfSize : Nat := 66976

def expectedSha256Hex : String := "1b8cd6135ba5307225667648aa31163ebef8d40861992c5326fa0432d8f9e8a7"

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
    (`CpiPolicyNested`). -/
theorem claim_of_run {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
    {cpi : VerifyCpiHandler} (policy : CpiPolicyNested pid cpi) (bounds : AgaveTxBounds c metas signers data)
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = 3)
    (ok : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers data pid cpi) = .ok () post) :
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
    show (match entry ACC_MEM_LO d.start with
      | .ok _ post => commitIx d.c d.metas d.sg post
      | .err _ _ => d.c) = _
    rw [run']
  exact ⟨d, rfl, rfl, rfl, rfl, rfl, after, ⟨post, run'⟩, claim_onlyIf d ⟨post, run'⟩⟩

/-- Certified-ELF `ClaimEpoch` (Op 3): the deployed program ends with the state of this run, which is that of an
    allowed `Claim`. Everything else about a succeeding claim is `Claim.Effect` and `Claim.Tokens`
    (`incentives_claimEpoch_strictly_bounded`). -/
theorem certified_incentivesModule_claimEpoch_sound
    (obs : CheckedCursorRuntimeObligations art IncentivesModule.dispatch lowerPriv x s)
    {pid : Pubkey} {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain}
    {cpi : VerifyCpiHandler} (atInput : x.ptr = ACC_MEM_LO)
    (start : s = serializeTxWithCpi c metas signers data pid cpi) (policy : CpiPolicyNested pid cpi)
    (bounds : AgaveTxBounds c metas signers data) (opcode : 0 < data.size ∧ byteArrayRead data 0 = 3)
    (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee IncentivesModule.entrypoint obs post
      (claim_of_run policy bounds opcode (start ▸ atInput ▸ ok)) :=
  .of_dispatch ok

end Percolator.Verify.TypedCertifiedIncentivesModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedIncentivesModule."
