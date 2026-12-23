import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose

/- Checked GovernanceModule handlers. Commit lifting is shared in PromiseCertifiedForward. -/
set_option autoImplicit false
namespace Percolator.Verify.TypedCertifiedGovernanceModule
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule LeanSVM.Verify.CheckedDispatch
open Percolator.Governance.Audit Percolator.Governance.Proofs
open Percolator.Verify.AbstractGovernanceSpecs (gov_castVote_no_double_vote_and_locks_past_end)
def expectedElfSize : Nat := 30272
def expectedSha256Hex : String := "b362bd62ce3d1d2f1f4738dd6c94f09a6a30270fed17e65847011810a3ffce1e"
def rows : OpcodeRows :=
  [(0, handleInitGovRealm), (1, handleLockVoteCoins),
    (2, handleUnlockVoteCoins), (3, handleCreateProposal),
    (4, handleCastVote), (5, handleFinalizeProposal),
    (6, handleAllocVoteRecord), (7, handleCloseVoteEscrow),
    (8, handleCloseVoteRecord), (9, handleCloseProposal),
    (10, handleVetoProposal)]
checked_dispatch dispatch_eq_of_opcode for GovernanceModule.dispatch with rows else GErr.badOp
  cursor_replay certified_governanceModule_full_cursor_replay_chain_commit
    at expectedElfSize expectedSha256Hex
  reject_from 11 as certified_governanceModule_unknown_opcode_rejects
variable (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
  {x : Input} {s post : SvmState} (obs : CheckedCursorRuntimeObligations art GovernanceModule.dispatch lowerPriv x s)

/-- A run of the program that succeeds, from the serialized accounts of `c`, is one instruction in the words of the
    promises. The called programs behave as Solana allows (`CpiPolicyNested`). -/
theorem did_of_run {pid : Pubkey} {op : UInt8} {accounts signers : List Pubkey} {metas : List TxAccMeta}
    {data : ByteArray} {c : Chain} {cpi : VerifyCpiHandler}
    (policy : CpiPolicyNested pid cpi) (bounds : AgaveTxBounds c metas signers data)
    (names : (metas.take accounts.length).map (·.key) = accounts) (opcode : 0 < data.size ∧ byteArrayRead data 0 = op)
    (ok : dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers data pid cpi) = .ok () post) :
    Did pid op accounts signers data c (commitIx c metas signers post) :=
  ⟨⟨fun _ => False, fun _ => False, metas, post.cpiCalls,
    .ours (linked := []) (returns := fun _ _ => none) policy (fun _ _ => Or.inl ⟨trivial, id⟩) bounds unlinked_nil ok
      rfl, names⟩, opcode⟩

/-- Certified-ELF `InitGovRealm` (Op 0): when the deployed program succeeds, the realm could be opened (`Allowed`), and
    it ends with the state that `OpenRealm.Effect` describes. -/
theorem certified_governanceModule_openRealm_sound (d : Percolator.Governance.Audit.OpenRealm)
    (atInput : x.ptr = ACC_MEM_LO) (start : s = d.start) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (have done : d.ok := ⟨post, start ▸ atInput ▸ ok⟩
       And.intro ((OpenRealm.whoCan d).mp done) (OpenRealm.effect d done)) :=
  .of_dispatch ok

/-- Certified-ELF `LockVoteCoins` (Op 1): the deployed program ends with this state, and what it says about the coins
    is `LockCountsEveryCoin`. -/
theorem certified_governanceModule_lock_sound {pid realm escrow voter coins mint vault tokenProgram : Pubkey}
    {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain} {cpi : VerifyCpiHandler}
    (atInput : x.ptr = ACC_MEM_LO) (start : s = serializeTxWithCpi c metas signers data pid cpi)
    (policy : CpiPolicyNested pid cpi) (bounds : AgaveTxBounds c metas signers data)
    (names : (metas.take 7).map (·.key) = [realm, escrow, voter, coins, mint, vault, tokenProgram])
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = 1) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Lock.lockCountsEveryCoin pid signers data c (commitIx c metas signers post) realm escrow voter coins mint vault
        tokenProgram (did_of_run policy bounds names opcode (start ▸ atInput ▸ ok))) :=
  .of_dispatch ok

/-- Certified-ELF `UnlockVoteCoins` (Op 2): the deployed program ends with this state, and what it says about the
    coins is `UnlockPaysTheOwner`. -/
theorem certified_governanceModule_unlock_sound
    {pid realm escrow owner coins mint vault authority tokenProgram : Pubkey}
    {signers : List Pubkey} {metas : List TxAccMeta} {data : ByteArray} {c : Chain} {cpi : VerifyCpiHandler}
    (atInput : x.ptr = ACC_MEM_LO) (start : s = serializeTxWithCpi c metas signers data pid cpi)
    (policy : CpiPolicyNested pid cpi) (bounds : AgaveTxBounds c metas signers data)
    (names : (metas.take 8).map (·.key) = [realm, escrow, owner, coins, mint, vault, authority, tokenProgram])
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = 2) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Lock.unlockPaysTheOwner pid signers data c (commitIx c metas signers post) realm escrow owner coins mint vault
        authority tokenProgram (did_of_run policy bounds names opcode (start ▸ atInput ▸ ok))) :=
  .of_dispatch ok

/-- Certified-ELF `CreateProposal` (Op 3): the deployed program ends with this state, and what it says about the new
    proposal is `ProposalIsAsAsked`. -/
theorem certified_governanceModule_propose_sound {pid realm proposal mint : Pubkey} {signers : List Pubkey}
    {metas : List TxAccMeta} {data : ByteArray} {c : Chain} {cpi : VerifyCpiHandler} (atInput : x.ptr = ACC_MEM_LO)
    (start : s = serializeTxWithCpi c metas signers data pid cpi) (policy : CpiPolicyNested pid cpi)
    (bounds : AgaveTxBounds c metas signers data) (names : (metas.take 3).map (·.key) = [realm, proposal, mint])
    (opcode : 0 < data.size ∧ byteArrayRead data 0 = 3) (ok : dispatch x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (Propose.proposalIsAsAsked pid signers data c (commitIx c metas signers post) realm proposal mint
        (did_of_run policy bounds names opcode (start ▸ atInput ▸ ok))) :=
  .of_dispatch ok

/-- Certified-ELF `CastVote` (Op 4): a succeeding vote is CPI-free, uses the unused canonical vote record
    and locks the escrow past the voting window (`gov_castVote_no_double_vote_and_locks_past_end`). -/
theorem certified_governanceModule_castVote_sound (hOp : OpcodeInput 4 x.ptr s)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : handleCastVote x.ptr s = .ok () post) :
    HandlerGuarantee GovernanceModule.entrypoint obs post
      (gov_castVote_no_double_vote_and_locks_past_end x.ptr s post hLo hHi hRun) :=
  .of_dispatch ((dispatch_eq_of_opcode hOp).trans hRun)

end Percolator.Verify.TypedCertifiedGovernanceModule
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCertifiedGovernanceModule."
