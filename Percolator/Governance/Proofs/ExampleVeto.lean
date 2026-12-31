import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Example
import Percolator.Governance.Proofs.Tally

/-!
# The history, one step further: a second voter and a veto

A second voter locks the other 400 coins. The first voter alone passes a proposal. Somebody proposes to veto it, both
vote for the veto, and it is cancelled. So the premises of `AVetoHitsItsTarget` hold together, and two people vote on
one proposal in one history. The same voter cannot vote on it a second time.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.ExampleVeto
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit
open Percolator.Governance.Proofs.Example
open LeanSVM.Verify.ExampleHistory hiding call

/-! ### The accounts -/

def passedChain : Chain := update ended [proposal 1 600]

def lock2Accounts : List TxAccMeta :=
  lockVoteMetas abiRealmKey escrow2Key voter2Key tok2Key abiMintKey abiVaultKey

def escrow2 (unlockSlot : UInt64) : ChainAcct := { mkEscrowAcct voter2Key 400 unlockSlot with key := escrow2Key }
def newLock2 : List ChainAcct :=
  [escrow2 0, mkSplTokAcct tok2Key voter2Key 0, mkSplTokAcct abiVaultKey abiEscAuthKey 1000]

/-- The veto of proposal 0 of the realm, as it is after `yes` coins voted for it. -/
def veto (passed : UInt8) (yes : UInt64) : ChainAcct :=
  mkProposalAcct vetoPropKey passed VETO 0 1 abiPropKey 110 1000 yes 0
def vetoData : ByteArray := createProposalIx VETO 0 0 abiPropKey Pubkey.zero
def vetoProposeAccounts : List TxAccMeta := createProposalMetas abiRealmKey vetoPropKey abiMintKey
def newVeto : List ChainAcct := [mkRealmAcct 50 abiEscBump 2, veto 0 0]

/-- The one address of the record of this voter on the veto. -/
def recordKey1 : Pubkey :=
  ⟨17264435797365405435, 1308202223889996883, 14252662351712611521, 16797847546997688030⟩
def recordKey2 : Pubkey :=
  ⟨6650403771184057638, 10486099777529956932, 9055584485186015677, 5968221069986369687⟩

def voteRecord (k voter : Pubkey) : ChainAcct :=
  ⟨k, abiGovPid, 618_000, patchFieldList VoteRecord.size.toNat
    [ (0, u32ToLeBytes VoteRecord.marker)
    , (8, u64ToLeBytes 1)
    , (VoteRecord.proposalOff.toNat, pubkeyToBytes vetoPropKey)
    , (VoteRecord.voterOff.toNat, pubkeyToBytes voter)
    , (VoteRecord.realmOff.toNat, pubkeyToBytes abiRealmKey) ], false⟩

def vote1Accounts : List TxAccMeta := castVoteMetas vetoPropKey escrowKey recordKey1 abiOwnerKey abiRealmKey
def vote2Accounts : List TxAccMeta := castVoteMetas vetoPropKey escrow2Key recordKey2 voter2Key abiRealmKey
def newVote1 : List ChainAcct :=
  [veto 0 600, escrow 110, voteRecord recordKey1 abiOwnerKey,
    ⟨abiOwnerKey, systemProgId, 3_764_000, mkZeroBytes 0, false⟩]
def newVote2 : List ChainAcct :=
  [veto 0 1000, escrow2 110, voteRecord recordKey2 voter2Key,
    ⟨voter2Key, systemProgId, 4_382_000, mkZeroBytes 0, false⟩]

def vetoAccounts : List TxAccMeta := vetoProposalMetas vetoPropKey abiPropKey abiRealmKey abiMintKey
def newCancel : List ChainAcct := [veto 1 1000, proposal 2 600]

def locked2 : Chain := update passedChain newLock2
def vetoOpen : Chain := update locked2 newVeto
def voted1 : Chain := update vetoOpen newVote1
def voted2 : Chain := update voted1 newVote2
def cancelled : Chain := update voted2 newCancel

/-! ### The calls -/

def lock2Call : LockCoins := call 1 7 passedChain lock2Accounts [voter2Key, escrow2Key] (lockVoteIx 400) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def openVetoCall : Propose := call 3 3 locked2 vetoProposeAccounts [vetoPropKey] vetoData (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vote1Call : Vote := call 4 6 vetoOpen vote1Accounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vote2Call : Vote := call 4 6 voted1 vote2Accounts [voter2Key] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
/-- The first voter tries to vote on the veto again. -/
def againCall : Vote := call 4 6 voted2 vote1Accounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vetoCall : Veto := call 9 4 voted2 vetoAccounts [] vetoProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem vote1_names : vote1Call.proposal.key = vetoPropKey ∧ vote1Call.voter.key = abiOwnerKey := ⟨rfl, rfl⟩
theorem vote2_names : vote2Call.proposal.key = vetoPropKey ∧ vote2Call.voter.key = voter2Key := ⟨rfl, rfl⟩
theorem again_names : againCall.proposal.key = vetoPropKey ∧ againCall.voter.key = abiOwnerKey := ⟨rfl, rfl⟩

theorem pass_leaves : passCall.committed = passedChain := by
  have wrote := (Decide.finalize_wrote _ pass_ok).1
  refine committed_update pass_ok ?_ (Attempt.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, nofun⟩
  exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)

theorem lock2_ok : lock2Call.ok := by locks!
theorem lock2_leaves : lock2Call.committed = locked2 := by lock_leaves! lock2_ok
theorem openVeto_ok : openVetoCall.ok := by proposes!
theorem openVeto_leaves : openVetoCall.committed = vetoOpen := by
  two_records! openVeto_ok, (Propose.wrote _ openVeto_ok).2.1
theorem vote1_ok : vote1Call.ok := by votes!
theorem vote1_leaves : vote1Call.committed = voted1 := by vote_leaves! vote1_ok
theorem vote2_ok : vote2Call.ok := by votes!
theorem vote2_leaves : vote2Call.committed = voted2 := by vote_leaves! vote2_ok

theorem veto_ok : vetoCall.ok := by
  refine (Decide.veto_whoCan _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals reads!
theorem veto_leaves : vetoCall.committed = cancelled := by two_records! veto_ok, (Decide.veto_wrote _ veto_ok).1

/-- The record of the first vote is there, so its address is not unused. -/
theorem again_not_ok : ¬ againCall.ok := fun ok => by
  have unused : againCall.record.old.data.size = 0 := (Vote.vote_onlyIf _ ok).record.2.2
  revert unused
  decide +kernel

/-! ### The history -/

/-- The histories from the empty start to the slot where the first proposal can pass. -/
theorem toEnded : ∃ es, HistoryPath (EntryStep dep) (start systemProgId) es ended := by
  obtain ⟨-, one⟩ := move open_ok open_leaves rfl (by decide +kernel)
  obtain ⟨-, two⟩ := move lock_ok lock_leaves rfl (by decide +kernel)
  obtain ⟨-, three⟩ := move propose_ok propose_leaves rfl (by decide +kernel)
  obtain ⟨-, four⟩ := move vote_ok vote_leaves rfl (by decide +kernel)
  exact ⟨_, .entry given (.entry one (.entry two (.entry three (.entry four
    (.time (c' := ended) (by decide) rfl (.nil _))))))⟩

theorem votes : Reached dispatch dep vetoOpen ∧ Stepped dep vote1Call ∧ Stepped dep vote2Call ∧
    Stepped dep vetoCall ∧ Leads dep passedChain vetoCall.c ∧ Reached dispatch dep passedChain ∧
    Leads dep vote1Call.committed vote2Call.c ∧ Leads dep vote1Call.committed againCall.c ∧
    vote1Call.ok ∧ vote2Call.ok ∧ vetoCall.ok := by
  obtain ⟨es, ended_⟩ := toEnded
  obtain ⟨-, pass⟩ := move pass_ok pass_leaves rfl nofun
  obtain ⟨-, lock2⟩ := move lock2_ok lock2_leaves rfl (by decide +kernel)
  obtain ⟨-, veto_⟩ := move openVeto_ok openVeto_leaves rfl (by decide +kernel)
  obtain ⟨first, toVoted1⟩ := move vote1_ok vote1_leaves rfl (by decide +kernel)
  obtain ⟨second, toVoted2⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  have third : Stepped dep vetoCall := step _ rfl veto_ok nofun
  have toPassed : HistoryPath (EntryStep dep) (start systemProgId) _ passedChain :=
    ended_.append (.entry pass (.nil _))
  have toOpen : HistoryPath (EntryStep dep) passedChain _ vetoOpen := .entry lock2 (.entry veto_ (.nil _))
  have bothVotes : HistoryPath (EntryStep dep) vetoOpen _ voted2 := .entry toVoted1 (.entry toVoted2 (.nil _))
  have between : Leads dep vote1Call.committed voted1 := by
    rw [vote1_leaves]
    exact ⟨_, .nil _⟩
  have later : Leads dep vote1Call.committed voted2 := by
    rw [vote1_leaves]
    exact ⟨_, .entry toVoted2 (.nil _)⟩
  exact ⟨⟨rfl, by decide, _, _, starts_new, toPassed.append toOpen⟩, first, second, third,
    ⟨_, toOpen.append bothVotes⟩, ⟨rfl, by decide, _, _, starts_new, toPassed⟩, between, later,
    vote1_ok, vote2_ok, veto_ok⟩

/-- The premises of `AVetoHitsItsTarget`. -/
theorem vetoHits_premises : ∃ (c : Chain) (k : Pubkey) (d : Veto), OnChain dep c ∧ Leads dep c d.c ∧
    Stepped dep d ∧ d.ok ∧ IsProposal c dep.progId k ∧ (proposalAt c k).realm = d.veto.before.realm ∧
    (proposalAt c k).proposalId = d.veto.before.newValue := by
  obtain ⟨-, -, -, stepped, leads, reached, -, -, -, -, ok⟩ := votes
  have isProposal : IsProposal passedChain dep.progId abiPropKey := by
    unfold IsProposal IsRecord
    decide +kernel
  exact ⟨passedChain, abiPropKey, vetoCall, ⟨reached, by decide⟩, leads, stepped, ok, isProposal,
    by decide +kernel, by decide +kernel⟩

/-- Two people vote on one proposal, one after the other. -/
theorem twoVotes : ∃ d₁ d₂ : Vote, Later dep d₁ d₂ ∧ d₁.ok ∧ d₂.ok ∧ d₁.voter.key ≠ d₂.voter.key ∧
    d₁.proposal.key = d₂.proposal.key := by
  obtain ⟨reached, one, two, -, -, -, between, -, ok1, ok2, -⟩ := votes
  have people : abiOwnerKey ≠ voter2Key := by decide
  exact ⟨vote1Call, vote2Call, ⟨reached, one, two, between⟩, ok1, ok2,
    by rw [vote1_names.2, vote2_names.2]; exact people, vote1_names.1.trans vote2_names.1.symm⟩

/-- Everything that `NoDoubleVote` asks, but the second vote is refused. -/
theorem noDoubleVote_premises : ∃ d₁ d₂ : Vote, Reached dispatch dep d₁.c ∧ Stepped dep d₁ ∧ d₁.ok ∧
    Leads dep d₁.committed d₂.c ∧ d₁.voter.key = d₂.voter.key ∧ d₁.proposal.key = d₂.proposal.key ∧
    d₁.proposal.before.realm = d₂.proposal.before.realm ∧
    d₁.proposal.before.proposalId = d₂.proposal.before.proposalId ∧ ¬ d₂.ok := by
  obtain ⟨reached, one, -, -, -, -, -, later, ok1, -, -⟩ := votes
  have realm : (proposalAt vetoOpen vetoPropKey).realm = (proposalAt voted2 vetoPropKey).realm := by decide +kernel
  have number : (proposalAt vetoOpen vetoPropKey).proposalId = (proposalAt voted2 vetoPropKey).proposalId := by
    decide +kernel
  exact ⟨vote1Call, againCall, reached, one, ok1, later,
    vote1_names.2.trans again_names.2.symm, vote1_names.1.trans again_names.1.symm, realm, number, again_not_ok⟩

/-- `TallyIsTheVotes` on this history: the two votes, of 600 and 400 coins, are all of the tally of the veto. -/
theorem tallyOfTwo : InRow dep (start systemProgId) [vote1Call, vote2Call] voted2 ∧
    vote1Call.escrow.before.amount.toNat = 600 ∧ vote2Call.escrow.before.amount.toNat = 400 ∧
    vote1Call.escrow.before.amount.toNat + vote2Call.escrow.before.amount.toNat ≤
      (proposalAt voted2 vetoPropKey).yesVotes.toNat ∧
    (proposalAt voted2 vetoPropKey).yesVotes.toNat = 1000 := by
  obtain ⟨_, ended_⟩ := toEnded
  obtain ⟨-, pass⟩ := move pass_ok pass_leaves rfl nofun
  obtain ⟨-, lock2⟩ := move lock2_ok lock2_leaves rfl (by decide +kernel)
  obtain ⟨-, veto_⟩ := move openVeto_ok openVeto_leaves rfl (by decide +kernel)
  obtain ⟨first, toVoted1⟩ := move vote1_ok vote1_leaves rfl (by decide +kernel)
  obtain ⟨second, toVoted2⟩ := move vote2_ok vote2_leaves rfl (by decide +kernel)
  have toOpen : HistoryPath (EntryStep dep) (start systemProgId) _ vetoOpen :=
    (ended_.append (.entry pass (.nil _))).append (.entry lock2 (.entry veto_ (.nil _)))
  have whole : HistoryPath (EntryStep dep) (start systemProgId) _ voted2 :=
    toOpen.append (.entry toVoted1 (.entry toVoted2 (.nil _)))
  have row : InRow dep (start systemProgId) [vote1Call, vote2Call] voted2 := by
    refine ⟨⟨_, toOpen⟩, first, ?_, second, ?_⟩
    · rw [vote1_leaves]
      exact ⟨_, .nil _⟩
    · change Leads dep vote2Call.committed voted2
      rw [vote2_leaves]
      exact ⟨_, .nil _⟩
  have empty : OnChain dep (start systemProgId) := ⟨⟨rfl, by decide, _, _, starts_new, .nil _⟩, by decide⟩
  have isProposal : IsProposal voted2 dep.progId vetoPropKey := by
    unfold IsProposal IsRecord
    decide +kernel
  have on1 : vote1Call.proposal.before.realm = (proposalAt voted2 vetoPropKey).realm ∧
      vote1Call.proposal.before.proposalId = (proposalAt voted2 vetoPropKey).proposalId := by decide +kernel
  have on2 : vote2Call.proposal.before.realm = (proposalAt voted2 vetoPropKey).realm ∧
      vote2Call.proposal.before.proposalId = (proposalAt voted2 vetoPropKey).proposalId := by decide +kernel
  have most := (Tally.tallyIsTheVotes dep _ voted2 _ vetoPropKey empty unowned whole isProposal).1
    [vote1Call, vote2Call] row (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro d (rfl | rfl)
      · exact ⟨vote1_ok, vote1_names.1, on1⟩
      · exact ⟨vote2_ok, vote2_names.1, on2⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at most
  exact ⟨row, by decide +kernel, by decide +kernel, most, by decide +kernel⟩

#print axioms tallyOfTwo
#print axioms vetoHits_premises
#print axioms twoVotes
#print axioms noDoubleVote_premises

end Percolator.Governance.Proofs.ExampleVeto

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.ExampleVeto."
