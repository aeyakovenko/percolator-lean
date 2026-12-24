import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.RecordAddress
import Percolator.Governance.Audit.Decide
import Percolator.Governance.Proofs.Example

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
  ⟨k, abiGovPid, 1_670_400, patchFieldList VoteRecord.size.toNat
    [ (0, u32ToLeBytes VoteRecord.marker)
    , (8, u64ToLeBytes 1)
    , (VoteRecord.proposalOff.toNat, pubkeyToBytes vetoPropKey)
    , (VoteRecord.voterOff.toNat, pubkeyToBytes voter)
    , (VoteRecord.realmOff.toNat, pubkeyToBytes abiRealmKey) ], false⟩

def vote1Accounts : List TxAccMeta := castVoteMetas vetoPropKey escrowKey recordKey1 abiOwnerKey
def vote2Accounts : List TxAccMeta := castVoteMetas vetoPropKey escrow2Key recordKey2 voter2Key
def newVote1 : List ChainAcct :=
  [veto 0 600, escrow 110, voteRecord recordKey1 abiOwnerKey,
    ⟨abiOwnerKey, systemProgId, 1_659_200, mkZeroBytes 0, false⟩]
def newVote2 : List ChainAcct :=
  [veto 0 1000, escrow2 110, voteRecord recordKey2 voter2Key,
    ⟨voter2Key, systemProgId, 3_329_600, mkZeroBytes 0, false⟩]

def vetoAccounts : List TxAccMeta := vetoProposalMetas vetoPropKey abiPropKey abiRealmKey abiMintKey
def newCancel : List ChainAcct := [veto 1 1000, proposal 2 600]

def locked2 : Chain := update passedChain newLock2
def vetoOpen : Chain := update locked2 newVeto
def voted1 : Chain := update vetoOpen newVote1
def voted2 : Chain := update voted1 newVote2
def cancelled : Chain := update voted2 newCancel

theorem pass_leaves : leaves ended finMs [] finalizeProposalIx [proposal 1 600] = true := by decide +kernel
theorem lock2_leaves : leaves passedChain lock2Accounts [voter2Key, escrow2Key] (lockVoteIx 400) newLock2 = true := by
  decide +kernel
theorem open_veto_leaves : leaves locked2 vetoProposeAccounts [vetoPropKey] vetoData newVeto = true := by
  decide +kernel
theorem vote1_leaves : leaves vetoOpen vote1Accounts [abiOwnerKey] castVoteIx newVote1 = true := by decide +kernel
theorem vote2_leaves : leaves voted1 vote2Accounts [voter2Key] castVoteIx newVote2 = true := by decide +kernel
theorem veto_leaves : leaves voted2 vetoAccounts [] vetoProposalIx newCancel = true := by decide +kernel
/-- The first voter tries to vote on the veto again. -/
theorem again_refused : Contract.succeeded
    (dispatch ACC_MEM_LO (serializeTx voted2 vote1Accounts [abiOwnerKey] castVoteIx abiGovPid)) = false := by
  decide +kernel

/-! ### The calls -/

def vote1Call : Vote := call 4 5 vetoOpen vote1Accounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def vote2Call : Vote := call 4 5 voted1 vote2Accounts [voter2Key] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def againCall : Vote := call 4 5 voted2 vote1Accounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
theorem vote1_names : vote1Call.proposal.key = vetoPropKey ∧ vote1Call.voter.key = abiOwnerKey := ⟨rfl, rfl⟩
theorem vote2_names : vote2Call.proposal.key = vetoPropKey ∧ vote2Call.voter.key = voter2Key := ⟨rfl, rfl⟩
theorem again_names : againCall.proposal.key = vetoPropKey ∧ againCall.voter.key = abiOwnerKey := ⟨rfl, rfl⟩
def vetoCall : Veto := call 9 4 voted2 vetoAccounts [] vetoProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem again_not_ok : ¬ againCall.ok := by
  intro ⟨post, run⟩
  have start : againCall.start = serializeTx voted2 vote1Accounts [abiOwnerKey] castVoteIx abiGovPid := call_start
  have bad := again_refused
  rw [← start, run] at bad
  exact Bool.noConfusion bad

/-- A call that leaves `update c new`, signed by keys on the curve, is a step of a history. -/
theorem move {op : UInt8} {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (enough : n ≤ ms.length) (fits : AgaveTxBounds c ms sg ix) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op)
    {new : List ChainAcct} (good : leaves c ms sg ix new = true)
    (keys : ∀ k ∈ sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false) :
    Stepped dep (call op n c ms sg ix enough fits opcode) ∧
      (call op n c ms sg ix enough fits opcode).committed = update c new ∧
      EntryStep dep c (.ours ms sg ix (call op n c ms sg ix enough fits opcode).calls) (update c new) := by
  have done := call_leaves (op := op) (n := n) (enough := enough) (fits := fits) (opcode := opcode) good
  have stepped : Stepped dep (call op n c ms sg ix enough fits opcode) := step _ rfl done.1 keys
  exact ⟨stepped, done.2, done.2 ▸ stepped.2⟩

/-! ### The history -/

/-- The histories from the empty start to the slot where the first proposal can pass. -/
theorem toEnded : ∃ es, HistoryPath (EntryStep dep) (start systemProgId) es ended := by
  have one := (move openCall.enough openCall.fits openCall.opcode (op := 0) open_leaves (by decide +kernel)).2.2
  have two := (move lockCall.enough lockCall.fits lockCall.opcode (op := 1) lock_leaves (by decide +kernel)).2.2
  have three := (move proposeCall.enough proposeCall.fits proposeCall.opcode (op := 3) propose_leaves
    (by decide +kernel)).2.2
  have four := (move voteCall.enough voteCall.fits voteCall.opcode (op := 4) vote_leaves (by decide +kernel)).2.2
  exact ⟨_, .entry given (.entry one (.entry two (.entry three (.entry four
    (.time (c' := ended) (by decide) rfl (.nil _))))))⟩

theorem append {a b c : Chain} {es fs : List TxEntry} (first : HistoryPath (EntryStep dep) a es b)
    (second : HistoryPath (EntryStep dep) b fs c) : HistoryPath (EntryStep dep) a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

theorem votes : Reached dispatch dep vetoOpen ∧ Stepped dep vote1Call ∧ Stepped dep vote2Call ∧
    Stepped dep vetoCall ∧ Leads dep passedChain vetoCall.c ∧ Reached dispatch dep passedChain ∧
    Leads dep vote1Call.committed vote2Call.c ∧ Leads dep vote1Call.committed againCall.c ∧
    vote1Call.ok ∧ vote2Call.ok ∧ vetoCall.ok := by
  obtain ⟨es, ended_⟩ := toEnded
  have pass := (move passCall.enough passCall.fits passCall.opcode (op := 5) pass_leaves nofun).2.2
  have lock2 := (move (n := 7) (c := passedChain) (ms := lock2Accounts) (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (op := 1) (by decide +kernel) lock2_leaves
    (by decide +kernel)).2.2
  have veto_ := (move (n := 3) (c := locked2) (ms := vetoProposeAccounts) (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (op := 3) (by decide +kernel) open_veto_leaves
    (by decide +kernel)).2.2
  have first := move vote1Call.enough vote1Call.fits vote1Call.opcode (op := 4) vote1_leaves (by decide +kernel)
  have second := move vote2Call.enough vote2Call.fits vote2Call.opcode (op := 4) vote2_leaves (by decide +kernel)
  have third := move vetoCall.enough vetoCall.fits vetoCall.opcode (op := 9) veto_leaves nofun
  have toPassed : HistoryPath (EntryStep dep) (start systemProgId) _ passedChain :=
    append ended_ (.entry pass (.nil _))
  have toOpen : HistoryPath (EntryStep dep) passedChain _ vetoOpen := .entry lock2 (.entry veto_ (.nil _))
  have toVoted2 : HistoryPath (EntryStep dep) vetoOpen _ voted2 := .entry first.2.2 (.entry second.2.2 (.nil _))
  have between : Leads dep vote1Call.committed voted1 := by
    rw [show vote1Call.committed = voted1 from first.2.1]
    exact ⟨_, .nil _⟩
  have later : Leads dep vote1Call.committed voted2 := by
    rw [show vote1Call.committed = voted1 from first.2.1]
    exact ⟨_, .entry second.2.2 (.nil _)⟩
  exact ⟨⟨rfl, by decide, _, _, unowned, append toPassed toOpen⟩, first.1, second.1, third.1,
    ⟨_, append toOpen toVoted2⟩, ⟨rfl, by decide, _, _, unowned, toPassed⟩, between, later,
    (call_leaves vote1_leaves).1, (call_leaves vote2_leaves).1, (call_leaves veto_leaves).1⟩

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

#print axioms vetoHits_premises
#print axioms twoVotes
#print axioms noDoubleVote_premises

end Percolator.Governance.Proofs.ExampleVeto

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.ExampleVeto."
