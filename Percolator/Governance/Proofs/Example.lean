import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.RecordAddress
import Percolator.Governance.Abi.Governance
import Percolator.Governance.Audit.History
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Vote
import LeanSVM.Verify.ExampleHistory

/-!
# Example calls and an example history

A realm opens, a voter locks 600 of 1000 coins, somebody opens a proposal, the voter votes, and the proposal passes.
The kernel does not run the program. The page of each instruction says that the call succeeds, and what is proved about
its writes says what the accounts are afterwards.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Example
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit
open LeanSVM.Verify.ExampleHistory hiding call

/-! ### One call -/

/-- A call of the program, with the runtime's own handler for the calls that it makes. -/
abbrev call (op : UInt8) (n : Nat) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (enough : n ≤ ms.length) (fits : AgaveTxBounds c ms sg ix) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) :
    Attempt dispatch op n :=
  ExampleHistory.call dispatch abiGovPid op n c ms sg ix enough fits opcode

/-- `facts!` with what the pages of this program define. -/
macro "reads!" : tactic => `(tactic| (
  try unfold LockCoins.IsNew
  facts! [InRealm, NobodyCanFreeze, OnlyFor, IsKind, InTime, coins, Vote.price, missing, CloseRecord.StillOpen,
    CanonicalBump]))

/-! ### The history -/

/-- An address on the curve, so somebody can hold its private key. -/
abbrev escrowKey : Pubkey := ⟨121, 122, 123, 127⟩

def blank (k who : Pubkey) (size : Nat) : ChainAcct := ⟨k, who, 1_000_000, mkZeroBytes size, false⟩

/-! A second voter, their 400 coins, their escrow, and the proposal of a veto (`ExampleVeto`). -/
abbrev voter2Key : Pubkey := ⟨137, 138, 139, 142⟩
abbrev tok2Key : Pubkey := ⟨145, 146, 147, 150⟩
abbrev escrow2Key : Pubkey := ⟨149, 150, 151, 155⟩
abbrev vetoPropKey : Pubkey := ⟨153, 154, 155, 160⟩

/-- Zeroed accounts of the program `who`, a voter with 600 coins and one with 400, the mint and the vault. -/
def start (who : Pubkey) : Chain :=
  update
    (mkChain
      [ (abiOwnerKey, ⟨abiOwnerKey, systemProgId, 5_000_000, mkZeroBytes 0, false⟩)
      , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 600)
      , (abiMintKey, mkMintAcct 1000)
      , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
      , (splTokenProgId, abiSplProgAcct)
      , (systemProgId, ⟨systemProgId, Pubkey.zero, 1, mkZeroBytes 0, true⟩) ] 10)
    [blank abiRealmKey who GovRealm.size.toNat, blank escrowKey who VoteEscrow.size.toNat,
      blank abiPropKey who GovProposal.size.toNat, blank escrow2Key who VoteEscrow.size.toNat,
      blank vetoPropKey who GovProposal.size.toNat, ⟨voter2Key, systemProgId, 5_000_000, mkZeroBytes 0, false⟩,
      mkSplTokAcct tok2Key voter2Key 400]

def escrow (unlockSlot : UInt64) : ChainAcct := { mkEscrowAcct abiOwnerKey 600 unlockSlot with key := escrowKey }
def proposal (passed : UInt8) (yes : UInt64) : ChainAcct :=
  mkProposalAcct abiPropKey passed SET_RATE 0 0 abiOtherKey 60 1000 yes 77
def record : ChainAcct :=
  let data := patchFieldList VoteRecord.size.toNat
    [ (0, u32ToLeBytes VoteRecord.marker)
    , (VoteRecord.proposalOff.toNat, pubkeyToBytes abiPropKey)
    , (VoteRecord.voterOff.toNat, pubkeyToBytes abiOwnerKey)
    , (VoteRecord.realmOff.toNat, pubkeyToBytes abiRealmKey) ]
  ⟨abiVoteRecKey, abiGovPid, 618_000, data, false⟩

def newRealm : List ChainAcct := [mkRealmAcct 50 abiEscBump 0]
def newLock : List ChainAcct :=
  [escrow 0, mkSplTokAcct abiOwnTokKey abiOwnerKey 0, mkSplTokAcct abiVaultKey abiEscAuthKey 600]
def newProposal : List ChainAcct := [mkRealmAcct 50 abiEscBump 1, proposal 0 0]
def newVote : List ChainAcct :=
  [proposal 0 600, escrow 60, record, ⟨abiOwnerKey, systemProgId, 4_382_000, mkZeroBytes 0, false⟩]

def opened : Chain := update (start abiGovPid) newRealm
def locked : Chain := update opened newLock
def proposed : Chain := update locked newProposal
def voted : Chain := update proposed newVote
/-- The first slot after voting. -/
def ended : Chain := { voted with slot := 60 }

def lockAccounts : List TxAccMeta :=
  lockVoteMetas abiRealmKey escrowKey abiOwnerKey abiOwnTokKey abiMintKey abiVaultKey
def voteAccounts : List TxAccMeta := castVoteMetas abiPropKey escrowKey abiVoteRecKey abiOwnerKey abiRealmKey
def proposeData : ByteArray := createProposalIx SET_RATE 0 77 abiOtherKey Pubkey.zero

/-- Everybody can sign, except for the owners of the vaults: only the program signs for those. -/
def dep : Deployment := Deployment.anyone abiGovPid dispatch
  (fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true)
  fun k => ∃ realm, AtCanonical (vaultSeeds realm) abiGovPid k

/-! ### Only the program signs for the owner of the vault -/

/-- Only the account `abiRealmKey` can be a realm. -/
def OneRealm (c : Chain) : Prop := ∀ k, IsRealm c abiGovPid k → k = abiRealmKey

theorem one_update {c : Chain} (one : OneRealm c) {new : List ChainAcct}
    (no : ∀ a ∈ new, a.key = abiRealmKey ∨ byteArrayReadU32 a.data 0 ≠ GOV_REALM_MAGIC) :
    OneRealm (update c new) := by
  intro k is
  cases found : new.find? (fun a => a.key == k) with
  | none =>
    have same : (update c new).acctOrEmpty k = c.acctOrEmpty k := by
      simp only [update, Chain.acctOrEmpty, found, Option.none_or]
    refine one k ?_
    unfold IsRealm at is ⊢
    rwa [same] at is
  | some a =>
    have same : (update c new).acctOrEmpty k = a := by
      simp only [update, Chain.acctOrEmpty, found, Option.some_or]
    rcases no a (List.mem_of_find?_eq_some found) with key | not
    · exact (eq_of_beq (List.find?_some (p := fun a : ChainAcct => a.key == k) found)).symm.trans key
    · unfold IsRealm IsRecord at is
      rw [same] at is
      exact absurd is.2.2.2 not

theorem alone {c : Chain} (one : OneRealm c) (single : (c.acctOrEmpty abiEscAuthKey).data.size ≠ 355) :
    OnlyItSignsForTheVaults dep c := by
  intro realm k is address
  obtain rfl := one realm is
  have mine : AtCanonical (vaultSeeds abiRealmKey) abiGovPid abiEscAuthKey := canonical (by decide +kernel)
  obtain rfl := mine.unique address
  obtain ⟨bump, found⟩ := address
  obtain ⟨-, -, -, -, off, -⟩ := tryFindPda_some_spec _ _ found
  exact ⟨⟨off, ⟨_, mine⟩, fun signs => signs ⟨_, mine⟩, by decide, by decide⟩, fun shaped => single shaped.2⟩

/-- What a step of the program and of others is when this holds before it. -/
abbrev AloneStep (a : Chain) (e : TxEntry) (b : Chain) : Prop := OnlyItSignsForTheVaults dep a ∧ EntryStep dep a e b

/-- A successful call that keys on the curve sign is a step of a history. -/
theorem step {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ours : d.pid = abiGovPid) (ok : d.ok)
    (keys : ∀ k ∈ d.sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false) : Stepped dep d :=
  stepped d ours ok rfl fun k listed => .inl ⟨trivial, fun off => Bool.noConfusion ((keys k listed).symm.trans off)⟩

/-- A call that leaves `c'`, signed by keys on the curve, is a step of a history. -/
theorem move {op : UInt8} {n : Nat} {d : Attempt dispatch op n} {c' : Chain} (ok : d.ok) (leaves : d.committed = c')
    (ours : d.pid = abiGovPid) (keys : ∀ k ∈ d.sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false) :
    Stepped dep d ∧ EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) c' :=
  have stepped := step d ours ok keys
  ⟨stepped, leaves ▸ stepped.2⟩

/-- The accounts that the System program gives to the program. -/
def programKeys : List Pubkey := [abiRealmKey, escrowKey, abiPropKey, escrow2Key, vetoPropKey]

/-- The accounts that the program does not own yet, and those that the System program then gives it. -/
theorem given : EntryStep dep (start systemProgId) (.other systemProgId) (start abiGovPid) := by
  have same (k : Pubkey) (away : k ∉ programKeys) (who : Pubkey) :
      (start who).accts k = (start systemProgId).accts k := by
    simp only [programKeys, List.mem_cons, List.not_mem_nil, or_false, not_or] at away
    obtain ⟨r, e, p, e2, v⟩ := away
    cases voter : (voter2Key == k) <;> cases token : ((mkSplTokAcct tok2Key voter2Key 400).key == k) <;>
      simp only [start, update, blank, List.find?_cons, voter, token, beq_false_of_ne (Ne.symm r),
        beq_false_of_ne (Ne.symm e), beq_false_of_ne (Ne.symm p), beq_false_of_ne (Ne.symm e2),
        beq_false_of_ne (Ne.symm v), List.find?_nil]
  have three (k : Pubkey) (near : ¬ k ∉ programKeys) :
      ∃ size, ∀ who, (start who).accts k = some (blank k who size) := by
    by_cases r : k = abiRealmKey
    · subst r
      exact ⟨_, fun _ => rfl⟩
    by_cases e : k = escrowKey
    · subst e
      exact ⟨_, fun _ => rfl⟩
    by_cases p : k = abiPropKey
    · subst p
      exact ⟨_, fun _ => rfl⟩
    by_cases e2 : k = escrow2Key
    · subst e2
      exact ⟨_, fun _ => rfl⟩
    by_cases v : k = vetoPropKey
    · subst v
      exact ⟨_, fun _ => rfl⟩
    refine absurd (fun listed => ?_) near
    simp only [programKeys, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h | h | h | h
    · exact r h
    · exact e h
    · exact p h
    · exact e2 h
    · exact v h
  refine .other (by decide) ⟨Nat.le_refl _, fun k a found foreign => ?_, fun target k b _ before found owned i _ => ?_,
    fun token => absurd token (by decide)⟩ rfl
  · by_cases away : k ∉ programKeys
    · exact ⟨a.lamports, Nat.le_refl _, (same k away _).trans found⟩
    · obtain ⟨size, is⟩ := three k away
      obtain rfl := Option.some.inj ((is _).symm.trans found)
      exact absurd rfl foreign
  · by_cases away : k ∉ programKeys
    · rw [same k away] at found
      rcases before with none_ | ⟨a, was, other⟩
      · exact nomatch none_.symm.trans found
      · obtain rfl := Option.some.inj (was.symm.trans found)
        exact absurd owned other
    · obtain ⟨size, is⟩ := three k away
      obtain rfl := Option.some.inj ((is _).symm.trans found)
      exact byteArrayRead_mkZeroBytes size i

theorem unowned (k : Pubkey) : ((start systemProgId).acctOrEmpty k).owner ≠ abiGovPid := by
  cases found : (start systemProgId).accts k with
  | none =>
    simp only [Chain.acctOrEmpty, found]
    decide
  | some a =>
    simp only [Chain.acctOrEmpty, found]
    have all : ∀ x ∈ [abiRealmKey, escrowKey, abiPropKey, escrow2Key, vetoPropKey, voter2Key, tok2Key, abiOwnerKey,
        abiOwnTokKey, abiMintKey, abiVaultKey, splTokenProgId, systemProgId],
        ((start systemProgId).accts x).all (·.owner != abiGovPid) = true := by decide
    by_cases listed : k ∈ [abiRealmKey, escrowKey, abiPropKey, escrow2Key, vetoPropKey, voter2Key, tok2Key,
        abiOwnerKey, abiOwnTokKey, abiMintKey, abiVaultKey, splTokenProgId, systemProgId]
    · have := all k listed
      rw [found] at this
      simpa using this
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at listed
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4⟩ := listed
      have token : ((mkSplTokAcct tok2Key voter2Key 400).key == k) = false := beq_false_of_ne (Ne.symm a7)
      simp [start, update, blank, mkChain, List.find?_cons, token, beq_false_of_ne (Ne.symm a1),
        beq_false_of_ne (Ne.symm a2), beq_false_of_ne (Ne.symm a3), beq_false_of_ne (Ne.symm a4),
        beq_false_of_ne (Ne.symm a5), beq_false_of_ne (Ne.symm a6), beq_false_of_ne (Ne.symm a8),
        beq_false_of_ne (Ne.symm a9), beq_false_of_ne (Ne.symm b1), beq_false_of_ne (Ne.symm b2),
        beq_false_of_ne (Ne.symm b3), beq_false_of_ne (Ne.symm b4)] at found

/-- Every account has lamports before the first call. -/
theorem funded {k : Pubkey} {a : ChainAcct} (found : (start systemProgId).accts k = some a) : a.lamports ≠ 0 := by
  simp only [start, update, mkChain] at found
  rcases Option.or_eq_some_iff.mp found with new | ⟨-, old⟩
  · have all : ∀ x ∈ [blank abiRealmKey systemProgId GovRealm.size.toNat,
        blank escrowKey systemProgId VoteEscrow.size.toNat, blank abiPropKey systemProgId GovProposal.size.toNat,
        blank escrow2Key systemProgId VoteEscrow.size.toNat, blank vetoPropKey systemProgId GovProposal.size.toNat,
        ⟨voter2Key, systemProgId, 5_000_000, mkZeroBytes 0, false⟩, mkSplTokAcct tok2Key voter2Key 400],
        x.lamports ≠ 0 := by decide +kernel
    exact all a (List.mem_of_find?_eq_some new)
  · obtain ⟨e, seen, rfl⟩ := Option.map_eq_some_iff.mp old
    have all : ∀ x ∈ [(abiOwnerKey, (⟨abiOwnerKey, systemProgId, 5_000_000, mkZeroBytes 0, false⟩ : ChainAcct)),
        (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 600), (abiMintKey, mkMintAcct 1000),
        (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0), (splTokenProgId, abiSplProgAcct),
        (systemProgId, ⟨systemProgId, Pubkey.zero, 1, mkZeroBytes 0, true⟩)], x.2.lamports ≠ 0 := by decide +kernel
    exact all e (List.mem_of_find?_eq_some seen)

theorem starts_new : StartsNew abiGovPid (start systemProgId) := ⟨unowned, fun _ _ => funded⟩

theorem one_start {who : Pubkey} (either : who = systemProgId ∨ who = abiGovPid) : OneRealm (start who) := by
  refine one_update (fun k is => ?_) (by rcases either with rfl | rfl <;> decide +kernel)
  have entries : ∀ e ∈ [(abiOwnerKey, (⟨abiOwnerKey, systemProgId, 5_000_000, mkZeroBytes 0, false⟩ : ChainAcct)),
      (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 600), (abiMintKey, mkMintAcct 1000),
      (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0), (splTokenProgId, abiSplProgAcct),
      (systemProgId, ⟨systemProgId, Pubkey.zero, 1, mkZeroBytes 0, true⟩)], e.2.owner ≠ abiGovPid := by decide +kernel
  have owner := is.2.1
  simp only [mkChain, Chain.acctOrEmpty] at owner
  split at owner
  · next a found =>
    obtain ⟨e, seen, rfl⟩ := Option.map_eq_some_iff.mp found
    exact absurd owner (entries e (List.mem_of_find?_eq_some seen))
  · exact absurd owner (show systemProgId ≠ abiGovPid by decide)

theorem one_opened : OneRealm opened := one_update (one_start (.inr rfl)) (by decide +kernel)
theorem one_locked : OneRealm locked := one_update one_opened (by decide +kernel)
theorem one_proposed : OneRealm proposed := one_update one_locked (by decide +kernel)
theorem one_ended : OneRealm ended := one_update (c := proposed) (new := newVote) one_proposed (by decide +kernel)

/-! ### The five calls -/

def openCall : OpenRealm := call 0 4 (start abiGovPid) initRealmMs [abiRealmKey] initRealmIx50 (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def lockCall : LockCoins := call 1 7 opened lockAccounts [abiOwnerKey, escrowKey] (lockVoteIx 600) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def proposeCall : Propose := call 3 3 locked proposeMs [abiPropKey] proposeData (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def voteCall : Vote := call 4 6 proposed voteAccounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def passCall : Finalize := call 5 3 ended finMs [] finalizeProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-! ### They succeed, and what they leave -/

theorem open_ok : openCall.ok := (Percolator.Governance.Proofs.OpenRealm.whoCan _).mpr {
  accounts := by reads!
  data := by reads!
  realm := by reads!
  mint := by reads!
  vault := by reads!
  authority := canonical (by decide +kernel) }

theorem open_leaves : openCall.committed = opened := by
  have wrote := (Percolator.Governance.Proofs.OpenRealm.wrote _ open_ok).1
  refine committed_update open_ok (new := newRealm) ?_ (openCall.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, nofun⟩
  exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)

/-- A concrete lock succeeds. -/
macro "locks!" : tactic => `(tactic| (
  refine Lock.lock_works _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
  rotate_right
  · constructor
    all_goals decide +kernel
  all_goals reads!))

/-- What a concrete lock leaves: the escrow and the two token accounts. -/
macro "lock_leaves! " ok:term : tactic => `(tactic| (
  have wrote := Lock.lock_wrote _ $ok
  have sent := (Lock.lock_effect _ $ok).2.1
  refine committed_update $ok ?_ (Attempt.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩
  · exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)
  · exact spent_at $ok sent rfl (by decide +kernel)
  · exact received_at $ok sent rfl (by decide +kernel)))

theorem lock_ok : lockCall.ok := by locks!
theorem lock_leaves : lockCall.committed = locked := by lock_leaves! lock_ok

/-- A concrete proposal is opened. -/
macro "proposes!" : tactic => `(tactic| (
  refine (Propose.whoCan _).mpr ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals reads!))

/-- What a concrete call leaves that wrote two records. -/
macro "two_records! " ok:term ", " wrote:term : tactic => `(tactic| (
  have wrote := $wrote
  refine committed_update $ok ?_ (Attempt.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩
  · exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)
  · exact (wrote_at wrote (List.Mem.tail _ (List.Mem.head _)) (by decide) (by decide +kernel)).trans
      (by decide +kernel)))

theorem propose_ok : proposeCall.ok := by proposes!
theorem propose_leaves : proposeCall.committed = proposed := by
  two_records! propose_ok, (Propose.wrote _ propose_ok).2.1

/-- A concrete vote succeeds. -/
macro "votes!" : tactic => `(tactic| (
  refine Vote.vote_works _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, canonical ?_, ?_⟩ ?_ ⟨?_, ?_, fun _ => ?_⟩ ?_ ?_ ?_
  all_goals reads!))

/-- What a concrete vote leaves: the proposal, the escrow, the new record and its payer. -/
macro "vote_leaves! " ok:term : tactic => `(tactic| (
  have made := (Vote.vote_made _ $ok).2
  have wrote := made.wrote
  have new := created_at made.created
  refine committed_update $ok ?_ (Attempt.onlyChanges wrote (by decide) (by decide)) (by decide)
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩⟩⟩
  · exact (wrote_at wrote (List.Mem.head _) (by decide) (by decide +kernel)).trans (by decide +kernel)
  · exact (wrote_at wrote (List.Mem.tail _ (List.Mem.head _)) (by decide) (by decide +kernel)).trans
      (by decide +kernel)
  · exact new.1.trans (by decide +kernel)
  · exact new.2.trans (by decide +kernel)))

theorem vote_ok : voteCall.ok := by votes!
theorem vote_leaves : voteCall.committed = voted := by vote_leaves! vote_ok

theorem pass_ok : passCall.ok := (Decide.finalize_whoCan _).mpr {
  accounts := by reads!
  proposal := by reads!
  realm := by reads!
  mint := by reads!
  undecided := by reads!
  time := by
    reads!
  majority := by
    reads! }

theorem openRealmPromisesNV : OpenRealmPromisesNV := ⟨openCall, open_ok⟩

theorem proposePromisesNV : ProposePromisesNV := ⟨proposeCall, propose_ok⟩

/-- The history from the empty start to the slot where the proposal can pass. -/
theorem ended_alone : ∃ es, HistoryPath AloneStep (start systemProgId) es ended := by
  obtain ⟨-, one⟩ := move open_ok open_leaves rfl (by decide +kernel)
  obtain ⟨-, two⟩ := move lock_ok lock_leaves rfl (by decide +kernel)
  obtain ⟨-, three⟩ := move propose_ok propose_leaves rfl (by decide +kernel)
  obtain ⟨-, four⟩ := move vote_ok vote_leaves rfl (by decide +kernel)
  exact ⟨_, .entry ⟨alone (one_start (.inl rfl)) (by decide +kernel), given⟩
    (.entry ⟨alone (one_start (.inr rfl)) (by decide +kernel), one⟩ (.entry ⟨alone one_opened (by decide +kernel), two⟩
    (.entry ⟨alone one_locked (by decide +kernel), three⟩ (.entry ⟨alone one_proposed (by decide +kernel), four⟩
    (.time (c' := ended) (by decide) rfl (.nil _))))))⟩

theorem historyPromisesNV : HistoryPromisesNV := by
  obtain ⟨-, toOpened⟩ := move open_ok open_leaves rfl (by decide +kernel)
  obtain ⟨lockStep, toLocked⟩ := move lock_ok lock_leaves rfl (by decide +kernel)
  obtain ⟨-, toProposed⟩ := move propose_ok propose_leaves rfl (by decide +kernel)
  obtain ⟨voteStep, toVoted⟩ := move vote_ok vote_leaves rfl (by decide +kernel)
  have passStep : Stepped dep passCall := step _ rfl pass_ok nofun
  have reached : Reached dispatch dep opened :=
    ⟨rfl, by decide, start systemProgId, _, starts_new, .entry given (.entry toOpened (.nil _))⟩
  have reachedVote : Reached dispatch dep proposed :=
    ⟨rfl, by decide, start systemProgId, _, starts_new,
      .entry given (.entry toOpened (.entry toLocked (.entry toProposed (.nil _))))⟩
  have toVote : ∃ between, HistoryPath (EntryStep dep) lockCall.committed between proposed := by
    rw [lock_leaves]
    exact ⟨_, .entry toProposed (.nil _)⟩
  have toPass : ∃ between, HistoryPath (EntryStep dep) voteCall.committed between ended := by
    rw [vote_leaves]
    exact ⟨_, .time (c' := ended) (by decide) rfl (.nil _)⟩
  exact ⟨dep, lockCall, voteCall, passCall, by decide,
    ⟨rfl, by decide, by decide, _, ended_alone.choose, starts_new, ended_alone.choose_spec⟩,
    ⟨reached, lockStep, voteStep, toVote⟩,
    ⟨reachedVote, voteStep, passStep, toPass⟩, lock_ok, vote_ok, pass_ok, rfl, rfl⟩

end Percolator.Governance.Proofs.Example
