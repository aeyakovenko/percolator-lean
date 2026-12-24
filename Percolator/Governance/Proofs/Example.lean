import LeanSVM.Verify.CallLamports
import LeanSVM.Verify.RecordAddress
import Percolator.Governance.Abi.Governance
import Percolator.Governance.Audit.History

/-!
# Example calls and an example history

A realm opens, a voter locks 600 of 1000 coins, somebody opens a proposal, the voter votes, and the proposal passes.
The kernel runs each instruction on the accounts that the one before it left.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Example
open LeanSVM LeanSVM.Svm.WitnessKit LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Abi Percolator.Governance.Audit

deriving instance DecidableEq for ChainAcct

/-! ### One call -/

/-- A call of the program, with the runtime's own handler for the calls that it makes. -/
def call (op : UInt8) (n : Nat) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (enough : n ≤ ms.length) (fits : AgaveTxBounds c ms sg ix) (opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op) :
    Attempt dispatch op n :=
  { c, pid := abiGovPid, sg, ix, metas := ms, cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
    enough, fits, opcode, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

section Call
variable {op : UInt8} {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
  {enough : n ≤ ms.length} {fits : AgaveTxBounds c ms sg ix} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}

theorem call_start : (call op n c ms sg ix enough fits opcode).start = serializeTx c ms sg ix abiGovPid :=
  serializeTxWithCpi_default ..

theorem call_ok (good : Contract.succeeded (dispatch ACC_MEM_LO (serializeTx c ms sg ix abiGovPid)) = true) :
    (call op n c ms sg ix enough fits opcode).ok := by
  cases run : dispatch ACC_MEM_LO (serializeTx c ms sg ix abiGovPid) with
  | ok _ post => exact ⟨post, by rw [call_start, run]⟩
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good

end Call

/-! ### A chain with some accounts replaced -/

/-- `c` with the accounts `new`. -/
def update (c : Chain) (new : List ChainAcct) : Chain :=
  { c with
    accts := fun k => (new.find? fun a => a.key == k).or (c.accts k)
    keysConsistent := fun k a h => by
      cases found : new.find? fun a => a.key == k with
      | none =>
        rw [found] at h
        exact c.keysConsistent k a h
      | some b =>
        rw [found] at h
        obtain rfl := Option.some.inj h
        simpa using List.find?_some found }

/-- The instruction succeeds and leaves exactly `update c new`. -/
def leaves (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (new : List ChainAcct) : Bool :=
  match dispatch ACC_MEM_LO (serializeTx c ms sg ix abiGovPid) with
  | .ok _ post => new.all (fun a => metaIsWritable ms a.key) && ms.all fun m => !metaIsWritable ms m.key ||
      decide ((commitIx c ms sg post).accts m.key = (update c new).accts m.key)
  | .err _ _ => false

theorem call_leaves {op : UInt8} {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {enough : n ≤ ms.length} {fits : AgaveTxBounds c ms sg ix} {opcode : 0 < ix.size ∧ byteArrayRead ix 0 = op}
    {new : List ChainAcct} (good : leaves c ms sg ix new = true) :
    (call op n c ms sg ix enough fits opcode).ok ∧
      (call op n c ms sg ix enough fits opcode).committed = update c new := by
  unfold leaves at good
  cases run : dispatch ACC_MEM_LO (serializeTx c ms sg ix abiGovPid) with
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good
  | ok _ post =>
    rw [run] at good
    have run' : dispatch ACC_MEM_LO (call op n c ms sg ix enough fits opcode).start = .ok () post := by
      rw [call_start, run]
    refine ⟨⟨post, run'⟩, ?_⟩
    have committed : (call op n c ms sg ix enough fits opcode).committed = commitIx c ms sg post := by
      unfold Attempt.committed
      rw [run']
      rfl
    rw [committed]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at good
    obtain ⟨written, same⟩ := good
    have accts : (commitIx c ms sg post).accts = (update c new).accts := by
      funext k
      by_cases writable : metaIsWritable ms k = true
      · obtain ⟨m, listed, is⟩ := List.any_eq_true.mp writable
        obtain rfl : m.key = k := by simpa using (Bool.and_eq_true_iff.mp is).1
        exact (same m listed).resolve_left (by simp [writable])
      · rw [Handler.commitIx_untouched post k (by simpa using writable)]
        have none_ : new.find? (fun a => a.key == k) = none := List.find?_eq_none.mpr fun a listed is => by
          obtain rfl : a.key = k := by simpa using is
          exact writable (written a listed)
        simp only [update, none_, Option.none_or]
    simp only [commitIx, update] at accts ⊢
    congr 1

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
  ⟨abiVoteRecKey, abiGovPid, 1_670_400, data, false⟩

def newRealm : List ChainAcct := [mkRealmAcct 50 abiEscBump 0]
def newLock : List ChainAcct :=
  [escrow 0, mkSplTokAcct abiOwnTokKey abiOwnerKey 0, mkSplTokAcct abiVaultKey abiEscAuthKey 600]
def newProposal : List ChainAcct := [mkRealmAcct 50 abiEscBump 1, proposal 0 0]
def newVote : List ChainAcct :=
  [proposal 0 600, escrow 60, record, ⟨abiOwnerKey, systemProgId, 3_329_600, mkZeroBytes 0, false⟩]

def opened : Chain := update (start abiGovPid) newRealm
def locked : Chain := update opened newLock
def proposed : Chain := update locked newProposal
def voted : Chain := update proposed newVote
/-- The first slot after voting. -/
def ended : Chain := { voted with slot := 60 }

def lockAccounts : List TxAccMeta :=
  lockVoteMetas abiRealmKey escrowKey abiOwnerKey abiOwnTokKey abiMintKey abiVaultKey
def voteAccounts : List TxAccMeta := castVoteMetas abiPropKey escrowKey abiVoteRecKey abiOwnerKey
def proposeData : ByteArray := createProposalIx SET_RATE 0 77 abiOtherKey Pubkey.zero

theorem open_leaves : leaves (start abiGovPid) initRealmMs [abiRealmKey] initRealmIx50 newRealm = true := by
  decide +kernel
theorem lock_leaves : leaves opened lockAccounts [abiOwnerKey, escrowKey] (lockVoteIx 600) newLock = true := by
  decide +kernel
theorem propose_leaves : leaves locked proposeMs [abiPropKey] proposeData newProposal = true := by
  decide +kernel
theorem vote_leaves : leaves proposed voteAccounts [abiOwnerKey] castVoteIx newVote = true := by
  decide +kernel
theorem pass_ok : Contract.succeeded (dispatch ACC_MEM_LO (serializeTx ended finMs [] finalizeProposalIx abiGovPid)) =
    true := by
  decide +kernel

/-- Everybody can sign, except for the owners of the vaults: only the program signs for those. -/
def dep : Deployment := Deployment.anyone abiGovPid dispatch
  (fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true)
  fun k => ∃ realm, AtCanonical (vaultSeeds realm) abiGovPid k

theorem onlyItSigns : OnlyItSigns dep := by
  intro realm k ⟨bump, address⟩
  obtain ⟨-, -, -, -, off, -⟩ := tryFindPda_some_spec _ _ address
  exact ⟨off, ⟨realm, bump, address⟩, fun signs => signs ⟨realm, bump, address⟩⟩

/-- A successful call that keys on the curve sign is a step of a history. -/
theorem step {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ours : d.pid = abiGovPid) (ok : d.ok)
    (keys : ∀ k ∈ d.sg, Ed25519.isOffCurveBytes (pubkeyToBytes k) = false) : Stepped dep d := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  have policy : CpiPolicyNested dep.progId d.cpi := by
    have := d.policy
    rwa [ours] at this
  refine ⟨ours, ?_⟩
  rw [committed, calls]
  refine .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) policy
    (fun k listed => .inl ⟨trivial, fun off => ?_⟩) d.fits d.unlinked ?_ rfl
  · exact Bool.noConfusion ((keys k listed).symm.trans off)
  · have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
    rw [ours] at start
    rw [← run, start]
    rfl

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

/-! ### The five calls -/

def openCall : OpenRealm := call 0 4 (start abiGovPid) initRealmMs [abiRealmKey] initRealmIx50 (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def lockCall : LockCoins := call 1 7 opened lockAccounts [abiOwnerKey, escrowKey] (lockVoteIx 600) (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def proposeCall : Propose := call 3 3 locked proposeMs [abiPropKey] proposeData (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def voteCall : Vote := call 4 5 proposed voteAccounts [abiOwnerKey] castVoteIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
def passCall : Finalize := call 5 3 ended finMs [] finalizeProposalIx (by decide)
  ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

theorem openRealmPromisesNV : OpenRealmPromisesNV := ⟨openCall, (call_leaves open_leaves).1⟩

theorem proposePromisesNV : ProposePromisesNV := ⟨proposeCall, (call_leaves propose_leaves).1⟩

theorem historyPromisesNV : HistoryPromisesNV := by
  have one := call_leaves (op := 0) (n := 4) (enough := openCall.enough) (fits := openCall.fits)
    (opcode := openCall.opcode) open_leaves
  have two := call_leaves (op := 1) (n := 7) (enough := lockCall.enough) (fits := lockCall.fits)
    (opcode := lockCall.opcode) lock_leaves
  have three := call_leaves (op := 3) (n := 3) (enough := proposeCall.enough) (fits := proposeCall.fits)
    (opcode := proposeCall.opcode) propose_leaves
  have four := call_leaves (op := 4) (n := 5) (enough := voteCall.enough) (fits := voteCall.fits)
    (opcode := voteCall.opcode) vote_leaves
  have pass : passCall.ok := call_ok pass_ok
  have openStep : Stepped dep openCall := step _ rfl one.1 (by decide +kernel)
  have lockStep : Stepped dep lockCall := step _ rfl two.1 (by decide +kernel)
  have proposeStep : Stepped dep proposeCall := step _ rfl three.1 (by decide +kernel)
  have voteStep : Stepped dep voteCall := step _ rfl four.1 (by decide +kernel)
  have passStep : Stepped dep passCall := step _ rfl pass nofun
  have toOpened : EntryStep dep (start abiGovPid) _ opened := one.2 ▸ openStep.2
  have toLocked : EntryStep dep opened _ locked := two.2 ▸ lockStep.2
  have toProposed : EntryStep dep locked _ proposed := three.2 ▸ proposeStep.2
  have toVoted : EntryStep dep proposed _ voted := four.2 ▸ voteStep.2
  have reached : Reached dispatch dep opened :=
    ⟨rfl, by decide, start systemProgId, _, unowned, .entry given (.entry toOpened (.nil _))⟩
  have reachedVote : Reached dispatch dep proposed :=
    ⟨rfl, by decide, start systemProgId, _, unowned,
      .entry given (.entry toOpened (.entry toLocked (.entry toProposed (.nil _))))⟩
  have toVote : ∃ between, HistoryPath (EntryStep dep) lockCall.committed between proposed := by
    rw [show lockCall.committed = locked from two.2]
    exact ⟨_, .entry toProposed (.nil _)⟩
  have toPass : ∃ between, HistoryPath (EntryStep dep) voteCall.committed between ended := by
    rw [show voteCall.committed = voted from four.2]
    exact ⟨_, .time (c' := ended) (by decide) rfl (.nil _)⟩
  exact ⟨dep, lockCall, voteCall, passCall, by decide, onlyItSigns, ⟨reached, lockStep, voteStep, toVote⟩,
    ⟨reachedVote, voteStep, passStep, toPass⟩, two.1, four.1, pass, rfl, rfl⟩

end Percolator.Governance.Proofs.Example
