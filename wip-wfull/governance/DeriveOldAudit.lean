import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.HistoryVault
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote

/-! Not for main. The three statements of the old page `Governance/Audit/Governance.lean` (deleted in 252c3b49) that
were not derived, from sentences 1 to 3 of `Audit/History` and the `Effect` of each operation.

GovernanceRejectsUnknownOpcode: `unknown_refused` (every chain). The operations are 0 to 9 now; 10 is refused too.
EscrowBytesOnlyOwnerOrVoteLock: weaker: `escrow_only_owner` (reached chains); lost: an unchanged escrow is said to hold
  the same record, not the same bytes; said of a chain that Governance has reached, not of any chain
EscrowGenesisAndPreservation: weaker: `escrow_solvent`, `opened_vault`; lost: of any chain that had the old solvency,
  only of reached chains; the premise about signers is now `OnlyItSigns`

Old operation numbers 4 (vote) and 7 (close the escrow) are 4 and 6 now. The `_proved` theorems at the end use the
proofs of the pages, so their only premise about the chain is `OnChain` (reached, and not at the token program).
-/
set_option autoImplicit false

namespace Percolator.Governance.OldAuditDerive
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Audit

/-- Old `GovernanceRejectsUnknownOpcode`: no transaction runs the program on empty data or on an operation above 9. -/
theorem unknown_refused (described : EveryCallIsDescribed) (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta)
    (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall) (here : dep.entrypoint = dispatch)
    (bad : data.size = 0 ∨ 10 ≤ (byteArrayRead data 0).toNat) :
    ¬ EntryStep dep c (.ours ms signers data calls) c' := by
  intro step
  have no {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (small : op.toNat < 10)
      (ran : Ran d dep c (.ours ms signers data calls) c') : False := by
    obtain ⟨-, -, -, -, entry⟩ := ran
    have same : data = d.ix := by injection entry
    obtain ⟨some_, first⟩ := d.opcode
    rw [← same] at some_ first
    rcases bad with empty | big
    · omega
    · rw [first] at big
      omega
  rcases described dep c c' ms signers data calls here step with
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩
  all_goals exact no d (by decide) ran

/-- The escrow at `k` is there as before, with the same record. -/
def Same (c c' : Chain) (pid k : Pubkey) : Prop := IsEscrow c' pid k ∧ escrowAt c' k = escrowAt c k

theorem same_of_acct {c c' : Chain} {pid k : Pubkey} (is : IsEscrow c pid k)
    (kept : c'.acctOrEmpty k = c.acctOrEmpty k) : Same c c' pid k := by
  unfold Same IsEscrow escrowAt at *
  rw [kept]
  exact ⟨is, rfl⟩

/-- Only the lamports moved, and not down to 0. -/
theorem same_of_lamports {c c' : Chain} {pid k : Pubkey} (is : IsEscrow c pid k) (l : UInt64) (some_ : l ≠ 0)
    (moved : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l }) : Same c c' pid k := by
  unfold Same IsEscrow escrowAt at *
  rw [moved]
  exact ⟨⟨some_, is.2⟩, rfl⟩

/-- An account whose first four bytes are not the escrow's mark is another account. -/
theorem other {c : Chain} {pid k x : Pubkey} {p : Pubkey} {size : UInt64} {tag : UInt32} (is : IsEscrow c pid k)
    (record : IsRecord (c.acctOrEmpty x) p size tag) (differs : tag ≠ GOV_ESCROW_MAGIC) : k ≠ x := by
  intro same
  subst same
  exact differs (record.2.2.2.symm.trans is.2.2.2)

/-- An account that has lamports after the call is as the program left it. -/
theorem after_alive {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) {k : Pubkey}
    (alive : (d.after.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
  rw [d.after_eq ok] at alive ⊢
  cases found : d.committed.accts k with
  | none => simp only [Chain.acctOrEmpty, removeEmptied, found]
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · have removed : (removeEmptied d.c d.committed).accts k = none := by
        simp only [removeEmptied, found]
        exact ite_eq_left gone
      simp only [Chain.acctOrEmpty, removed] at alive
      exact absurd rfl alive
    · have stays : (removeEmptied d.c d.committed).accts k = some a := by
        simp only [removeEmptied, found]
        exact ite_eq_right gone
      simp only [Chain.acctOrEmpty, stays, found]

/-- A receiver of rent keeps everything but has more lamports. -/
theorem received {R S : Type} {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (closed : AttemptAccount R)
    (receiver : AttemptAccount S) (receiverIs : receiver.new = d.after.acctOrEmpty receiver.key)
    (receiverOld : receiver.old = d.c.acctOrEmpty receiver.key) (ok : d.ok) (to : ClosedTo closed receiver)
    {pid : Pubkey} (is : IsEscrow d.c pid receiver.key) : Same d.c d.committed pid receiver.key := by
  obtain ⟨-, kept, sum⟩ := to
  have alive : receiver.new.lamports ≠ 0 := by
    intro zero
    have nat : receiver.old.lamports.toNat = 0 := by
      have := congrArg UInt64.toNat zero
      simp only [UInt64.toNat_zero] at this
      omega
    rw [receiverOld] at nat
    exact is.1 (UInt64.toNat_inj.mp nat)
  have committed : d.committed.acctOrEmpty receiver.key = receiver.new := by
    rw [receiverIs] at alive ⊢
    exact (after_alive d ok alive).symm
  refine same_of_lamports is receiver.new.lamports alive ?_
  rw [committed, ← receiverOld]
  exact kept

/-- What a vote leaves of an escrow: still a record of the program with the same realm, owner and coins, locked at
least as long. (The old sentence did not speak of its lamports either.) -/
def VoteKept (c c' : Chain) (pid k : Pubkey) : Prop :=
  (c'.acctOrEmpty k).owner = pid ∧ (c'.acctOrEmpty k).data.size = VoteEscrow.size.toNat ∧
  byteArrayReadU32 (c'.acctOrEmpty k).data 0 = GOV_ESCROW_MAGIC ∧ (escrowAt c' k).realm = (escrowAt c k).realm ∧
  (escrowAt c' k).owner = (escrowAt c k).owner ∧ (escrowAt c' k).amount = (escrowAt c k).amount ∧
  (escrowAt c k).unlockSlot.toNat ≤ (escrowAt c' k).unlockSlot.toNat

/-- Old `EscrowBytesOnlyOwnerOrVoteLock`. Operations: 1 lock, 2 unlock, 4 vote, 6 close the escrow. -/
theorem escrow_only_owner (described : EveryCallIsDescribed) (onlyOwner : OnlyTheOwnerChangesAnEscrow)
    (openRealm : OpenRealm.Effect) (vote : Vote.Effect) (propose : Propose.Effect) (finalize : Finalize.Effect)
    (veto : Veto.Effect) (closeEscrow : CloseEscrow.Effect) (closeRecord : CloseRecord.Effect)
    (closeProposal : CloseProposal.Effect) (closeEscrowWho : CloseEscrow.WhoCan) (voteOnly : Vote.OnlyIf)
    (openWho : OpenRealm.WhoCan) (proposeWho : Propose.WhoCan) (finalizeWho : Finalize.WhoCan)
    (vetoWho : Veto.WhoCan) (closeRecordWho : CloseRecord.WhoCan) (closeProposalWho : CloseProposal.WhoCan)
    (dep : Deployment) (c c' : Chain) (entry : TxEntry) (k : Pubkey) (on : OnChain dep c)
    (step : EntryStep dep c entry c') (is : IsEscrow c dep.progId k) :
    Same c c' dep.progId k ∨
    ∃ ms signers data calls, entry = .ours ms signers data calls ∧ (escrowAt c k).owner ∈ signers ∧ 0 < data.size ∧
      (byteArrayRead data 0 = 1 ∨ byteArrayRead data 0 = 2 ∨
       (byteArrayRead data 0 = 6 ∧ (escrowAt c k).amount = 0 ∧ (escrowAt c k).unlockSlot ≤ c.slot) ∨
       (byteArrayRead data 0 = 4 ∧ VoteKept c c' dep.progId k)) := by
  rcases onlyOwner dep c c' entry k on step is with same | ⟨ms, signers, data, calls, rfl, signed⟩
  · exact .inl same
  have here : dep.entrypoint = dispatch := on.1.1
  -- what is left to say of an operation that writes escrows
  have says {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ran : Ran d dep c (.ours ms signers data calls) c') :
      0 < data.size ∧ byteArrayRead data 0 = op ∧ d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.pid = dep.progId := by
    obtain ⟨ok, pid, before, after, entry⟩ := ran
    have same : data = d.ix := by injection entry
    exact ⟨same ▸ d.opcode.1, same ▸ d.opcode.2, ok, before, after, pid⟩
  have answer (size : 0 < data.size)
      (which : byteArrayRead data 0 = 1 ∨ byteArrayRead data 0 = 2 ∨
       (byteArrayRead data 0 = 6 ∧ (escrowAt c k).amount = 0 ∧ (escrowAt c k).unlockSlot ≤ c.slot) ∨
       (byteArrayRead data 0 = 4 ∧ VoteKept c c' dep.progId k)) :
      ∃ ms' signers' data' calls', (TxEntry.ours ms signers data calls) = .ours ms' signers' data' calls' ∧
        (escrowAt c k).owner ∈ signers' ∧ 0 < data'.size ∧ (byteArrayRead data' 0 = 1 ∨ byteArrayRead data' 0 = 2 ∨
         (byteArrayRead data' 0 = 6 ∧ (escrowAt c k).amount = 0 ∧ (escrowAt c k).unlockSlot ≤ c.slot) ∨
         (byteArrayRead data' 0 = 4 ∧ VoteKept c c' dep.progId k)) :=
    ⟨ms, signers, data, calls, rfl, signed, size, which⟩
  rcases described dep c c' ms signers data calls here step with
    ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩ | ⟨d, ran⟩
  all_goals obtain ⟨size, first, ok, before, after, pid⟩ := says d ran
  all_goals subst before after
  -- 0: open a realm
  · refine .inl (same_of_acct is ((openRealm d ok).2.2.1 k ?_))
    have new := ((openWho d).mp ok).realm.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact other is new (by decide)
  -- 1: lock
  · exact .inr (answer size (.inl first))
  -- 2: unlock
  · exact .inr (answer size (.inr (.inl first)))
  -- 3: propose
  · have allowed := (proposeWho d).mp ok
    refine .inl (same_of_acct is ((propose d ok).2.2.2.2.1 k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other is allowed.realm.2 (by decide), other is allowed.proposal.2.2 (by decide)⟩
  -- 4: vote
  · have allowed := voteOnly d ok
    obtain ⟨-, -, escrow, escrowData, -, -, -, -, price, others, -⟩ := vote d ok
    have data_ {x : Pubkey} (kept : (d.committed.acctOrEmpty x) = { d.c.acctOrEmpty x with
        lamports := (d.committed.acctOrEmpty x).lamports }) (isX : IsEscrow d.c dep.progId x) :
        VoteKept d.c d.committed dep.progId x := by
      unfold VoteKept escrowAt
      rw [kept]
      exact ⟨isX.2.1, isX.2.2.1, isX.2.2.2, rfl, rfl, rfl, Nat.le_refl _⟩
    have untouched_ (kept : d.committed.acctOrEmpty k = d.c.acctOrEmpty k) : VoteKept d.c d.committed dep.progId k :=
      data_ (by rw [kept]) is
    refine .inr (answer size (.inr (.inr (.inr ⟨first, ?_⟩))))
    by_cases mine : k = d.escrow.key
    · subst mine
      have alive : (d.after.acctOrEmpty d.escrow.key).lamports ≠ 0 := by
        have whole : d.after.acctOrEmpty d.escrow.key = { d.c.acctOrEmpty d.escrow.key with
            data := (d.after.acctOrEmpty d.escrow.key).data } := escrowData.2.1
        rw [whole]
        exact is.1
      have committed := after_alive d ok alive
      have whole : d.committed.acctOrEmpty d.escrow.key = { d.c.acctOrEmpty d.escrow.key with
          data := (d.committed.acctOrEmpty d.escrow.key).data } := by
        rw [← committed]
        exact escrowData.2.1
      have size_ : (d.committed.acctOrEmpty d.escrow.key).data.size = VoteEscrow.size.toNat :=
        by
          rw [← committed]
          exact (show (d.after.acctOrEmpty d.escrow.key).data.size = (d.c.acctOrEmpty d.escrow.key).data.size from
            escrowData.2.2).trans is.2.2.1
      have record : escrowAt d.committed d.escrow.key = { escrowAt d.c d.escrow.key with
          unlockSlot := max (escrowAt d.c d.escrow.key).unlockSlot d.proposal.before.votingEndSlot } := by
        unfold escrowAt
        rw [← committed]
        exact escrow
      have mark : byteArrayReadU32 (d.committed.acctOrEmpty d.escrow.key).data 0 = GOV_ESCROW_MAGIC :=
        (congrArg VoteEscrow.magic record).trans is.2.2.2
      have owner : (d.committed.acctOrEmpty d.escrow.key).owner = dep.progId := by
        rw [whole]
        exact is.2.1
      unfold VoteKept
      rw [record]
      refine ⟨owner, size_, mark, rfl, rfl, rfl, ?_⟩
      change _ ≤ (if _ then _ else _ : UInt64).toNat
      split
      · next le => exact UInt64.le_iff_toNat_le.mp le
      · exact Nat.le_refl _
    by_cases payer : k = d.voter.key
    · subst payer
      exact data_ price.2 is
    refine untouched_ (others k ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨other is allowed.proposal.2 (by decide), mine, fun same => ?_, payer⟩
    have unused : (d.c.acctOrEmpty d.record.key).data.size = 0 := allowed.record.2.2
    rw [← same, is.2.2.1] at unused
    exact absurd unused (by decide)
  -- 5: finalize
  · have allowed := (finalizeWho d).mp ok
    refine .inl (same_of_acct is ((finalize d ok).2.2.1 k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact other is allowed.proposal.2 (by decide)
  -- 6: close an escrow
  · have allowed := (closeEscrowWho d).mp ok
    obtain ⟨to, others, -⟩ := closeEscrow d ok
    by_cases mine : k = d.escrow.key
    · subst mine
      exact .inr (answer size (.inr (.inr (.inl ⟨first, allowed.empty, allowed.over⟩))))
    by_cases payer : k = d.owner.key
    · subst payer
      exact .inl (received d d.escrow d.owner rfl rfl ok to is)
    refine .inl (same_of_acct is (others k ?_))
    simp [mine, payer]
  -- 7: close the record of a vote
  · have allowed := (closeRecordWho d).mp ok
    obtain ⟨to, others, -⟩ := closeRecord d ok
    by_cases payer : k = d.voter.key
    · subst payer
      exact .inl (received d d.record d.voter rfl rfl ok to is)
    refine .inl (same_of_acct is (others k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other is allowed.record.2 (by decide), payer⟩
  -- 8: close a proposal
  · have allowed := (closeProposalWho d).mp ok
    obtain ⟨to, others, -⟩ := closeProposal d ok
    by_cases payer : k = d.receiver.key
    · subst payer
      exact .inl (received d d.proposal d.receiver rfl rfl ok to is)
    refine .inl (same_of_acct is (others k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other is allowed.proposal.2 (by decide), payer⟩
  -- 9: veto
  · have allowed := (vetoWho d).mp ok
    refine .inl (same_of_acct is ((veto d ok).2.2.2.2.1 k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other is allowed.veto.2 (by decide), other is allowed.proposal.2 (by decide)⟩

/-- Old `EscrowGenesisAndPreservation`, on every chain that Governance has reached: the vault of a realm is a token
account that only the realm's address can spend from, and holds at least what all its escrows hold. -/
theorem escrow_solvent (holds : TheVaultHoldsEveryStake) (dep : Deployment) (c : Chain) (realm : Pubkey)
    (on : OnChain dep c) (only : OnlyItSigns dep) (is : IsRealm c dep.progId realm) :
    (∃ authority, AtCanonical (vaultSeeds realm) dep.progId authority ∧
      OnlyFor (c.acctOrEmpty (realmAt c realm).escrowVault) (realmAt c realm).mint authority) ∧
    ∀ escrows : List Pubkey, escrows.Nodup →
      (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = realm) →
      (escrows.map fun k => (escrowAt c k).amount.toNat).sum ≤
        (c.acctOrEmpty (realmAt c realm).escrowVault).splAmount.toNat :=
  holds dep c realm on only is

/-- The old genesis part: the realm that was just opened names the vault that was passed, so `escrow_solvent` speaks of
that vault. -/
theorem opened_vault (effect : OpenRealm.Effect) (d : OpenRealm) (ok : d.ok) :
    d.realm.after.escrowVault = d.vault.key ∧ d.realm.after.mint = d.mint.key := by
  obtain ⟨⟨_, -, after⟩, -⟩ := effect d ok
  rw [after]
  exact ⟨rfl, rfl⟩

/-! ### With the proofs of the pages: no premise about the program is left -/

open Percolator.Governance.Proofs

theorem unknown_refused_proved (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (signers : List Pubkey)
    (data : ByteArray) (calls : List CpiCall) (here : dep.entrypoint = dispatch)
    (bad : data.size = 0 ∨ 10 ≤ (byteArrayRead data 0).toNat) :
    ¬ EntryStep dep c (.ours ms signers data calls) c' :=
  unknown_refused History.described dep c c' ms signers data calls here bad

theorem escrow_only_owner_proved (dep : Deployment) (c c' : Chain) (entry : TxEntry) (k : Pubkey)
    (on : OnChain dep c) (step : EntryStep dep c entry c') (is : IsEscrow c dep.progId k) :
    Same c c' dep.progId k ∨
    ∃ ms signers data calls, entry = .ours ms signers data calls ∧ (escrowAt c k).owner ∈ signers ∧ 0 < data.size ∧
      (byteArrayRead data 0 = 1 ∨ byteArrayRead data 0 = 2 ∨
       (byteArrayRead data 0 = 6 ∧ (escrowAt c k).amount = 0 ∧ (escrowAt c k).unlockSlot ≤ c.slot) ∨
       (byteArrayRead data 0 = 4 ∧ VoteKept c c' dep.progId k)) :=
  escrow_only_owner History.described History.onlyTheOwnerChangesAnEscrow OpenRealm.effect Vote.vote_effect
    Propose.effect Decide.finalize_effect Decide.veto_effect Close.escrow_effect Vote.record_effect
    Close.proposal_effect Close.escrow_whoCan Vote.vote_onlyIf OpenRealm.whoCan Propose.whoCan Decide.finalize_whoCan
    Decide.veto_whoCan Vote.record_whoCan Close.proposal_whoCan dep c c' entry k on step is

theorem escrow_solvent_proved (dep : Deployment) (c : Chain) (realm : Pubkey) (on : OnChain dep c)
    (only : OnlyItSigns dep) (is : IsRealm c dep.progId realm) :
    (∃ authority, AtCanonical (vaultSeeds realm) dep.progId authority ∧
      OnlyFor (c.acctOrEmpty (realmAt c realm).escrowVault) (realmAt c realm).mint authority) ∧
    ∀ escrows : List Pubkey, escrows.Nodup →
      (∀ k ∈ escrows, IsEscrow c dep.progId k ∧ (escrowAt c k).realm = realm) →
      (escrows.map fun k => (escrowAt c k).amount.toNat).sum ≤
        (c.acctOrEmpty (realmAt c realm).escrowVault).splAmount.toNat :=
  escrow_solvent History.theVaultHoldsEveryStake dep c realm on only is

end Percolator.Governance.OldAuditDerive

#print axioms Percolator.Governance.OldAuditDerive.unknown_refused_proved
#print axioms Percolator.Governance.OldAuditDerive.escrow_only_owner_proved
#print axioms Percolator.Governance.OldAuditDerive.escrow_solvent_proved
#print axioms Percolator.Governance.OldAuditDerive.opened_vault
