import Percolator.Governance.Audit.Propose
import Percolator.Governance.Proofs.LockWorks

/-!
# Proofs of `Governance/Audit/Propose.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Propose
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit Percolator.Governance.Proofs.Lock

/-! ### The bytes of a proposal -/

/-- Two bytes are equal if their eight bits are. -/
theorem byte_ext {a b : UInt8} (bits : ∀ i ∈ List.range 8, a.toBitVec.getLsbD i = b.toBitVec.getLsbD i) : a = b := by
  apply UInt8.toBitVec_inj.mp
  exact BitVec.eq_of_getLsbD_eq fun i small => bits i (List.mem_range.mpr small)

theorem bit_mod (x : BitVec 64) (i : Nat) (h : i < 64) : (x % 4294967296#64)[i] = (decide (i < 32) && x[i]) := by
  rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h]
  simp only [BitVec.getLsbD, BitVec.toNat_umod]
  exact Nat.testBit_mod_two_pow x.toNat 32 i

/-- One bit at a time. -/
local macro "bits" : tactic => `(tactic| (
  refine byte_ext ?_
  change ∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7], _
  dsl_each simp [BitVec.getLsbD_of_ge, bit_mod]))

theorem byte4 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 4) = (byteArrayReadU64 b off >>> 32).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte5 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 5) = (byteArrayReadU64 b off >>> 40).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem byte6 (b : ByteArray) (off : Nat) :
    byteArrayRead b (off + 6) = (byteArrayReadU64 b off >>> 48).toUInt8 := by
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, Nat.reduceAdd]
  bits

theorem open_magic (a t : UInt8) : (openWord a t).toUInt32 = GOV_PROP_MAGIC := by
  apply UInt32.toBitVec_inj.mp
  unfold openWord
  ext i hi
  simp

theorem open_passed (a t : UInt8) : (openWord a t >>> 32).toUInt8 = 0 := by
  unfold openWord
  bits

theorem open_action (a t : UInt8) : (openWord a t >>> 40).toUInt8 = a := by
  unfold openWord
  bits

theorem open_target (a t : UInt8) : (openWord a t >>> 48).toUInt8 = t := by
  unfold openWord
  bits

/-- The words of a new proposal. -/
abbrev proposalWords (a t : UInt8) (realm : Pubkey) (number : UInt64) (target program : Pubkey)
    (value votingEnd supply : UInt64) : Contract.Words :=
  (Writes.put GovProposal.magicOff (openWord a t) <| DslPubkeyQuery.putPubkey GovProposal.realmOff realm <|
    Writes.put GovProposal.proposalIdOff number <| DslPubkeyQuery.putPubkey GovProposal.targetKeyOff target <|
    DslPubkeyQuery.putPubkey GovProposal.receiptProgramOff program <| Writes.put GovProposal.newValueOff value <|
    Writes.put GovProposal.votingEndSlotOff votingEnd <| Writes.put GovProposal.snapshotSupplyOff supply <|
    Writes.put GovProposal.yesVotesOff 0 Writes.nil).words

/-- They are all the fields of a proposal. -/
theorem proposal_all (a : ChainAcct) (size : a.data.size = 144) (kind target : UInt8) (realm : Pubkey)
    (number : UInt64) (key program : Pubkey) (value votingEnd supply : UInt64) :
    GovProposal.readBytes (afterWrites a (proposalWords kind target realm number key program value votingEnd
      supply)) = ⟨GOV_PROP_MAGIC, 0, kind, target, realm, number, key, program, value, votingEnd, supply, 0⟩ := by
  change GovProposal.readBytes (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch
    (patch (patch (patch (patch (patch (patch a.data 0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _)
    88 _) 96 _) 104 _) 112 _) 120 _) 128 _) 136 _) = _
  simp only [GovProposal.readBytes, u32_low, byte4 _ 0, byte5 _ 0, byte6 _ 0, GovProposal.magicOff,
    GovProposal.passedOff, GovProposal.actionKindOff, GovProposal.targetKindOff, GovProposal.realmOff,
    GovProposal.proposalIdOff, GovProposal.targetKeyOff, GovProposal.receiptProgramOff, GovProposal.newValueOff,
    GovProposal.votingEndSlotOff, GovProposal.snapshotSupplyOff, GovProposal.yesVotesOff, UInt64.reduceToNat]
  dsl_read_back
  simp only [open_magic, open_passed, open_action, open_target]

theorem proposal_size (a : ChainAcct) (kind target : UInt8) (realm : Pubkey) (number : UInt64) (key program : Pubkey)
    (value votingEnd supply : UInt64) :
    (afterWrites a (proposalWords kind target realm number key program value votingEnd supply)).size =
      a.data.size := by
  change (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch
    (patch (patch (patch (patch (patch (patch a.data 0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _)
    88 _) 96 _) 104 _) 112 _) 120 _) 128 _) 136 _).size = _
  simp only [patch_size]

/-- A new number for the next proposal of a realm. -/
theorem realm_next (d : ByteArray) (size : d.size = 88) (v : UInt64) :
    GovRealm.readBytes (patch d 48 (u64ToLeBytes v)) = { GovRealm.readBytes d with nextProposalId := v } := by
  simp only [GovRealm.readBytes, u32_low, byte4 _ 0, byte5 _ 0, GovRealm.magicOff, GovRealm.versionOff,
    GovRealm.escAuthBumpOff, GovRealm.mintOff, GovRealm.votingPeriodSlotsOff, GovRealm.nextProposalIdOff,
    GovRealm.escrowVaultOff, UInt64.reduceToNat]
  dsl_read_back

/-! ### The handler -/

theorem propose_safe (now : UInt64) : (proposeHandler now).toUpdateN.Safe := by dsl_safe proposeHandler now
theorem propose_bounded (now : UInt64) : (proposeHandler now).toUpdateN.Bounded := by dsl_bounded proposeHandler now

/-- What a write left of an account. -/
theorem written {c c' : Chain} {pid k : Pubkey} {words : Contract.Words} {writes : List (Pubkey × Contract.Words)}
    {a : ChainAcct} (wrote : Wrote c c' pid writes) (member : (k, words) ∈ writes) (get : c.accts k = some a) :
    c'.acctOrEmpty k = { c.acctOrEmpty k with data := afterWrites (c.acctOrEmpty k) words } := by
  have here : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, get]
  have there := wrote.written _ member a get
  rw [here]
  simp [Chain.acctOrEmpty, there]

theorem isKind_iff (kind : UInt8) : kind ≤ VETO ↔ IsKind kind := by
  unfold IsKind
  revert kind
  decide +kernel

/-- The body of `ProposalIsAsAsked`, for a run of the handler. -/
theorem asked {pid : Pubkey} {signers : List Pubkey} {data : ByteArray} {c c' : Chain} {ms : List TxAccMeta}
    {calls : List CpiCall} {realm proposal mint : Pubkey} (bounds : AgaveTxBounds c ms signers data)
    (names : (ms.take 3).map (·.key) = [realm, proposal, mint])
    (done : RanCalling (Handler.entry proposeHandler getClockSlot GErr.aliased) c ms signers data pid c' calls) :
    let r := realmAt c realm
    let supply := (c.acctOrEmpty mint).splSupply
    75 ≤ data.size ∧ IsKind (byteArrayRead data 1) ∧ proposal ∈ signers ∧
    IsRealm pid c realm ∧ mint = r.mint ∧ 0 < supply ∧ (proposalAt c proposal).magic = 0 ∧
    IsProposal pid c' proposal ∧ proposalAt c' proposal =
      { magic := GOV_PROP_MAGIC, passed := 0, realm := realm, proposalId := r.nextProposalId
        actionKind := byteArrayRead data 1, targetKind := byteArrayRead data 2, newValue := byteArrayReadU64 data 3
        targetKey := byteArrayReadPubkey data 11, receiptProgram := byteArrayReadPubkey data 43
        votingEndSlot := c.slot + r.votingPeriodSlots, snapshotSupply := supply, yesVotes := 0 } ∧
    c.slot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
    realmAt c' realm = { r with nextProposalId := r.nextProposalId + 1 } ∧ r.nextProposalId.toNat + 1 < 2 ^ 64 ∧
    OnlyData c c' realm ∧ OnlyData c c' proposal ∧ OnlyChanges c c' [realm, proposal] := by
  obtain ⟨st, post, same, stack, now, _, none, _, _, _, _, _, _, run, rfl, _⟩ := done
  obtain ⟨count, v, new, long, saw, sat, read, computed, _, wrote⟩ :=
    Handler.ran_no_call proposeHandler (propose_safe _) (propose_bounded _) (fun _ _ _ => rfl) bounds same stack now
      none run
  revert wrote
  generalize commitIx c ms signers post = c'
  intro wrote
  generalize trailingInputs c ms signers data _ (prefixIndex 3 count) 3 = x at *
  obtain ⟨rfl, rfl, rfl⟩ : x.key 0 = realm ∧ x.key 1 = proposal ∧ x.key 2 = mint := by
    simpa [List.ofFn_succ] using saw.keys.symm.trans names
  dsl_unpack proposeHandler at read computed
  obtain ⟨sameMint, positive, _, ⟨⟩, known, _, ⟨⟩, _, ⟨⟩, _, ⟨⟩, rfl⟩ := read
  obtain ⟨votingEnd, ends, number, next, rfl⟩ := computed
  obtain ⟨rfl, endFits⟩ := add_ok ends
  obtain ⟨rfl, nextFits⟩ := add_ok next
  have satRealm := sat (0, _) List.mem_cons_self
  have satProposal := sat (1, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have isRealm := genuine saw bounds 0 _ satRealm rfl rfl rfl
  obtain ⟨live, owned, size, unused⟩ := genuine saw bounds 1 _ satProposal rfl rfl rfl
  obtain ⟨a, getRealm, _⟩ := saw.account satRealm rfl
  obtain ⟨b, getProposal, _⟩ := saw.account satProposal rfl
  replace wrote : Wrote c c' pid [(x.key 0, [(48, byteArrayReadU64 (x.acct 0).data 48 + 1)]),
      (x.key 1, proposalWords (byteArrayRead x.ix 1) (byteArrayRead x.ix 2) (x.key 0)
        (byteArrayReadU64 (x.acct 0).data 48) (byteArrayReadPubkey x.ix 11) (byteArrayReadPubkey x.ix 43)
        (byteArrayReadU64 x.ix 3) (c.slot + byteArrayReadU64 (x.acct 0).data 40)
        (byteArrayReadU64 (x.acct 2).data 36))] := wrote
  have realmNow := written wrote List.mem_cons_self getRealm
  have proposalNow := written wrote (List.mem_cons_of_mem _ List.mem_cons_self) getProposal
  replace realmNow : c'.acctOrEmpty (x.key 0) = { c.acctOrEmpty (x.key 0) with
      data := patch (c.acctOrEmpty (x.key 0)).data 48 (u64ToLeBytes (byteArrayReadU64 (x.acct 0).data 48 + 1)) } :=
    realmNow
  have proposalData := congrArg ChainAcct.data proposalNow
  dsimp only at proposalData
  have resized : (c'.acctOrEmpty (x.key 1)).data.size = (c.acctOrEmpty (x.key 1)).data.size := by
    rw [proposalData]
    exact proposal_size _ _ _ _ _ _ _ _ _ _
  have record := proposal_all _ size (byteArrayRead x.ix 1) (byteArrayRead x.ix 2) (x.key 0)
    (byteArrayReadU64 (x.acct 0).data 48) (byteArrayReadPubkey x.ix 11) (byteArrayReadPubkey x.ix 43)
    (byteArrayReadU64 x.ix 3) (c.slot + byteArrayReadU64 (x.acct 0).data 40) (byteArrayReadU64 (x.acct 2).data 36)
  rw [← proposalData] at record
  change proposalAt c' (x.key 1) = _ at record
  dsimp only at endFits nextFits
  simp only [saw.acct, saw.data] at sameMint positive endFits nextFits realmNow record
  refine ⟨long, saw.data ▸ (isKind_iff _).mp known, saw.signed satProposal rfl, isRealm, sameMint.symm, positive,
    unused, ⟨congrArg ChainAcct.lamports proposalNow ▸ live, (congrArg ChainAcct.owner proposalNow).trans owned,
      resized.trans size, by rw [record]⟩, record, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, resized⟩, fun k out => ?_⟩
  · exact endFits ▸ UInt64.toNat_lt _
  · rw [realmAt, realmNow]
    exact realm_next _ isRealm.2.2.1 _
  · exact nextFits ▸ UInt64.toNat_lt _
  · rw [realmNow]
  · rw [realmNow]
    exact patch_size _ _ _
  · rw [proposalData]
    exact proposalNow
  · exact wrote.others k out

theorem proposalIsAsAsked : ProposalIsAsAsked := by
  intro pid signers data c c' realm proposal mint did
  obtain ⟨ms, calls, handler, names, bounds, member, done⟩ := ran_row did
  simp [rows] at member
  subst member
  exact asked bounds names done

theorem anyoneCanPropose : AnyoneCanPropose := by
  intro pid signers metas data c realm proposal mint accounts r usual long kind signed isRealm sameMint mintSize
    positive live owned size unused endFits nextFits
  refine accepted_of fun cpi linked returns policy unlinked => ?_
  have count : 3 ≤ metas.length := by
    have := congrArg List.length usual.names
    simp [accounts] at this
    omega
  have some_ : 0 < data.size := Nat.lt_of_lt_of_le (by decide) long
  let d := governance pid (fun _ => False) (fun _ => False)
  let x := trailingInputs c metas signers data pid (prefixIndex 3 count) 3
  have named : ∀ i : Fin 3, (metas[i.val]'(by omega)).key = accounts[i.val]'(i.isLt) := by
    intro i
    have := congrArg (·[i.val]?) usual.names
    simpa [accounts, List.getElem?_eq_getElem, show i.val < metas.length by omega] using this
  have key0 : x.key 0 = realm := named 0
  have key1 : x.key 1 = proposal := named 1
  have key2 : x.key 2 = mint := named 2
  have acct : ∀ i, x.acct i = c.acctOrEmpty (x.key i) := fun _ => rfl
  have writes : ∀ i, x.writable i = metaIsWritable metas (x.key i) := fun _ => rfl
  have signs : ∀ i, x.signer i = decide (x.key i ∈ signers) := fun _ => rfl
  have at0 : x.acct 0 = c.acctOrEmpty realm := congrArg c.acctOrEmpty key0
  have at1 : x.acct 1 = c.acctOrEmpty proposal := congrArg c.acctOrEmpty key1
  have at2 : x.acct 2 = c.acctOrEmpty mint := congrArg c.acctOrEmpty key2
  have route := routed (pid := pid) (cpi := cpi) (linked := linked) (returns := returns) usual.bounds some_
    usual.opcode (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have run := Handler.works_no_call (c := c) (ms := metas) (sg := signers) (ix := data) proposeHandler
    (propose_safe _) (propose_bounded _) (dupErr := GErr.aliased) d (cpi := cpi)
    (linked := linked) (returns := returns) policy unlinked ?_
    (fun _ _ => Or.inl ⟨trivial, id⟩) usual.bounds count (usual.names ▸ usual.distinct) long
    (v := ⟨byteArrayRead data 1, byteArrayRead data 2, byteArrayReadU64 data 3, byteArrayReadPubkey data 11,
      byteArrayReadPubkey data 43, realm, r.nextProposalId, r.votingPeriodSlots, (c.acctOrEmpty mint).splSupply⟩)
    (new := ⟨c.slot + r.votingPeriodSlots, r.nextProposalId + 1⟩) ?_ ?_ ?_ ?_ (fun _ => rfl)
  · obtain ⟨_, _, _, post, ok, -⟩ := run
    exact ⟨post, route.trans ok⟩
  · exact route
  · change ∀ p ∈ (proposeHandler c.slot).specs, p.2.Sat x p.1
    have realmWritable : x.writable 0 = true := by
      rw [writes, key0]
      exact usual.writable realm (by simp)
    have proposalWritable : x.writable 1 = true := by
      rw [writes, key1]
      exact usual.writable proposal (by simp)
    have signer : x.signer 1 = true := by
      rw [signs, key1]
      exact decide_eq_true signed
    dsl_each
      first
      | exact { realm_sat at0 isRealm with writable := fun _ => realmWritable }
      | exact mint_sat at2 mintSize
      | exact
          { writable := fun _ => proposalWritable
            signer := fun _ => signer
            owner := at1 ▸ owned
            minSize := fun _ => by
              rw [at1, size]
              exact (by decide : GovProposal.size ≤ UInt64.ofNat GovProposal.size.toNat)
            magic := fun _ _ no => nomatch no
            tag := fun off word same => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
              exact at1 ▸ unused
            lamports := fun _ => at1 ▸ live
            exactSize := fun m same => by
              obtain rfl := Option.some.inj same
              rw [at1, size]
              rfl }
  · dsl_each
      change x.key 0 ≠ x.key 1
      rw [key0, key1]
      intro same
      simpa [accounts, same] using usual.distinct
  · change (proposeHandler c.slot).read.eval x = _
    dsl_unpack proposeHandler
    refine ⟨?_, ?_, _, rfl, (isKind_iff _).mpr kind, _, rfl, _, rfl, _, rfl, ?_⟩
    · rw [at0, key2]
      exact sameMint.symm
    · rw [at2]
      exact positive
    · rw [at0, at2, key0]
      rfl
  · dsl_unpack proposeHandler
    exact ⟨_, ite_eq_left endFits, _, ite_eq_left nextFits, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Propose."

end Percolator.Governance.Proofs.Propose
