import Percolator.Governance.Proofs.OldSteps
import Percolator.Governance.Proofs.Propose

/-!
# What Ops 1, 2 and 3 did, for the promises about all opcodes

The structures follow from the promises in `Governance/Audit/Lock.lean` and `Governance/Audit/Propose.lean`.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Audit

/-- Of a token account only the amount is new. -/
structure SameToken (a b : ChainAcct) : Prop where
  owner : b.owner = splTokenProgId
  size : b.data.size = 165
  splOwner : b.splOwner = a.splOwner
  delegate : b.splDelegateOpt = a.splDelegateOpt
  native : b.splIsNative = a.splIsNative
  state : b.splState = a.splState
  close : b.splCloseAuthOpt = a.splCloseAuthOpt
  live : b.lamports ≠ 0

theorem sameToken {c : Chain} {mint k : Pubkey} {b : ChainAcct} (token : IsTokenAccount c mint k)
    (only : OnlyBalance (c.acctOrEmpty k) b) (notNative : (c.acctOrEmpty k).splIsNative = 0)
    (live : (c.acctOrEmpty k).lamports ≠ 0) : SameToken (c.acctOrEmpty k) b := by
  obtain ⟨owner, size, lamports, bytes⟩ := only
  have u32 (off : Nat) (far : off + 4 ≤ 64 ∨ 72 ≤ off) :
      byteArrayReadU32 b.data off = byteArrayReadU32 (c.acctOrEmpty k).data off := by
    simp only [byteArrayReadU32]
    rw [bytes _ (by omega), bytes _ (by omega), bytes _ (by omega), bytes _ (by omega)]
  have u64 (off : Nat) (far : off + 8 ≤ 64 ∨ 72 ≤ off) :
      byteArrayReadU64 b.data off = byteArrayReadU64 (c.acctOrEmpty k).data off := by
    simp only [byteArrayReadU64]
    rw [u32 _ (by omega), u32 _ (by omega)]
  refine ⟨owner.trans token.1, size.trans token.2.1, ?_, u32 72 (by omega), u32 109 (by omega), bytes 108 (by omega),
    u32 129 (by omega), lamports notNative ▸ live⟩
  simp only [ChainAcct.splOwner, byteArrayReadPubkey]
  rw [u64 _ (by omega), u64 _ (by omega), u64 _ (by omega), u64 _ (by omega)]

theorem lock_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (ok : govOk c pid ms sg ix = true) (tag : byteArrayRead ix 0 = 1) :
    7 ≤ ms.length := by
  obtain ⟨_, _, step, _⟩ := step_of_old bounds ok
  obtain ⟨_, _, member, done⟩ := Lock.row_of_step step
  simp [tag, rows] at member
  exact Lock.lock_count bounds (member ▸ done)

theorem unlock_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (ok : govOk c pid ms sg ix = true) (tag : byteArrayRead ix 0 = 2) :
    8 ≤ ms.length := by
  obtain ⟨_, _, step, _⟩ := step_of_old bounds ok
  obtain ⟨_, _, member, done⟩ := Lock.row_of_step step
  simp [tag, rows] at member
  exact Lock.unlock_count bounds (member ▸ done)

/-- What a successful lock did. `d` is the chain after the transaction. -/
structure LockStepFacts (c : Chain) (pid : Pubkey) (realm escrow voter voterTok vault : TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (d : Chain) : Prop where
  voterSig : voter.key ∈ sg
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  vtSz : (c.acctOrEmpty voterTok.key).data.size = 165
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  existCheck : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ 0 →
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key ∧
    (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = voter.key
  vtAuth : (c.acctOrEmpty voterTok.key).splOwner = voter.key ∨
    (c.acctOrEmpty voterTok.key).splDelegateOpt = 1
  vNoOverflow : (c.acctOrEmpty vault.key).splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64
  escPostLive :
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    ∃ e', d.accts escrow.key = some e' ∧ e'.owner = pid ∧ e'.data.size = VoteEscrow.size.toNat ∧
      (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
      (VoteEscrow.readBytes e'.data).realm = realm.key ∧
      (VoteEscrow.readBytes e'.data).amount.toNat =
        (if e0.magic = 0 then 0 else e0.amount.toNat) + (byteArrayReadU64 ix 1).toNat
  vtPostSz : ∀ v', d.accts voterTok.key = some v' → v'.data.size = 165
  vPostSz : ∀ v', d.accts vault.key = some v' → v'.data.size = 165
  vPostLive : (c.acctOrEmpty vault.key).splIsNative = 0 → (c.acctOrEmpty vault.key).lamports ≠ 0 →
    ∃ v', d.accts vault.key = some v' ∧ SameToken (c.acctOrEmpty vault.key) v' ∧
      v'.splAmount.toNat = (c.acctOrEmpty vault.key).splAmount.toNat + (byteArrayReadU64 ix 1).toNat
  frame : ∀ k, k ≠ escrow.key → k ≠ voterTok.key → k ≠ vault.key →
    d.accts k = c.accts k ∨ (d.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem lock_step_facts {c : Chain} {pid : Pubkey} {realm escrow voter voterTok mint vault tok : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : GovTxBounds c (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix)
    (long : 0 < ix.size) (tag : byteArrayRead ix 0 = 1)
    (ok : govOk c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix = true) :
    LockStepFacts c pid realm escrow voter voterTok vault sg ix
      (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix) := by
  obtain ⟨c', did, ends⟩ := did_of_old (accounts := [realm.key, escrow.key, voter.key, voterTok.key, mint.key,
    vault.key, tok.key]) bounds.1 ok long tag rfl
  generalize runGov c pid _ sg ix = d at ends
  obtain ⟨_, _, signed, _, _, sameVault, _, sent, isEscrow, newRealm, _, counted, ⟨data, size⟩, others⟩ :=
    Lock.lockCountsEveryCoin _ _ _ _ _ _ _ _ _ _ _ _ did
  have vaultSize : (c'.acctOrEmpty vault.key).data.size = 165 := sent.destinationBytes.2.1.trans sent.destination.2.1
  have there := sent.arrived
  have small := (c'.acctOrEmpty vault.key).splAmount.toNat_lt
  refine
    { voterSig := signed
      realmVault := sameVault.symm
      escOwn := ?_
      escSz := size.symm.trans isEscrow.2.2.1
      vtSz := sent.source.2.1
      vaultSz := sent.destination.2.1
      existCheck := fun used => ?_
      vtAuth := sent.allowed.imp id (·.1)
      vNoOverflow := by omega
      escPostLive := ⟨_, ends.live isEscrow.1, isEscrow.2.1, isEscrow.2.2.1, isEscrow.2.2.2, newRealm, ?_⟩
      vtPostSz := fun v' found => ends.some found ▸ sent.sourceBytes.2.1.trans sent.source.2.1
      vPostSz := fun v' found => ends.some found ▸ vaultSize
      vPostLive := fun notNative live => ?_
      frame := fun k notEscrow notCoins notVault => ends.frame (others k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨notEscrow, notCoins, notVault⟩)) }
  · have := isEscrow.2.1
    rw [data] at this
    exact this
  · change (escrowAt c escrow.key).magic ≠ 0 at used
    rw [ite_eq_right used] at counted
    exact ⟨counted.1.2.2.2, counted.2.1, counted.2.2.1⟩
  · change (escrowAt c' escrow.key).amount.toNat = (if (escrowAt c escrow.key).magic = 0 then 0 else _) + _
    split
    · next fresh =>
      rw [ite_eq_left fresh] at counted
      rw [counted.2.1, Nat.zero_add]
    · next used =>
      rw [ite_eq_right used] at counted
      exact counted.2.2.2.2
  · have same := sameToken sent.destination sent.destinationBytes notNative live
    exact ⟨_, ends.live same.live, same, there⟩

/-- What a successful unlock did. `d` is the chain after the transaction. -/
structure UnlockStepFacts (c : Chain) (pid : Pubkey) (realm escrow owner ownerTok vault escAuth : TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (d : Chain) : Prop where
  ownerSig : owner.key ∈ sg
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  realmVault : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault = vault.key
  escOwn : (c.acctOrEmpty escrow.key).owner = pid
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escRealm : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).realm = realm.key
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key
  amtPos : 0 < byteArrayReadU64 ix 1
  escLe : (byteArrayReadU64 ix 1).toNat ≤ (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount.toNat
  vaultSz : (c.acctOrEmpty vault.key).data.size = 165
  otSz : (c.acctOrEmpty ownerTok.key).data.size = 165
  vaultAuth : (c.acctOrEmpty vault.key).splOwner = escAuth.key ∨ (c.acctOrEmpty vault.key).splDelegateOpt = 1
  pdaCheck : escAuth.key ∉ sg →
    pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm.key
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escAuthBump)
      (pubkeyToBytes pid) = pubkeyToBytes escAuth.key
  escPostLive : ∃ e', d.accts escrow.key = some e' ∧ e'.owner = pid ∧ e'.data.size = VoteEscrow.size.toNat ∧
    (VoteEscrow.readBytes e'.data).magic = GOV_ESCROW_MAGIC ∧
    (VoteEscrow.readBytes e'.data).realm = realm.key ∧
    (VoteEscrow.readBytes e'.data).amount =
      (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount - byteArrayReadU64 ix 1
  vaultPostSz : ∀ v', d.accts vault.key = some v' → v'.data.size = 165
  otPostSz : ∀ v', d.accts ownerTok.key = some v' → v'.data.size = 165
  vaultPostLive : (c.acctOrEmpty vault.key).splIsNative = 0 → (c.acctOrEmpty vault.key).splDelegateOpt = 0 →
    (c.acctOrEmpty vault.key).lamports ≠ 0 →
    ∃ v', d.accts vault.key = some v' ∧ SameToken (c.acctOrEmpty vault.key) v' ∧
      v'.splAmount.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty vault.key).splAmount.toNat
  otPostLive : (c.acctOrEmpty ownerTok.key).splIsNative = 0 → (c.acctOrEmpty ownerTok.key).lamports ≠ 0 →
    ∃ v', d.accts ownerTok.key = some v' ∧ SameToken (c.acctOrEmpty ownerTok.key) v' ∧
      v'.splAmount.toNat = (c.acctOrEmpty ownerTok.key).splAmount.toNat + (byteArrayReadU64 ix 1).toNat
  frame : ∀ k, k ≠ escrow.key → k ≠ vault.key → k ≠ ownerTok.key →
    d.accts k = c.accts k ∨ (d.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem unlock_step_facts {c : Chain} {pid : Pubkey}
    {realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (bounds : GovTxBounds c (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix)
    (long : 0 < ix.size) (tag : byteArrayRead ix 0 = 2)
    (ok : govOk c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix = true) :
    UnlockStepFacts c pid realm escrow owner ownerTok vault escAuth sg ix
      (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix) := by
  obtain ⟨c', did, ends⟩ := did_of_old (accounts := [realm.key, escrow.key, owner.key, ownerTok.key, mint.key,
    vault.key, escAuth.key, tok.key]) bounds.1 ok long tag rfl
  generalize runGov c pid _ sg ix = d at ends
  obtain ⟨⟨_, positive, signed, isRealm, _, sameVault, _, sent, isEscrow, sameRealm, sameOwner, _, enough, taken,
    ⟨data, size⟩, others⟩, derived⟩ := Lock.unlock_all did
  exact
    { ownerSig := signed
      realmOwn := isRealm.2.1
      realmSz := isRealm.2.2.1
      realmMagic := isRealm.2.2.2
      realmVault := sameVault.symm
      escOwn := isEscrow.2.1
      escSz := isEscrow.2.2.1
      escMagic := isEscrow.2.2.2
      escRealm := sameRealm
      escOwner := sameOwner
      amtPos := positive
      escLe := enough
      vaultSz := sent.source.2.1
      otSz := sent.destination.2.1
      vaultAuth := sent.allowed.imp id (·.1)
      pdaCheck := derived
      escPostLive := ⟨_, ends.live (congrArg ChainAcct.lamports data ▸ isEscrow.1),
        (congrArg ChainAcct.owner data).trans isEscrow.2.1, size.trans isEscrow.2.2.1,
        (congrArg VoteEscrow.magic taken).trans isEscrow.2.2.2, (congrArg VoteEscrow.realm taken).trans sameRealm,
        congrArg VoteEscrow.amount taken⟩
      vaultPostSz := fun v' found => ends.some found ▸ sent.sourceBytes.2.1.trans sent.source.2.1
      otPostSz := fun v' found => ends.some found ▸ sent.destinationBytes.2.1.trans sent.destination.2.1
      vaultPostLive := fun notNative noDelegate live =>
        have same := sameToken sent.source (sent.sourceByOwner noDelegate) notNative live
        ⟨_, ends.live same.live, same, sent.left⟩
      otPostLive := fun notNative live =>
        have same := sameToken sent.destination sent.destinationBytes notNative live
        ⟨_, ends.live same.live, same, sent.arrived⟩
      frame := fun k notEscrow notVault notCoins => ends.frame (others k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨notEscrow, notCoins, notVault⟩)) }

/-! ### Op 3 (`CreateProposal`) -/

structure CreateProposalStepFacts (c : Chain) (pid : Pubkey)
    (realm prop mint : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  realmOwn : (c.acctOrEmpty realm.key).owner = pid
  realmSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat
  realmMagic : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  realmPostLive : (c.acctOrEmpty realm.key).lamports ≠ 0 →
    let ms := realm :: prop :: mint :: rest
    ∃ r', (runGov c pid ms sg ix).accts realm.key = some r' ∧ r'.owner = pid ∧
      r'.data.size = GovRealm.size.toNat ∧ r'.lamports ≠ 0 ∧
      (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
      (GovRealm.readBytes r'.data).escrowVault = (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escrowVault
  realmPostReaped : (c.acctOrEmpty realm.key).lamports = 0 →
    (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts realm.key = none
  propPostSz : ∀ p', (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts prop.key = some p' →
    p'.data.size = GovProposal.size.toNat
  frame : ∀ k, k ≠ realm.key → k ≠ prop.key →
    let ms := realm :: prop :: mint :: rest
    (runGov c pid ms sg ix).accts k = c.accts k ∨
      ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem propose_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 3) : 3 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := attempt_of_old_exactly Propose.member bounds long tag ok
  exact d.enough

theorem createProposal_step_facts {c : Chain} {pid : Pubkey} {realm prop mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (bounds : GovTxBounds c (realm :: prop :: mint :: rest) sg ix)
    (long : 0 < ix.size) (tag : byteArrayRead ix 0 = 3)
    (ok : govOk c pid (realm :: prop :: mint :: rest) sg ix = true) :
    CreateProposalStepFacts c pid realm prop mint rest sg ix := by
  obtain ⟨(d : Audit.Propose), rfl, rfl, metas, rfl, rfl, ok, ends⟩ :=
    attempt_of_old_exactly Propose.member bounds.1 long tag ok
  have key (i : Fin 3) : d.key i = ((realm :: prop :: mint :: rest)[i.val]'(by
      simp only [List.length_cons]
      omega)).key := by
    change (d.metas[i.val]'_).key = _
    simp only [metas]
  have realmKey : d.realm.key = realm.key := key 0
  have propKey : d.proposal.key = prop.key := key 1
  have allowed := (Propose.whoCan d).mp ok
  obtain ⟨-, next, propData, realmData, only, _⟩ := Propose.effect d ok
  obtain ⟨live, owner, size, magic⟩ := allowed.realm.2
  have propSize := allowed.proposal.2.2.2.2.1
  have newRealm : d.realm.new = d.committed.acctOrEmpty realm.key := by
    refine Eq.trans (d.after_survivor ok ?_) (congrArg d.committed.acctOrEmpty realmKey)
    change d.realm.new.lamports ≠ 0
    rw [realmData.2.1]
    exact live
  have newProp : d.proposal.new = d.committed.acctOrEmpty prop.key := by
    refine Eq.trans (d.after_survivor ok ?_) (congrArg d.committed.acctOrEmpty propKey)
    change d.proposal.new.lamports ≠ 0
    rw [propData.2.1]
    exact propData.1
  have oldRealm : d.realm.old = d.c.acctOrEmpty realm.key := congrArg d.c.acctOrEmpty realmKey
  have oldProp : d.proposal.old = d.c.acctOrEmpty prop.key := congrArg d.c.acctOrEmpty propKey
  have liveNow : (d.committed.acctOrEmpty realm.key).lamports ≠ 0 := by
    rw [← newRealm, realmData.2.1]
    exact live
  have ownerNow : (d.committed.acctOrEmpty realm.key).owner = d.pid := by
    rw [← newRealm, realmData.2.1]
    exact owner
  have sizeNow : (d.committed.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    rw [← newRealm]
    exact realmData.2.2.trans size
  have fields := (congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) newRealm).symm.trans next
  have before : d.realm.before.escrowVault = (GovRealm.readBytes (d.c.acctOrEmpty realm.key).data).escrowVault :=
    congrArg (fun a : ChainAcct => (GovRealm.readBytes a.data).escrowVault) oldRealm
  exact {
    realmOwn := oldRealm ▸ owner
    realmSz := oldRealm ▸ size
    realmMagic := oldRealm ▸ magic
    propSz := oldProp ▸ propSize
    realmPostLive := fun _ => ⟨_, ends.live liveNow, ownerNow, sizeNow, liveNow,
      (congrArg GovRealm.magic fields).trans magic,
      (congrArg GovRealm.escrowVault fields).trans before⟩
    realmPostReaped := fun zero => absurd zero (oldRealm ▸ live)
    propPostSz := fun p' there => by
      rw [ends.some there, ← newProp]
      exact propData.2.2.trans propSize
    frame := fun k notRealm notProposal => ends.frame (only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, realmKey, propKey]
      exact ⟨notRealm, notProposal⟩)) }

end Percolator.Governance.Proofs
