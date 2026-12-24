import LeanSVM.Verify.HandlerMeetsTransfer
import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Audit.Lock

/-!
# Proofs of `Governance/Audit/Lock.lean`
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Lock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit

/-! ### For every operation -/

theorem dispatch_eq : dispatch = dispatchRows rows GErr.badOp :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

/-- The first four bytes are the lower half of the first eight. -/
theorem u32_low (b : ByteArray) (off : Nat) : byteArrayReadU32 b off = (byteArrayReadU64 b off).toUInt32 :=
  (SvmState.u32_or_shl32_toUInt32 _ _).symm

theorem add_ok {a b r : UInt64} (sum : (Scalar.add a b).eval = .ok r) :
    r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else .error Err.arithmeticOverflow) = .ok r at sum
  split at sum
  · next fits =>
    obtain rfl := Except.ok.inj sum
    exact ⟨rfl, MathAuto.toNat_add_eq fits⟩
  · cases sum

/-! ### For both operations -/

theorem lock_safe (now : UInt64) : (lockHandler now).toUpdateN.Safe := by dsl_safe lockHandler now
theorem lock_bounded (now : UInt64) : (lockHandler now).toUpdateN.Bounded := by dsl_bounded lockHandler now
theorem unlock_safe (now : UInt64) : (unlockHandler now).toUpdateN.Safe := by dsl_safe unlockHandler now
theorem unlock_bounded (now : UInt64) : (unlockHandler now).toUpdateN.Bounded := by dsl_bounded unlockHandler now

theorem lock_eq : handleLockVoteCoins =
    exactly 7 (Handler.entry lockHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem unlock_eq : handleUnlockVoteCoins =
    exactly 8 (Handler.entry unlockHandler getClockSlot GErr.aliased) Err.invalidArgument :=
  funext fun _ => DslEvent.verifiedBody_eq _ _

theorem lock_member : ((1 : UInt8), exactly 7 (Handler.entry lockHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← lock_eq]
  exact List.Mem.tail _ (List.Mem.head _)

theorem unlock_member : ((2 : UInt8), exactly 8 (Handler.entry unlockHandler getClockSlot GErr.aliased)
    Err.invalidArgument) ∈ rows := by
  rw [← unlock_eq]
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

section Attempt
variable {op : UInt8} {n : Nat} (d : Attempt dispatch op n)

/-- The mint and the vault are the realm's, and the amount is not zero. -/
theorem amount_iff (realm mint vault : Fin n) (amount : UInt64) :
    (amountOf realm mint vault).eval d.inputs = .ok amount ↔
      (GovRealm.readBytes (d.c.acctOrEmpty (d.key realm)).data).mint = d.key mint ∧
      (GovRealm.readBytes (d.c.acctOrEmpty (d.key realm)).data).escrowVault = d.key vault ∧
      0 < byteArrayReadU64 d.ix 1 ∧ byteArrayReadU64 d.ix 1 = amount := by
  dsl_unpack amountOf
  exact Iff.rfl

theorem signer_iff (i : Fin n) : ({ signer := true } : AccountSpec (Fin n)).Sat d.inputs i ↔ d.key i ∈ d.sg :=
  (d.sat_plain i _ rfl rfl rfl rfl rfl).trans ⟨fun both => both.2 rfl, fun signed => ⟨nofun, fun _ => signed⟩⟩

theorem mint_sat (i : Fin n) (size : (d.c.acctOrEmpty (d.key i)).data.size = 82) :
    ({ minSize := 82 } : AccountSpec (Fin n)).Sat d.inputs i where
  writable := nofun
  signer := nofun
  owner := trivial
  minSize := fun _ => by
    change 82 ≤ UInt64.ofNat (d.c.acctOrEmpty (d.key i)).data.size
    rw [size]
    decide
  magic := nofun
  tag := nofun
  lamports := nofun

/-- An escrow account, used or new: `marker` is what its first four bytes say. -/
theorem escrow_iff (i : Fin n) : (escrowSpec : AccountSpec (Fin n)).Sat d.inputs i ↔
    metaIsWritable d.metas (d.key i) = true ∧ IsRecord (d.c.acctOrEmpty (d.key i)) d.pid VoteEscrow.size
      (byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0) := by
  refine Iff.trans ?_ ((d.sat_record i { (escrowSpec : AccountSpec (Fin n)) with
    tag := some (0, byteArrayReadU32 (d.c.acctOrEmpty (d.key i)).data 0) } rfl rfl rfl rfl (UInt64.le_refl _)).trans
      ⟨fun all => ⟨all.1 rfl, all.2.2⟩, fun all => ⟨fun _ => all.1, nofun, all.2⟩⟩)
  constructor
  · intro sat
    exact { sat with
      tag := fun off word same => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
        rfl }
  · intro sat
    exact { sat with tag := nofun }

/-- An escrow is no token account: the sizes differ. -/
theorem escrow_apart {mint src dst auth k : Pubkey} {amount : UInt64}
    (sent : Transferred d.c d.committed mint src dst auth amount)
    (size : (d.c.acctOrEmpty k).data.size = VoteEscrow.size.toNat) : k ∉ [src, dst] := by
  intro member
  have other : (d.c.acctOrEmpty k).data.size = 165 := by
    rcases List.mem_cons.mp member with rfl | member
    · exact sent.source.2.1
    · exact List.mem_singleton.mp member ▸ sent.destination.2.1
  rw [size] at other
  exact absurd other (by decide)

/-- What the write of the escrow leaves, and that nothing but the escrow and the two token accounts changes. -/
theorem escrow_written {i : Fin n} {words : Contract.Words} {mint src dst auth : Pubkey} {amount : UInt64}
    (ok : d.ok) (sent : Transferred d.c d.committed mint src dst auth amount)
    (wrote : WroteBut d.c d.committed d.pid [(d.key i, words)] [src, dst])
    (live : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0)
    (size : (d.c.acctOrEmpty (d.key i)).data.size = VoteEscrow.size.toNat)
    (sized : (afterWrites (d.c.acctOrEmpty (d.key i)) words).size = (d.c.acctOrEmpty (d.key i)).data.size) :
    (d.account i VoteEscrow.readBytes).after = VoteEscrow.readBytes (afterWrites (d.c.acctOrEmpty (d.key i)) words) ∧
      (d.account i VoteEscrow.readBytes).OnlyDataChanges := by
  obtain ⟨a, get⟩ : ∃ a, d.c.accts (d.key i) = some a := by
    cases get : d.c.accts (d.key i) with
    | some a => exact ⟨a, rfl⟩
    | none => exact absurd (by simp only [Chain.acctOrEmpty, get]) live
  have here : d.c.acctOrEmpty (d.key i) = a := by simp only [Chain.acctOrEmpty, get]
  have committed : d.committed.acctOrEmpty (d.key i) =
      { d.c.acctOrEmpty (d.key i) with data := afterWrites (d.c.acctOrEmpty (d.key i)) words } := by
    have there := wrote.written _ List.mem_cons_self (escrow_apart d sent size) a get
    rw [here]
    simp only [Chain.acctOrEmpty, there]
  have now : (d.account i VoteEscrow.readBytes).new =
      { d.c.acctOrEmpty (d.key i) with data := afterWrites (d.c.acctOrEmpty (d.key i)) words } :=
    (d.after_acct ok (.inl (by
      change (d.committed.acctOrEmpty (d.key i)).lamports ≠ 0
      rw [committed]
      exact live))).trans committed
  refine ⟨?_, live, ?_, ?_⟩
  · change VoteEscrow.readBytes (d.account i VoteEscrow.readBytes).new.data = _
    rw [now]
  · rw [now]
    rfl
  · rw [now]
    exact sized

theorem others {i : Fin n} {words : Contract.Words} {src dst coins vault : Pubkey}
    (wrote : WroteBut d.c d.committed d.pid [(d.key i, words)] [src, dst])
    (both : ∀ k, k ∈ [src, dst] → k = coins ∨ k = vault) : d.OnlyChanges [d.key i, coins, vault] := by
  intro k out
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  exact wrote.others k (fun member => out.1 (List.mem_singleton.mp member))
    fun member => (both k member).elim out.2.1 out.2.2

end Attempt

/-! ### Op 1 -/

section LockCoins
variable (d : Audit.LockCoins)

/-- What a lock asks of the escrow, new or used. -/
def Theirs : Prop := if d.IsNew then d.escrow.signed else d.escrow.before.magic = GOV_ESCROW_MAGIC ∧
  d.escrow.before.realm = d.realm.key ∧ d.escrow.before.owner = d.voter.key

theorem lock_read_iff (v : GovernanceModule.Lock) : (lockHandler d.c.slot).read.eval d.inputs = .ok v ↔
    (d.realm.before.mint = d.mint.key ∧ d.realm.before.escrowVault = d.vault.key ∧ 0 < d.amount) ∧ Theirs d ∧
    ⟨d.amount, byteArrayRead d.mint.old.data 44, d.realm.key, d.voter.key, d.escrow.before.magic == 0,
      d.escrow.before.amount, d.escrow.before.unlockSlot⟩ = v := by
  dsl_unpack lockHandler
  unfold Theirs
  by_cases new : d.IsNew
  · have zero : byteArrayReadU32 (d.inputs.acct GovernanceModule.LockCoins.escrow).data VoteEscrow.magicOff.toNat = 0 :=
      new
    rw [ite_eq_left new]
    constructor
    · rintro ⟨amount, asked, theirs, rfl⟩
      obtain ⟨mint, vault, positive, rfl⟩ := (amount_iff d _ _ _ _).mp asked
      change (if _ == 0 then Query.eval _ d.inputs else Query.eval _ d.inputs) = _ at theirs
      simp only [zero, beq_self_eq_true, ite_true] at theirs
      dsl_unpack Query.signer at theirs
      exact ⟨⟨mint, vault, positive⟩, of_decide_eq_true (p := d.key 1 ∈ d.sg) theirs, rfl⟩
    · rintro ⟨⟨mint, vault, positive⟩, signed, rfl⟩
      refine ⟨_, (amount_iff d _ _ _ _).mpr ⟨mint, vault, positive, rfl⟩, ?_, rfl⟩
      change (if _ == 0 then Query.eval _ d.inputs else Query.eval _ d.inputs) = _
      simp only [zero, beq_self_eq_true, ite_true]
      dsl_unpack Query.signer
      exact decide_eq_true (p := d.key 1 ∈ d.sg) signed
  · have used : (byteArrayReadU32 (d.inputs.acct GovernanceModule.LockCoins.escrow).data VoteEscrow.magicOff.toNat ==
        0) = false := beq_false_of_ne new
    rw [ite_eq_right new]
    constructor
    · rintro ⟨amount, asked, theirs, rfl⟩
      obtain ⟨mint, vault, positive, rfl⟩ := (amount_iff d _ _ _ _).mp asked
      change (if _ == 0 then Query.eval _ d.inputs else Query.eval _ d.inputs) = _ at theirs
      simp only [used, Bool.false_eq_true, ite_false] at theirs
      dsl_unpack Query.signer at theirs
      exact ⟨⟨mint, vault, positive⟩, theirs, rfl⟩
    · rintro ⟨⟨mint, vault, positive⟩, theirs, rfl⟩
      refine ⟨_, (amount_iff d _ _ _ _).mpr ⟨mint, vault, positive, rfl⟩, ?_, rfl⟩
      change (if _ == 0 then Query.eval _ d.inputs else Query.eval _ d.inputs) = _
      simp only [used, Bool.false_eq_true, ite_false]
      dsl_unpack Query.signer
      exact theirs

theorem lock_specs_iff : (∀ p ∈ (lockHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧
    (d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size d.escrow.before.magic) ∧ d.voter.signed ∧
    ({ minSize := 82 } : AccountSpec (Fin 7)).Sat d.inputs 4 := by
  have realm := d.sat_record 0 (realmSpec : AccountSpec (Fin 7)) rfl rfl rfl rfl (UInt64.le_refl _)
  constructor
  · intro sat
    exact ⟨(realm.mp (sat _ (List.Mem.head _))).2.2,
      (escrow_iff d 1).mp (sat _ (List.Mem.tail _ (List.Mem.head _))),
      (signer_iff d 2).mp (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
      sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨isRealm, escrow, signed, mint⟩
    exact List.forall_mem_cons.mpr ⟨realm.mpr ⟨nofun, nofun, isRealm⟩, List.forall_mem_cons.mpr
      ⟨(escrow_iff d 1).mpr escrow, List.forall_mem_cons.mpr ⟨(signer_iff d 2).mpr signed,
        List.forall_mem_cons.mpr ⟨mint, nofun⟩⟩⟩⟩

/-- The words that a lock writes. -/
abbrev escrowWords (realm owner : Pubkey) (amount until_ : UInt64) : Contract.Words :=
  (Writes.put VoteEscrow.magicOff GOV_ESCROW_MAGIC.toUInt64 <|
    DslPubkeyQuery.putPubkey VoteEscrow.realmOff realm <| DslPubkeyQuery.putPubkey VoteEscrow.ownerOff owner <|
    Writes.put VoteEscrow.amountOff amount <| Writes.put VoteEscrow.unlockSlotOff until_ Writes.nil).words

/-- They are all the fields of an escrow. -/
theorem escrow_all (a : ChainAcct) (size : a.data.size = 88) (realm owner : Pubkey) (amount until_ : UInt64) :
    VoteEscrow.readBytes (afterWrites a (escrowWords realm owner amount until_)) =
      ⟨GOV_ESCROW_MAGIC, realm, owner, amount, until_⟩ := by
  change VoteEscrow.readBytes (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch a.data
    0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _) = _
  simp only [VoteEscrow.readBytes, u32_low, VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
    VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.reduceToNat]
  dsl_read_back
  rfl

theorem escrow_size (a : ChainAcct) (realm owner : Pubkey) (amount until_ : UInt64) :
    (afterWrites a (escrowWords realm owner amount until_)).size = a.data.size := by
  change (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch (patch a.data
    0 _) 8 _) 16 _) 24 _) 32 _) 40 _) 48 _) 56 _) 64 _) 72 _) 80 _).size = _
  simp only [patch_size]

theorem lock_effect : LockCoins.Effect := by
  intro d ok
  obtain ⟨met, v, new, did⟩ := d.met_transfer lockHandler (spl := lockTransfer) dispatch_eq lock_member (lock_safe _)
    (lock_bounded _) (fun _ _ _ _ => rfl) rfl (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 5)⟩) ok
  obtain ⟨isRealm, ⟨writable, record⟩, signed, -⟩ := (lock_specs_iff d).mp met.specs
  obtain ⟨⟨mint, vault, positive⟩, theirs, rfl⟩ := (lock_read_iff d v).mp did.read
  obtain ⟨sum, total⟩ : new = (if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount) + d.amount ∧
      new.toNat = (if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount).toNat + d.amount.toNat :=
    add_ok did.computed
  obtain ⟨after, only⟩ := escrow_written d (i := 1) ok did.moved did.wrote record.1 record.2.2.1 (escrow_size _ _ _ _ _)
  replace after : d.escrow.after = ⟨GOV_ESCROW_MAGIC, d.realm.key, d.voter.key, new,
      if d.escrow.before.magic == 0 then 0 else d.escrow.before.unlockSlot⟩ :=
    after.trans (escrow_all _ record.2.2.1 _ _ _ _)
  obtain ⟨made, one, is⟩ := did.call
  refine ⟨⟨⟨met.count, met.distinct⟩, ⟨did.long, positive⟩, ⟨isRealm, mint, vault⟩, signed, ⟨writable, ?_⟩, did.token⟩,
    did.moved, ?_, only,
    others d (i := 1) did.wrote fun _ listed => (List.mem_cons.mp listed).imp id List.mem_singleton.mp,
    made, _, _, one, is.1, is.2.2⟩
  · unfold Theirs at theirs
    by_cases fresh : d.IsNew
    · rw [ite_eq_left fresh] at theirs ⊢
      exact ⟨theirs, fresh ▸ record⟩
    · have no : (d.escrow.before.magic == 0) = false := beq_false_of_ne fresh
      simp only [no, Bool.false_eq_true, ite_false] at total
      rw [ite_eq_right fresh] at theirs ⊢
      exact ⟨theirs.1 ▸ record, theirs.2.1, theirs.2.2, total ▸ UInt64.toNat_lt _⟩
  · refine after.trans ?_
    by_cases fresh : d.IsNew
    · have yes : (d.escrow.before.magic == 0) = true := beq_iff_eq.mpr fresh
      simp only [yes, fresh, ite_true] at sum ⊢
      rw [sum, UInt64.zero_add]
    · have no : (d.escrow.before.magic == 0) = false := beq_false_of_ne fresh
      simp only [no, Bool.false_eq_true, ite_false] at sum ⊢
      rw [ite_eq_right fresh, ite_eq_right fresh, sum]

/-- The words of the escrow, and that only the two token accounts were passed to SPL Token. -/
theorem lock_wrote (ok : d.ok) : WroteBut d.c d.committed d.pid
    [(d.escrow.key, escrowWords d.realm.key d.voter.key
      ((if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount) + d.amount)
      (if d.escrow.before.magic == 0 then 0 else d.escrow.before.unlockSlot))] [d.coins.key, d.vault.key] := by
  obtain ⟨-, v, new, did⟩ := d.met_transfer lockHandler (spl := lockTransfer) dispatch_eq lock_member (lock_safe _)
    (lock_bounded _) (fun _ _ _ _ => rfl) rfl (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 5)⟩) ok
  obtain ⟨-, -, rfl⟩ := (lock_read_iff d v).mp did.read
  obtain ⟨sum, -⟩ : new = (if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount) + d.amount ∧
      new.toNat = (if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount).toNat + d.amount.toNat :=
    add_ok did.computed
  exact sum ▸ did.wrote

theorem lock_works : LockCoins.Works := by
  intro d allowed coins vault voterSize transfer
  obtain ⟨⟨count, distinct⟩, ⟨long, positive⟩, ⟨isRealm, mint, sameVault⟩, signed, ⟨writable, theirs⟩, token⟩ := allowed
  have parts : IsRecord d.escrow.old d.pid VoteEscrow.size d.escrow.before.magic ∧ Theirs d ∧
      (if d.escrow.before.magic == 0 then 0 else d.escrow.before.amount).toNat + d.amount.toNat < 2 ^ 64 := by
    unfold Theirs
    by_cases fresh : d.IsNew
    · have yes : (d.escrow.before.magic == 0) = true := beq_iff_eq.mpr fresh
      rw [ite_eq_left fresh] at theirs ⊢
      refine ⟨⟨theirs.2.1, theirs.2.2.1, theirs.2.2.2.1, rfl⟩, theirs.1, ?_⟩
      simp only [yes, ite_true]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _)) (UInt64.toNat_lt _)
    · have no : (d.escrow.before.magic == 0) = false := beq_false_of_ne fresh
      rw [ite_eq_right fresh] at theirs ⊢
      refine ⟨⟨theirs.1.1, theirs.1.2.1, theirs.1.2.2.1, rfl⟩, ⟨theirs.1.2.2.2, theirs.2.1, theirs.2.2.1⟩, ?_⟩
      simp only [no, Bool.false_eq_true, ite_false]
      exact theirs.2.2.2
  obtain ⟨record, asked, fits⟩ := parts
  have met : d.Meets (lockHandler d.c.slot) := ⟨count, distinct,
    (lock_specs_iff d).mpr ⟨isRealm, ⟨writable, record⟩, signed, mint_sat d 4 transfer.mintSize⟩, _, _,
    (lock_read_iff d _).mpr ⟨⟨mint, sameVault, positive⟩, asked, rfl⟩, ite_eq_left fits⟩
  refine d.meets_transfer lockHandler (spl := lockTransfer) dispatch_eq lock_member (lock_safe _) (lock_bounded _)
    (fun _ _ _ _ => rfl) nofun (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 7) ≠ 3), (by decide : (1 : Fin 7) ≠ 4), (by decide : (1 : Fin 7) ≠ 5)⟩) long met
    fun v _ read _ => ?_
  obtain ⟨-, -, rfl⟩ := (lock_read_iff d v).mp read
  exact ⟨token, transfer, signed, coins, vault, voterSize⟩

end LockCoins

/-! ### Op 2 -/

section UnlockCoins
variable (d : Audit.UnlockCoins)

theorem unlock_read_iff (v : GovernanceModule.Unlock) : (unlockHandler d.c.slot).read.eval d.inputs = .ok v ↔
    (d.realm.before.mint = d.mint.key ∧ d.realm.before.escrowVault = d.vault.key ∧ 0 < d.amount) ∧
    d.escrow.before.realm = d.realm.key ∧ d.escrow.before.owner = d.owner.key ∧
    ⟨d.amount, byteArrayRead d.mint.old.data 44, d.realm.before.escAuthBump, d.escrow.before.amount,
      d.escrow.before.unlockSlot⟩ = v := by
  dsl_unpack unlockHandler
  constructor
  · rintro ⟨amount, asked, realm, owner, rfl⟩
    obtain ⟨mint, vault, positive, rfl⟩ := (amount_iff d _ _ _ _).mp asked
    exact ⟨⟨mint, vault, positive⟩, realm, owner, rfl⟩
  · rintro ⟨⟨mint, vault, positive⟩, realm, owner, rfl⟩
    exact ⟨_, (amount_iff d _ _ _ _).mpr ⟨mint, vault, positive, rfl⟩, realm, owner, rfl⟩

theorem unlock_specs_iff : (∀ p ∈ (unlockHandler d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    IsRecord d.realm.old d.pid GovRealm.size GOV_REALM_MAGIC ∧
    (d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC) ∧ d.owner.signed ∧
    ({ minSize := 82 } : AccountSpec (Fin 8)).Sat d.inputs 4 := by
  have realm := d.sat_record 0 (realmSpec : AccountSpec (Fin 8)) rfl rfl rfl rfl (UInt64.le_refl _)
  have escrow := d.sat_record 1 { (escrowSpec : AccountSpec (Fin 8)) with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC), errTag := GErr.badMagic } rfl rfl rfl rfl (UInt64.le_refl _)
  constructor
  · intro sat
    have second := escrow.mp (sat _ (List.Mem.tail _ (List.Mem.head _)))
    exact ⟨(realm.mp (sat _ (List.Mem.head _))).2.2, ⟨second.1 rfl, second.2.2⟩,
      (signer_iff d 2).mp (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
      sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
  · rintro ⟨isRealm, ⟨writable, isEscrow⟩, signed, mint⟩
    exact List.forall_mem_cons.mpr ⟨realm.mpr ⟨nofun, nofun, isRealm⟩, List.forall_mem_cons.mpr
      ⟨escrow.mpr ⟨fun _ => writable, nofun, isEscrow⟩, List.forall_mem_cons.mpr ⟨(signer_iff d 2).mpr signed,
        List.forall_mem_cons.mpr ⟨mint, nofun⟩⟩⟩⟩

theorem unlock_compute_iff (v : GovernanceModule.Unlock) (left : UInt64) :
    ((unlockHandler d.c.slot).compute v d.c.slot).eval = .ok left ↔
      v.until_ ≤ d.c.slot ∧ v.amount ≤ v.held ∧ v.held - v.amount = left := by
  dsl_unpack unlockHandler

/-- A new amount in an escrow. -/
theorem escrow_amount (d : ByteArray) (size : d.size = 88) (v : UInt64) :
    VoteEscrow.readBytes (patch d 72 (u64ToLeBytes v)) = { VoteEscrow.readBytes d with amount := v } := by
  simp only [VoteEscrow.readBytes, u32_low, VoteEscrow.magicOff, VoteEscrow.realmOff, VoteEscrow.ownerOff,
    VoteEscrow.amountOff, VoteEscrow.unlockSlotOff, UInt64.reduceToNat]
  dsl_read_back

theorem unlock_effect : UnlockCoins.Effect := by
  intro d ok
  obtain ⟨met, v, new, did⟩ := d.met_transfer unlockHandler (spl := unlockTransfer) dispatch_eq unlock_member
    (unlock_safe _) (unlock_bounded _) (fun _ _ _ _ => rfl) rfl (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 8) ≠ 5), (by decide : (1 : Fin 8) ≠ 3)⟩) ok
  obtain ⟨isRealm, ⟨writable, isEscrow⟩, signed, -⟩ := (unlock_specs_iff d).mp met.specs
  obtain ⟨⟨mint, vault, positive⟩, realm, owner, rfl⟩ := (unlock_read_iff d v).mp did.read
  obtain ⟨over, enough, rfl⟩ := (unlock_compute_iff d _ _).mp did.computed
  obtain ⟨after, only⟩ := escrow_written d (i := 1) ok did.moved did.wrote isEscrow.1 isEscrow.2.2.1 (patch_size _ _ _)
  obtain ⟨made, one, is⟩ := did.call
  exact ⟨⟨⟨met.count, met.distinct⟩, ⟨did.long, positive⟩, ⟨isRealm, mint, vault⟩, ⟨signed, owner⟩,
    ⟨writable, isEscrow, realm⟩, over, enough, did.token⟩, did.moved, after.trans (escrow_amount _ isEscrow.2.2.1 _),
    only,
    others d (i := 1) did.wrote fun _ listed => ((List.mem_cons.mp listed).imp id List.mem_singleton.mp).symm,
    made, _, _, one, is.1, is.2.2⟩

/-- The canonical address with its bump is what the program signs with. -/
theorem derived_of_canonical {realm pid authority : Pubkey} {bump : UInt8}
    (found : CanonicalBump (vaultSeeds realm) pid authority bump) :
    pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm bump) (pubkeyToBytes pid) = pubkeyToBytes authority ∧
      ConcreteIsOffCurvePda authority := by
  obtain ⟨_, _, digest, _, off, _⟩ := tryFindPda_some_spec _ _ found
  exact ⟨digest.symm, (concreteIsOffCurvePda_iff_isOffCurveBytes authority).mpr off⟩

theorem unlock_works : UnlockCoins.Works := by
  intro d allowed coins vault address authoritySize transfer
  obtain ⟨⟨count, distinct⟩, ⟨long, positive⟩, ⟨isRealm, mint, sameVault⟩, ⟨signed, owner⟩,
    ⟨writable, isEscrow, realm⟩, over, enough, token⟩ := allowed
  have met : d.Meets (unlockHandler d.c.slot) := ⟨count, distinct,
    (unlock_specs_iff d).mpr ⟨isRealm, ⟨writable, isEscrow⟩, signed, mint_sat d 4 transfer.mintSize⟩, _, _,
    (unlock_read_iff d _).mpr ⟨⟨mint, sameVault, positive⟩, realm, owner, rfl⟩,
    (unlock_compute_iff d _ _).mpr ⟨over, enough, rfl⟩⟩
  refine d.meets_transfer unlockHandler (spl := unlockTransfer) dispatch_eq unlock_member (unlock_safe _)
    (unlock_bounded _) (fun _ _ _ _ => rfl) nofun (by decide)
    (fun _ => ⟨(by decide : (1 : Fin 8) ≠ 5), (by decide : (1 : Fin 8) ≠ 4), (by decide : (1 : Fin 8) ≠ 3)⟩) long met
    fun v _ read _ => ?_
  obtain ⟨-, -, -, rfl⟩ := (unlock_read_iff d v).mp read
  exact ⟨token, transfer, derived_of_canonical address, vault, coins, authoritySize⟩

end UnlockCoins

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Lock."

end Percolator.Governance.Proofs.Lock
