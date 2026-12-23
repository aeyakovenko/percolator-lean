import LeanSVM.Verify.HandlerMeets
import Percolator.Governance.Proofs.LockWorks

/-!
# Proofs of `Governance/Audit/Lock.lean`

The older sentences (`OldWords.lean`) say the same about `Did`. Here they become sentences about an attempt.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.Lock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CheckedDispatch LeanSVM.Verify.VerifiedHandler
open Percolator.GovernanceModule Percolator.Governance.Audit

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

theorem keys (all : d.metas.length = n) : d.metas.map (·.key) = List.ofFn d.key := by
  refine List.ext_getElem (by simp [all]) fun i _ _ => ?_
  simp only [List.getElem_map, List.getElem_ofFn]
  rfl

/-- A successful attempt is one step of the transaction model. -/
theorem step (ok : d.ok) : EntryStep (governance d.pid (fun _ => False) fun _ => False) d.c
    (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  rw [committed, calls]
  exact .ours d.policy (fun _ _ => Or.inl ⟨trivial, id⟩) d.fits d.unlinked run rfl

/-- The same in the older words. -/
theorem did (ok : d.ok) (all : d.metas.length = n) : Did d.pid op (List.ofFn d.key) d.sg d.ix d.c d.committed := by
  refine ⟨⟨_, _, d.metas, d.calls, step d ok, ?_⟩, d.opcode⟩
  rw [List.length_ofFn, List.take_of_length_le (Nat.le_of_eq all)]
  exact keys d all

theorem new_eq (ok : d.ok) {k : Pubkey} (only : OnlyData d.c d.committed k)
    (live : (d.c.acctOrEmpty k).lamports ≠ 0) : d.after.acctOrEmpty k = d.committed.acctOrEmpty k :=
  d.after_acct ok (.inl (by
    rw [only.1]
    exact live))

theorem only_data (ok : d.ok) {R : Type} (read : ByteArray → R) (i : Fin n)
    (only : OnlyData d.c d.committed (d.key i)) (live : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) :
    (d.account i read).OnlyDataChanges := by
  have new : (d.account i read).new = d.committed.acctOrEmpty (d.key i) := new_eq d ok only live
  refine ⟨live, ?_, ?_⟩
  · rw [new]
    exact only.1
  · rw [new]
    exact only.2

theorem one_transfer (ok : d.ok) (tag : byteArrayRead d.ix 0 = 1 ∨ byteArrayRead d.ix 0 = 2) : OneTransfer d.calls :=
  lockCallsOnlyToken _ _ _ _ _ _ _ _ _ (step d ok) tag

end Attempt

/-! ### Lock -/

theorem lock_effect : LockCoins.Effect := by
  intro d ok
  have met := d.met lockHandler dispatch_eq lock_member (lock_safe _) (lock_bounded _) ok
  have writable := (met.specs _ (List.Mem.tail _ (List.Mem.head _))).writable rfl
  obtain ⟨long, positive, signed, isRealm, mint, vault, token, sent, isNow, realmNow, ownerNow, theirs, only, others⟩ :=
    lockCountsEveryCoin d.pid d.sg d.ix d.c d.committed d.realm.key d.escrow.key d.voter.key d.coins.key d.mint.key
      d.vault.key d.tokenProgram.key (did d ok met.count)
  have same := only.1
  have live : d.escrow.old.lamports ≠ 0 := fun zero => isNow.1 (by
    rw [same]
    exact zero)
  have owned : d.escrow.old.owner = d.pid := by
    have := isNow.2.1
    rw [same] at this
    exact this
  have size : d.escrow.old.data.size = VoteEscrow.size.toNat := only.2.symm.trans isNow.2.2.1
  have after : d.escrow.after = escrowAt d.committed d.escrow.key :=
    congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) (new_eq d ok only live)
  have oldRecord : escrowAt d.c d.escrow.key = d.escrow.before := rfl
  have magicNow := isNow.2.2.2
  rw [← after] at realmNow ownerNow theirs magicNow
  rw [oldRecord] at theirs
  refine ⟨⟨⟨met.count, met.distinct⟩, ⟨long, positive⟩, ⟨isRealm, mint.symm, vault.symm⟩, signed, ⟨writable, ?_⟩,
    token⟩, sent, ?_, only_data d ok _ 1 only live, others, one_transfer d ok (.inl d.opcode.2)⟩
  · by_cases fresh : d.escrow.before.magic = 0
    · rw [ite_eq_left fresh] at theirs
      rw [ite_eq_left (show d.IsNew from fresh)]
      exact ⟨theirs.1, live, owned, size, fresh⟩
    · rw [ite_eq_right fresh] at theirs
      rw [ite_eq_right (show ¬ d.IsNew from fresh)]
      obtain ⟨isEscrow, sameRealm, sameOwner, _, sum⟩ := theirs
      exact ⟨isEscrow, sameRealm, sameOwner, by
        change d.escrow.before.amount.toNat + (byteArrayReadU64 d.ix 1).toNat < 2 ^ 64
        rw [← sum]
        exact UInt64.toNat_lt _⟩
  · generalize d.escrow.after = now at *
    obtain ⟨magic, realm, owner, amount, until_⟩ := now
    dsimp only at realmNow ownerNow theirs magicNow
    subst realmNow ownerNow magicNow
    by_cases fresh : d.escrow.before.magic = 0
    · rw [ite_eq_left fresh] at theirs
      rw [ite_eq_left (show d.IsNew from fresh), ite_eq_left (show d.IsNew from fresh), theirs.2.1, theirs.2.2]
      rfl
    · rw [ite_eq_right fresh] at theirs
      obtain ⟨_, _, _, slot, sum⟩ := theirs
      have total : amount = d.escrow.before.amount + d.amount := by
        apply UInt64.toNat_inj.mp
        rw [sum]
        exact (MathAuto.toNat_add_eq (sum ▸ UInt64.toNat_lt _)).symm
      rw [ite_eq_right (show ¬ d.IsNew from fresh), ite_eq_right (show ¬ d.IsNew from fresh), total, slot]

theorem lock_works : LockCoins.Works := by
  intro d allowed coins vault voterSize transfer
  obtain ⟨⟨count, distinct⟩, data, ⟨isRealm, mint, sameVault⟩, signed, ⟨writable, theirs⟩, token⟩ := allowed
  have record : d.escrow.old.lamports ≠ 0 ∧ d.escrow.old.owner = d.pid ∧
      d.escrow.old.data.size = VoteEscrow.size.toNat := by
    split at theirs
    · exact ⟨theirs.2.1, theirs.2.2.1, theirs.2.2.2.1⟩
    · exact ⟨theirs.1.1, theirs.1.2.1, theirs.1.2.2.1⟩
  have names : d.metas.map (·.key) = [d.realm.key, d.escrow.key, d.voter.key, d.coins.key, d.mint.key, d.vault.key,
      splTokenProgId] := by
    rw [keys d count, ← token]
    rfl
  refine lockWorks d.pid d.sg d.metas d.ix d.c d.realm.key d.escrow.key d.voter.key d.coins.key d.mint.key d.vault.key
    ⟨⟨d.fits, names, names ▸ distinct, ?_, d.opcode.2⟩, data⟩ signed voterSize isRealm mint.symm sameVault.symm
    record.1 record.2.1 record.2.2 ?_ transfer { d with enough := Nat.zero_le _ } rfl rfl rfl rfl rfl
  · intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact writable
    · exact coins
    · exact vault
  · by_cases fresh : d.escrow.before.magic = 0
    · rw [ite_eq_left (show d.IsNew from fresh)] at theirs
      exact (ite_eq_left fresh).mpr theirs.1
    · rw [ite_eq_right (show ¬ d.IsNew from fresh)] at theirs
      exact (ite_eq_right fresh).mpr ⟨theirs.1.2.2.2, theirs.2⟩

/-! ### Unlock -/

theorem unlock_effect : UnlockCoins.Effect := by
  intro d ok
  have met := d.met unlockHandler dispatch_eq unlock_member (unlock_safe _) (unlock_bounded _) ok
  have writable := (met.specs _ (List.Mem.tail _ (List.Mem.head _))).writable rfl
  obtain ⟨long, positive, signed, isRealm, mint, vault, token, sent, isEscrow, sameRealm, sameOwner, over, enough, now,
    only, others⟩ := unlockPaysTheOwner d.pid d.sg d.ix d.c d.committed d.realm.key d.escrow.key d.owner.key d.coins.key
      d.mint.key d.vault.key d.authority.key d.tokenProgram.key (did d ok met.count)
  have after : d.escrow.after = escrowAt d.committed d.escrow.key :=
    congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) (new_eq d ok only isEscrow.1)
  exact ⟨⟨⟨met.count, met.distinct⟩, ⟨long, positive⟩, ⟨isRealm, mint.symm, vault.symm⟩, ⟨signed, sameOwner⟩,
    ⟨writable, isEscrow, sameRealm⟩, over, enough, token⟩, sent, after.trans now, only_data d ok _ 1 only isEscrow.1,
    others, one_transfer d ok (.inr d.opcode.2)⟩

/-- The canonical address with its bump is what the program signs with. -/
theorem derived_of_canonical {realm pid authority : Pubkey} {bump : UInt8}
    (found : CanonicalBump (vaultSeeds realm) pid authority bump) :
    pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm bump) (pubkeyToBytes pid) = pubkeyToBytes authority ∧
      ConcreteIsOffCurvePda authority := by
  obtain ⟨_, _, digest, _, off, _⟩ := tryFindPda_some_spec _ _ found
  exact ⟨digest.symm, (concreteIsOffCurvePda_iff_isOffCurveBytes authority).mpr off⟩

theorem unlock_works : UnlockCoins.Works := by
  intro d allowed coins vault address authoritySize transfer
  obtain ⟨⟨count, distinct⟩, data, ⟨isRealm, mint, sameVault⟩, ⟨signed, sameOwner⟩, ⟨writable, isEscrow, sameRealm⟩,
    over, enough, token⟩ := allowed
  have names : d.metas.map (·.key) = [d.realm.key, d.escrow.key, d.owner.key, d.coins.key, d.mint.key, d.vault.key,
      d.authority.key, splTokenProgId] := by
    rw [keys d count, ← token]
    rfl
  obtain ⟨derived, offCurve⟩ := derived_of_canonical address
  refine unlockWorks d.pid d.sg d.metas d.ix d.c d.realm.key d.escrow.key d.owner.key d.coins.key d.mint.key d.vault.key
    d.authority.key ⟨⟨d.fits, names, names ▸ distinct, ?_, d.opcode.2⟩, data⟩ signed authoritySize isRealm mint.symm
    sameVault.symm isEscrow sameRealm sameOwner over enough derived offCurve transfer
    { d with enough := Nat.zero_le _ } rfl rfl rfl rfl rfl
  intro k listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact writable
  · exact coins
  · exact vault

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.Lock."

end Percolator.Governance.Proofs.Lock
