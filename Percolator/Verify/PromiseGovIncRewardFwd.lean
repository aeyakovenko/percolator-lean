import LeanSVM.Verify.Hygiene
import Percolator.Governance.Proofs.Lock

/-!
# A staked voter gets their coins back (`S13`)

`UnlockCoins.Works` and `UnlockCoins.Effect` in `Governance/Audit/Lock.lean`, for the whole stake and with the wait
before it: the owner alone signs, and nobody else has to act or agree.
-/
set_option autoImplicit false

namespace Percolator.Verify.PromiseGovIncRewardFwd
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.GovernanceModule
open Percolator.Governance.Audit Percolator.Governance.Proofs

/-- The size limits of an instruction do not depend on the time. -/
private theorem bounds_later {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (now : UInt64) (bounds : AgaveTxBounds c metas signers data) :
    AgaveTxBounds { c with slot := now } metas signers data := by
  have same : ∀ (rest : List TxAccMeta) (seen : List Pubkey),
      txAccSpecsAux { c with slot := now } metas signers seen rest = txAccSpecsAux c metas signers seen rest := by
    intro rest
    induction rest with
    | nil => exact fun _ => rfl
    | cons m rest ih => exact fun seen => congrArg _ (ih (m.key :: seen))
  refine ⟨bounds.1, bounds.2.1, ?_⟩
  rw [txAccSpecs, same]
  exact bounds.2.2

/-- The same call on the same accounts, in slot `now`. -/
def inSlot (d : UnlockCoins) (now : UInt64) : UnlockCoins :=
  { d with c := { d.c with slot := now }, fits := bounds_later now d.fits }

/-- An unlock of the whole stake that only the owner signs. Apart from the time, the program and SPL Token accept it:
the program would in the first slot after the lock. `transfer` includes that the vault holds the coins, and that
neither the vault nor `coins` is frozen. -/
structure UnlockReady (d : UnlockCoins) : Prop where
  allowed : (inSlot d d.escrow.before.unlockSlot).Allowed
  whole : d.amount = d.escrow.before.amount
  alone : d.sg = [d.owner.key]
  writable : d.coins.writable ∧ d.vault.writable
  authority : CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key d.realm.before.escAuthBump
  authoritySize : d.authority.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  transfer : SplTransferFacts d.vault.old d.mint.old d.coins.old d.mint.key d.authority.key d.amount
    (byteArrayRead d.mint.old.data 44)

section
variable (d : UnlockCoins) (slot : UInt64)

private theorem realm_old : (inSlot d slot).realm.old = d.realm.old := rfl
private theorem escrow_old : (inSlot d slot).escrow.old = d.escrow.old := rfl
private theorem realm_before : (inSlot d slot).realm.before = d.realm.before :=
  congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) (realm_old d slot)
private theorem escrow_before : (inSlot d slot).escrow.before = d.escrow.before :=
  congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) (escrow_old d slot)
end

/-- Only the time matters for the lock. -/
private theorem allowed_later {d : UnlockCoins} {first now : UInt64} (allowed : (inSlot d first).Allowed)
    (over : d.escrow.before.unlockSlot ≤ now) : (inSlot d now).Allowed := by
  obtain ⟨accounts, data, realm, owner, escrow, -, enough, token⟩ := allowed
  unfold InRealm at realm
  rw [realm_old, realm_before] at realm
  rw [escrow_before] at owner escrow enough
  rw [escrow_old] at escrow
  refine ⟨accounts, data, ?_, ?_, ?_, ?_, ?_, token⟩
  · unfold InRealm
    rw [realm_old, realm_before]
    exact realm
  · rw [escrow_before]
    exact owner
  · rw [escrow_before, escrow_old]
    exact escrow
  · rw [escrow_before]
    exact over
  · rw [escrow_before]
    exact enough

/-- The owner of a stake waits until the lock is over, however long after, and sends one instruction that only they
sign. It pays the whole stake from the vault, the escrow is empty, and no account of anybody else changes. -/
theorem gov_staked_voter_exits_after_lock {d : UnlockCoins} (ready : UnlockReady d) {now : UInt64}
    (over : d.escrow.before.unlockSlot ≤ now) :
    (inSlot d now).ok ∧ (inSlot d now).escrow.after.amount = 0 ∧
      Transferred (inSlot d now).c (inSlot d now).committed d.mint.key d.vault.key d.coins.key d.authority.key
        d.escrow.before.amount ∧
      (inSlot d now).OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] := by
  have address : CanonicalBump (vaultSeeds (inSlot d now).realm.key) (inSlot d now).pid (inSlot d now).authority.key
      (inSlot d now).realm.before.escAuthBump := by
    rw [realm_before]
    exact ready.authority
  have ok : (inSlot d now).ok := Lock.unlock_works (inSlot d now) (allowed_later ready.allowed over) ready.writable.1
    ready.writable.2 address ready.authoritySize ready.transfer
  obtain ⟨_, moved, left, _, others, _⟩ := Lock.unlock_effect (inSlot d now) ok
  rw [escrow_before] at left
  refine ⟨ok, ?_, ready.whole ▸ moved, others⟩
  have empty : d.escrow.before.amount - d.amount = 0 := by
    rw [ready.whole]
    exact UInt64.sub_self _
  exact (congrArg VoteEscrow.amount left).trans empty

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovIncRewardFwd."

end Percolator.Verify.PromiseGovIncRewardFwd
