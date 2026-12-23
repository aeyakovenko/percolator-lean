import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.TransactionHandlerTransfer
import Percolator.Governance.Audit.OpenRealm

/-!
# Ops 1 and 2: LockVoteCoins and UnlockVoteCoins

A voter pays coins into the one vault of the realm. The escrow account says how many of the coins in the vault are
this voter's, and until when they are locked. Data of both: the op, then the amount (8 bytes).
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.GovernanceModule

svm_call LockCoins accounts GovernanceModule.LockCoins entry dispatch opcode 1
  records realm : GovRealm, escrow : VoteEscrow
svm_call UnlockCoins accounts GovernanceModule.UnlockCoins entry dispatch opcode 2
  records realm : GovRealm, escrow : VoteEscrow

/-- The mint and the vault are the ones that this realm of the program names. -/
def InRealm (realm : AttemptAccount GovRealm) (pid mint vault : Pubkey) : Prop :=
  IsRecord realm.old pid GovRealm.size GOV_REALM_MAGIC ∧ realm.before.mint = mint ∧ realm.before.escrowVault = vault

/-- Exactly one call of another program: a transfer by SPL Token, never a mint or a burn. -/
def OneTransfer (calls : List CpiCall) : Prop := ∃ call amount decimals, calls = [call] ∧
  call.programIs splTokenProgId ∧ call.data = CallRecord.transferCheckedData amount decimals

/-! ### Lock -/

def LockCoins.amount (d : LockCoins) : UInt64 := byteArrayReadU64 d.ix 1

/-- The escrow account was never used. -/
def LockCoins.IsNew (d : LockCoins) : Prop := d.escrow.before.magic = 0
instance (d : LockCoins) : Decidable d.IsNew := inferInstanceAs (Decidable (_ = _))

/-- What the program asks of a lock. The voter signs. The escrow is an unused account of this program that signs too,
or it is this voter's escrow in this realm. So nobody can lock into the escrow of somebody else. -/
structure LockCoins.Allowed (d : LockCoins) : Prop where
  accounts : d.metas.length = 7 ∧ d.Distinct
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  realm : InRealm d.realm d.pid d.mint.key d.vault.key
  voter : d.voter.signed
  escrow : d.escrow.writable ∧ if d.IsNew then d.escrow.signed ∧ IsRecord d.escrow.old d.pid VoteEscrow.size 0
    else IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC ∧ d.escrow.before.realm = d.realm.key ∧
      d.escrow.before.owner = d.voter.key ∧ d.escrow.before.amount.toNat + d.amount.toNat < 2 ^ 64
  token : d.tokenProgram.key = splTokenProgId

/-- 1. A lock that succeeds: exactly the amount leaves the voter's token account, arrives in the vault that the realm
names, and is added to the voter's escrow. Coins that are added to an escrow that has voted are locked as long as the
older ones, until the same slot. Coins in a new escrow are not locked until they vote. Nothing else changes, and the
only call is one transfer by SPL Token. -/
def LockCoins.Effect : Prop := ∀ d : LockCoins, d.ok →
  d.Allowed ∧ Transferred d.c d.committed d.mint.key d.coins.key d.vault.key d.voter.key d.amount ∧
  d.escrow.after =
    { magic := GOV_ESCROW_MAGIC, realm := d.realm.key, owner := d.voter.key
      amount := if d.IsNew then d.amount else d.escrow.before.amount + d.amount
      unlockSlot := if d.IsNew then 0 else d.escrow.before.unlockSlot } ∧
  d.escrow.OnlyDataChanges ∧ d.OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] ∧ OneTransfer d.calls

/-- 2. A voter can always lock coins that they own. What SPL Token asks for is in `SplTransferFacts`. -/
def LockCoins.Works : Prop := ∀ d : LockCoins, d.Allowed → d.coins.writable → d.vault.writable →
  d.voter.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
  SplTransferFacts d.coins.old d.mint.old d.vault.old d.mint.key d.voter.key d.amount
    (byteArrayRead d.mint.old.data 44) → d.ok

/-! ### Unlock -/

def UnlockCoins.amount (d : UnlockCoins) : UInt64 := byteArrayReadU64 d.ix 1

/-- What the program asks of an unlock. The owner of the escrow signs, and the lock is over: the current slot is the
unlock slot or a later one. The amount can be a part of what the escrow holds. -/
structure UnlockCoins.Allowed (d : UnlockCoins) : Prop where
  accounts : d.metas.length = 8 ∧ d.Distinct
  data : 9 ≤ d.ix.size ∧ 0 < d.amount
  realm : InRealm d.realm d.pid d.mint.key d.vault.key
  owner : d.owner.signed ∧ d.escrow.before.owner = d.owner.key
  escrow : d.escrow.writable ∧ IsRecord d.escrow.old d.pid VoteEscrow.size GOV_ESCROW_MAGIC ∧
    d.escrow.before.realm = d.realm.key
  over : d.escrow.before.unlockSlot ≤ d.c.slot
  enough : d.amount ≤ d.escrow.before.amount
  token : d.tokenProgram.key = splTokenProgId

/-- 3. An unlock that succeeds: exactly the amount leaves the vault, arrives in the token account that the owner named,
also if that account belongs to somebody else, and is taken off the escrow. Nothing else changes, and the only call is
one transfer by SPL Token. -/
def UnlockCoins.Effect : Prop := ∀ d : UnlockCoins, d.ok →
  d.Allowed ∧ Transferred d.c d.committed d.mint.key d.vault.key d.coins.key d.authority.key d.amount ∧
  d.escrow.after = { d.escrow.before with amount := d.escrow.before.amount - d.amount } ∧
  d.escrow.OnlyDataChanges ∧ d.OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] ∧ OneTransfer d.calls

/-- 4. When the lock is over, the owner can always take out any part of what the escrow holds. Nobody else has to
agree, and no state of a proposal or of the realm can prevent it. The realm holds the bump of the vault authority since
it was opened (`OpenRealm.Effect`). `SplTransferFacts` is what SPL Token asks for. It includes that the vault and the
owner's token account are not frozen: `InitGovRealm` refuses a mint with a freeze authority. -/
def UnlockCoins.Works : Prop := ∀ d : UnlockCoins, d.Allowed → d.coins.writable → d.vault.writable →
  CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key d.realm.before.escAuthBump →
  d.authority.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
  SplTransferFacts d.vault.old d.mint.old d.coins.old d.mint.key d.authority.key d.amount
    (byteArrayRead d.mint.old.data 44) → d.ok

def LockPromises : Prop := LockCoins.Effect ∧ LockCoins.Works ∧ UnlockCoins.Effect ∧ UnlockCoins.Works

/-- A lock and an unlock that happen exist. -/
def LockPromisesNV : Prop := (∃ d : LockCoins, d.ok) ∧ ∃ d : UnlockCoins, d.ok

end Percolator.Governance.Audit
