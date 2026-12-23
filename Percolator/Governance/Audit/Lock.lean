import Percolator.Governance.Audit.Vocabulary
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.TransactionHandlerTransfer

/-!
# Ops 1 and 2: LockVoteCoins and UnlockVoteCoins

A voter pays coins into the one vault of the realm. The escrow account says how many of the coins in the vault are
this voter's, and until when they are locked. Data of both: the op, then the amount (8 bytes).
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- 1. A lock that succeeds: exactly the amount leaves the voter's token account, arrives in the vault that the realm
    names, and is added to the voter's escrow. The voter signed, and could spend from that token account. Nobody can
    lock into the escrow of somebody else. Coins that are added to an escrow that has voted are locked as long as the
    older ones, until the same slot. Coins in a new escrow are not locked until they vote. An amount of 0 is refused.
    Nothing else changes. -/
def LockCountsEveryCoin : Prop := ∀ pid signers data c c' realm escrow voter coins mint vault tokenProgram,
  Did pid 1 [realm, escrow, voter, coins, mint, vault, tokenProgram] signers data c c' →
  let amount := byteArrayReadU64 data 1
  let old := escrowAt c escrow
  let new := escrowAt c' escrow
  9 ≤ data.size ∧ 0 < amount ∧ voter ∈ signers ∧
  IsRealm pid c realm ∧ mint = (realmAt c realm).mint ∧ vault = (realmAt c realm).escrowVault ∧
  tokenProgram = splTokenProgId ∧ Transferred c c' mint coins vault voter amount ∧
  IsEscrow pid c' escrow ∧ new.realm = realm ∧ new.owner = voter ∧
  (if old.magic = 0 then escrow ∈ signers ∧ new.amount = amount ∧ new.unlockSlot = 0
   else IsEscrow pid c escrow ∧ old.realm = realm ∧ old.owner = voter ∧ new.unlockSlot = old.unlockSlot ∧
     new.amount.toNat = old.amount.toNat + amount.toNat) ∧
  OnlyData c c' escrow ∧ OnlyChanges c c' [escrow, coins, vault]

/-- 2. An unlock that succeeds: the owner of the escrow signed, and its lock was over: the current slot is the unlock
    slot or a later one. Exactly the amount leaves the vault, arrives in the token account that the owner named, also
    if that account belongs to somebody else, and is taken off the escrow, which held that much. It can be a part of
    what the escrow holds. An amount of 0 is refused. Nothing else changes. -/
def UnlockPaysTheOwner : Prop := ∀ pid signers data c c' realm escrow owner coins mint vault authority tokenProgram,
  Did pid 2 [realm, escrow, owner, coins, mint, vault, authority, tokenProgram] signers data c c' →
  let amount := byteArrayReadU64 data 1
  let old := escrowAt c escrow
  9 ≤ data.size ∧ 0 < amount ∧ owner ∈ signers ∧
  IsRealm pid c realm ∧ mint = (realmAt c realm).mint ∧ vault = (realmAt c realm).escrowVault ∧
  tokenProgram = splTokenProgId ∧ Transferred c c' mint vault coins authority amount ∧
  IsEscrow pid c escrow ∧ old.realm = realm ∧ old.owner = owner ∧ old.unlockSlot ≤ c.slot ∧ amount ≤ old.amount ∧
  escrowAt c' escrow = { old with amount := old.amount - amount } ∧
  OnlyData c c' escrow ∧ OnlyChanges c c' [escrow, coins, vault]

/-- A usual call of Op 1 or 2, with an amount. -/
structure Usual (c : Chain) (op : UInt8) (accounts written signers : List Pubkey) (metas : List TxAccMeta)
    (data : ByteArray) : Prop extends UsualCall c op accounts written signers metas data where
  amount : 9 ≤ data.size ∧ 0 < byteArrayReadU64 data 1

/-- 3. A voter can always lock coins that they own: into their escrow, or into a new escrow account that signs too.
    What SPL Token asks for is in `SplTransferFacts`. -/
def LockWorks : Prop := ∀ pid signers metas data c realm escrow voter coins mint vault,
  let accounts := [realm, escrow, voter, coins, mint, vault, splTokenProgId]
  let amount := byteArrayReadU64 data 1
  let old := escrowAt c escrow
  Usual c 1 accounts [escrow, coins, vault] signers metas data → voter ∈ signers →
  IsRealm pid c realm → mint = (realmAt c realm).mint → vault = (realmAt c realm).escrowVault →
  (c.acctOrEmpty escrow).lamports ≠ 0 → (c.acctOrEmpty escrow).owner = pid →
  (c.acctOrEmpty escrow).data.size = VoteEscrow.size.toNat →
  (if old.magic = 0 then escrow ∈ signers
   else old.magic = GOV_ESCROW_MAGIC ∧ old.realm = realm ∧ old.owner = voter ∧
     old.amount.toNat + amount.toNat < 2 ^ 64) →
  ConstructiveChainAuto.SplTransferFacts (c.acctOrEmpty coins) (c.acctOrEmpty mint) (c.acctOrEmpty vault) mint voter
    amount (byteArrayRead (c.acctOrEmpty mint).data 44) →
  Accepted pid 1 signers metas data c

/-- 4. When the lock is over, the owner can always take out any part of what the escrow holds. Nobody else has to
    agree, and no state of a proposal or of the realm can prevent it. `SplTransferFacts` is what SPL Token asks for. It
    includes that the vault and the owner's token account are not frozen: if the mint has a freeze authority, that key
    can stop an unlock. `InitGovRealm` refuses such a mint. `authority` is the address that this program signs for. -/
def UnlockWorks : Prop := ∀ pid signers metas data c realm escrow owner coins mint vault authority,
  let accounts := [realm, escrow, owner, coins, mint, vault, authority, splTokenProgId]
  let amount := byteArrayReadU64 data 1
  let old := escrowAt c escrow
  Usual c 2 accounts [escrow, coins, vault] signers metas data → owner ∈ signers →
  IsRealm pid c realm → mint = (realmAt c realm).mint → vault = (realmAt c realm).escrowVault →
  IsEscrow pid c escrow → old.realm = realm → old.owner = owner → old.unlockSlot ≤ c.slot → amount ≤ old.amount →
  pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm (realmAt c realm).escAuthBump) (pubkeyToBytes pid) =
    pubkeyToBytes authority → ConcreteIsOffCurvePda authority →
  ConstructiveChainAuto.SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty coins) mint
    authority amount (byteArrayRead (c.acctOrEmpty mint).data 44) →
  Accepted pid 2 signers metas data c

/-- 5. A lock or an unlock makes exactly one call of another program: a transfer by SPL Token, never a mint or a burn. -/
def LockCallsOnlyToken : Prop := ∀ pid isOffCurve isProgPda signers metas data calls c c',
  EntryStep (governance pid isOffCurve isProgPda) c (.ours metas signers data calls) c' →
  (byteArrayRead data 0 = 1 ∨ byteArrayRead data 0 = 2) →
  ∃ call amount decimals, calls = [call] ∧ call.programIs splTokenProgId ∧
    call.data = CallRecord.transferCheckedData amount decimals

def LockPromises : Prop :=
  LockCountsEveryCoin ∧ UnlockPaysTheOwner ∧ LockWorks ∧ UnlockWorks ∧ LockCallsOnlyToken

/-- One lock and one unlock that happen. -/
def LockPromisesNV : Prop := ∃ pid lock unlock voter data data' c d c' d',
  Did pid 1 lock [voter] data c c' ∧ Did pid 2 unlock [voter] data' d d'

end Percolator.Governance.Audit
