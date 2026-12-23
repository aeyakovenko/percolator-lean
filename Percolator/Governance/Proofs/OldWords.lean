import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.Transaction
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.PromiseWords
import LeanSVM.Verify.TokenWords
import Percolator.GovernanceModule

/-!
# Lock and unlock, in the words of the older proofs

The promises are in `Governance/Audit/Lock.lean`. They are proved from the sentences here, and so are the promises
about all opcodes that still speak of `runGov`.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- Governance on chain: anyone may sign, except for addresses only Governance can sign for. -/
def governance (pid : Pubkey) (isOffCurve : IsOffCurvePda) (isProgPda : Pubkey → Prop) : Deployment :=
  .anyone pid dispatch isOffCurve isProgPda

/-- One instruction of Governance that succeeds: opcode and accounts, who signed, the data, the chain before and
    after. More accounts than these may follow. -/
structure Did (pid : Pubkey) (op : UInt8) (accounts : List Pubkey) (signers : List Pubkey) (data : ByteArray)
    (c c' : Chain) : Prop where
  step : ∃ isOffCurve isProgPda metas calls,
    EntryStep (governance pid isOffCurve isProgPda) c (.ours metas signers data calls) c' ∧
    (metas.take accounts.length).map (·.key) = accounts
  opcode : 0 < data.size ∧ byteArrayRead data 0 = op

def realmAt (c : Chain) (k : Pubkey) : GovRealm := GovRealm.readBytes (c.acctOrEmpty k).data
def proposalAt (c : Chain) (k : Pubkey) : GovProposal := GovProposal.readBytes (c.acctOrEmpty k).data
def escrowAt (c : Chain) (k : Pubkey) : VoteEscrow := VoteEscrow.readBytes (c.acctOrEmpty k).data

/-- `k` holds a realm of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsRealm (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = GovRealm.size.toNat ∧
  (realmAt c k).magic = GOV_REALM_MAGIC

/-- `k` holds an escrow of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsEscrow (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = VoteEscrow.size.toNat ∧
  (escrowAt c k).magic = GOV_ESCROW_MAGIC

/-- `k` holds a proposal of this program. It has lamports, so Solana does not remove it when the transaction ends. -/
def IsProposal (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).lamports ≠ 0 ∧ (c.acctOrEmpty k).owner = pid ∧
  (c.acctOrEmpty k).data.size = GovProposal.size.toNat ∧ (proposalAt c k).magic = GOV_PROP_MAGIC

/-- Apart from these accounts, everything is as before. -/
def OnlyChanges (c c' : Chain) (changed : List Pubkey) : Prop :=
  ∀ k, k ∉ changed → c'.acctOrEmpty k = c.acctOrEmpty k

/-- Of this account only the data changes, not its size. -/
def OnlyData (c c' : Chain) (k : Pubkey) : Prop :=
  c'.acctOrEmpty k = { c.acctOrEmpty k with data := (c'.acctOrEmpty k).data } ∧
  (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size

/-- A usual call of an opcode with these accounts: no account twice, the first data byte, and the size limits of
    Solana. The accounts in `written` are passed writable. -/
structure UsualCall (c : Chain) (op : UInt8) (accounts written signers : List Pubkey) (metas : List TxAccMeta)
    (data : ByteArray) : Prop where
  bounds : AgaveTxBounds c metas signers data
  names : metas.map (·.key) = accounts
  distinct : accounts.Nodup
  writable : ∀ k ∈ written, metaIsWritable metas k = true
  opcode : byteArrayRead data 0 = op

/-- Every call of the opcode with these inputs succeeds, whatever the called programs do that Solana allows. -/
def Accepted (pid : Pubkey) (op : UInt8) (signers : List Pubkey) (metas : List TxAccMeta) (data : ByteArray)
    (c : Chain) : Prop :=
  ∀ d : Attempt dispatch op 0, d.c = c → d.pid = pid → d.sg = signers → d.metas = metas → d.ix = data → d.ok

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
  (c.acctOrEmpty voter).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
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
  (c.acctOrEmpty authority).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
  IsRealm pid c realm → mint = (realmAt c realm).mint → vault = (realmAt c realm).escrowVault →
  IsEscrow pid c escrow → old.realm = realm → old.owner = owner → old.unlockSlot ≤ c.slot → amount ≤ old.amount →
  pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm (realmAt c realm).escAuthBump) (pubkeyToBytes pid) =
    pubkeyToBytes authority → ConcreteIsOffCurvePda authority →
  ConstructiveChainAuto.SplTransferFacts (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty coins) mint
    authority amount (byteArrayRead (c.acctOrEmpty mint).data 44) →
  Accepted pid 2 signers metas data c

/-- 5. A lock or an unlock makes exactly one call of another program: a transfer by SPL Token, never a mint or
    a burn. -/
def LockCallsOnlyToken : Prop := ∀ pid isOffCurve isProgPda signers metas data calls c c',
  EntryStep (governance pid isOffCurve isProgPda) c (.ours metas signers data calls) c' →
  (byteArrayRead data 0 = 1 ∨ byteArrayRead data 0 = 2) →
  ∃ call amount decimals, calls = [call] ∧ call.programIs splTokenProgId ∧
    call.data = CallRecord.transferCheckedData amount decimals

end Percolator.Governance.Proofs
