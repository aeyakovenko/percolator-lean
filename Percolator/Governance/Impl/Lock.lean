import Percolator.Governance.Impl.Layout
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.TransactionHandlerTransfer
import LeanSVM.Verify.DslPubkeyQuery

/-!
# Lock and unlock vote coins (Ops 1 and 2)

A voter's coins lie in the one vault that the realm names. The escrow says how many of them are this voter's and
until when they are locked. `CreateProposal` and `CastVote` do not touch the vault.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslPubkeyQuery

/-- A realm of this program. -/
@[inline] def realmSpec {ι : Type} : AccountSpec ι where
  owner := .program
  minSize := GovRealm.size
  exactSize := some GovRealm.size
  tag := some (GovRealm.magicOff, GOV_REALM_MAGIC)
  errTag := GErr.badMagic

/-- A writable account of this program with the size of an escrow, used or new. -/
@[inline] def escrowSpec {ι : Type} : AccountSpec ι where
  writable := true
  owner := .program
  minSize := VoteEscrow.size
  exactSize := some VoteEscrow.size

/-- Mint and vault are the ones that the realm names, and the instruction asks for more than zero coins. -/
@[inline] def amountOf {n : Nat} (realm mint vault : Fin n) : Query (Fin n) 9 UInt64 := do
  Query.check (← Query.same (.field realm GovRealm.mintOff) (.account mint)) GErr.mintMismatch
  Query.check (← Query.same (.field realm GovRealm.escrowVaultOff) (.account vault)) GErr.vaultMismatch
  let amount ← Query.arg 1
  Query.check (amount > 0) GErr.badParams
  return amount

/-! ### Op 1 `LockVoteCoins` -/

-- `coins` is the voter's token account.
accounts LockCoins := realm, escrow, voter, coins, mint, vault, tokenProgram

structure Lock where
  amount   : UInt64
  decimals : UInt8
  realm    : Pubkey
  voter    : Pubkey
  isNew    : Bool
  held     : UInt64
  until_   : UInt64

open LockCoins in
/-- The voter pays into the vault. -/
def lockTransfer : SplTransferCall (Fin count) Lock UInt64 where
  tokProg := tokenProgram
  src := coins
  mint := mint
  dst := vault
  auth := .signer voter
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open LockCoins in
/-- Op 1. Data: `[1, amount : u64]`. The voter pays `amount` coins into the vault, and the escrow counts them. An
    unused escrow account signs once and then belongs to this voter and realm. The lock does not change. -/
@[inline] def lockHandler (_now : UInt64) : Handler 1 (Fin count) 9 Lock UInt64 where
  targets := fun _ => escrow
  specs := [(realm, realmSpec), (escrow, escrowSpec), (voter, { signer := true }), (mint, { minSize := 82 })]
  errAlias := GErr.aliased
  read := do
    let amount ← amountOf realm mint vault
    let magic ← Query.tag escrow VoteEscrow.magicOff
    Query.branch (magic == 0)
      (do Query.check (← Query.signer escrow) Err.missingRequiredSignature)
      (do
        Query.check (magic == GOV_ESCROW_MAGIC) GErr.badMagic
        Query.check (← Query.same (.field escrow VoteEscrow.realmOff) (.account realm)) GErr.realmMismatch
        Query.check (← Query.same (.field escrow VoteEscrow.ownerOff) (.account voter)) GErr.notOwner)
    return ⟨amount, ← Query.byte mint 44, ← readKey realm, ← readKey voter, magic == 0,
      ← Query.word escrow VoteEscrow.amountOff,
      ← Query.word escrow VoteEscrow.unlockSlotOff⟩
  compute := fun v _ => Scalar.add (if v.isNew then 0 else v.held) v.amount
  fields := fun _ v _ total =>
    Writes.put VoteEscrow.magicOff GOV_ESCROW_MAGIC.toUInt64 <|
    putPubkey VoteEscrow.realmOff v.realm <|
    putPubkey VoteEscrow.ownerOff v.voter <|
    Writes.put VoteEscrow.amountOff total <|
    Writes.put VoteEscrow.unlockSlotOff (if v.isNew then 0 else v.until_) Writes.nil
  event := fun v _ total => ⟨1, v.amount, total, 0, 0⟩
  after := fun v _ total p => lockTransfer.run v total p

/-! ### Op 2 `UnlockVoteCoins` -/

-- `coins` is where the coins go: any token account that the owner names.
accounts UnlockCoins := realm, escrow, owner, coins, mint, vault, authority, tokenProgram

structure Unlock where
  amount   : UInt64
  decimals : UInt8
  bump     : UInt8
  held     : UInt64
  until_   : UInt64

open UnlockCoins in
/-- The vault pays. The program signs for the vault authority. -/
def unlockTransfer : SplTransferCall (Fin count) Unlock UInt64 where
  tokProg := tokenProgram
  src := vault
  mint := mint
  dst := coins
  auth := .pda authority TAG_GOV_ESCROW realm (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

open UnlockCoins in
/-- Op 2. Data: `[2, amount : u64]`. Once the lock is over, the owner of the escrow takes `amount` of its coins out
    of the vault, to any token account that they name. -/
@[inline] def unlockHandler (_now : UInt64) : Handler 1 (Fin count) 9 Unlock UInt64 where
  targets := fun _ => escrow
  specs := [(realm, realmSpec), (escrow, { escrowSpec with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC)
    errTag := GErr.badMagic }), (owner, { signer := true }), (mint, { minSize := 82 })]
  errAlias := GErr.aliased
  read := do
    let amount ← amountOf realm mint vault
    Query.check (← Query.same (.field escrow VoteEscrow.realmOff) (.account realm)) GErr.realmMismatch
    Query.check (← Query.same (.field escrow VoteEscrow.ownerOff) (.account owner)) GErr.notOwner
    return ⟨amount, ← Query.byte mint 44, ← Query.byte realm GovRealm.escAuthBumpOff,
      ← Query.word escrow VoteEscrow.amountOff,
      ← Query.word escrow VoteEscrow.unlockSlotOff⟩
  compute := fun v slot => do
    Scalar.require (v.until_ ≤ slot) GErr.stillLocked
    Scalar.require (v.amount ≤ v.held) GErr.insufficient
    return v.held - v.amount
  fields := fun _ _ _ left => Writes.put VoteEscrow.amountOff left Writes.nil
  event := fun v _ left => ⟨2, v.amount, left, 0, 0⟩
  after := fun v _ left p => unlockTransfer.run v left p

end Percolator.GovernanceModule
