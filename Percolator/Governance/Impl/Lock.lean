import Percolator.Governance.Impl.Layout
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

structure Lock where
  amount   : UInt64
  decimals : UInt8
  realm    : Pubkey
  voter    : Pubkey
  isNew    : Bool
  held     : UInt64
  until_   : UInt64

/-- Accounts: 0 realm, 1 escrow, 2 voter, 3 the voter's coins, 4 mint, 5 vault, 6 token program. -/
def lockTransfer : SplTransferCall (Fin 7) Lock UInt64 where
  tokProg := 6
  src := 3
  mint := 4
  dst := 5
  auth := .signer 2
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

/-- Op 1. Data: `[1, amount : u64]`. The voter pays `amount` coins into the vault, and the escrow counts them. An
    unused escrow account signs once and then belongs to this voter and realm. The lock does not change. -/
@[inline] def lockHandler (_now : UInt64) : Handler 1 (Fin 7) 9 Lock UInt64 where
  targets := fun _ => 1
  specs := [(0, realmSpec), (1, escrowSpec), (2, { signer := true }), (4, { minSize := 82 })]
  errAlias := GErr.aliased
  read := do
    let amount ← amountOf 0 4 5
    let magic ← Query.tag 1 VoteEscrow.magicOff
    Query.branch (magic == 0)
      (do Query.check (← Query.signer 1) Err.missingRequiredSignature)
      (do
        Query.check (magic == GOV_ESCROW_MAGIC) GErr.badMagic
        Query.check (← Query.same (.field 1 VoteEscrow.realmOff) (.account 0)) GErr.realmMismatch
        Query.check (← Query.same (.field 1 VoteEscrow.ownerOff) (.account 2)) GErr.notOwner)
    return ⟨amount, ← Query.byte 4 44, ← readKey 0, ← readKey 2, magic == 0, ← Query.word 1 VoteEscrow.amountOff,
      ← Query.word 1 VoteEscrow.unlockSlotOff⟩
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

structure Unlock where
  amount   : UInt64
  decimals : UInt8
  bump     : UInt8
  held     : UInt64
  until_   : UInt64

/-- Accounts: 0 realm, 1 escrow, 2 owner, 3 where the coins go, 4 mint, 5 vault, 6 vault authority, 7 token program.
    The program signs for the vault authority. -/
def unlockTransfer : SplTransferCall (Fin 8) Unlock UInt64 where
  tokProg := 7
  src := 5
  mint := 4
  dst := 3
  auth := .pda 6 TAG_GOV_ESCROW 0 (fun v => v.bump)
  amount := fun v _ => v.amount
  decimals := fun v => v.decimals
  programs := .classic

/-- Op 2. Data: `[2, amount : u64]`. Once the lock is over, the owner of the escrow takes `amount` of its coins out
    of the vault, to any token account that they name. -/
@[inline] def unlockHandler (_now : UInt64) : Handler 1 (Fin 8) 9 Unlock UInt64 where
  targets := fun _ => 1
  specs := [(0, realmSpec), (1, { escrowSpec with
    tag := some (VoteEscrow.magicOff, GOV_ESCROW_MAGIC)
    errTag := GErr.badMagic }), (2, { signer := true }), (4, { minSize := 82 })]
  errAlias := GErr.aliased
  read := do
    let amount ← amountOf 0 4 5
    Query.check (← Query.same (.field 1 VoteEscrow.realmOff) (.account 0)) GErr.realmMismatch
    Query.check (← Query.same (.field 1 VoteEscrow.ownerOff) (.account 2)) GErr.notOwner
    return ⟨amount, ← Query.byte 4 44, ← Query.byte 0 GovRealm.escAuthBumpOff, ← Query.word 1 VoteEscrow.amountOff,
      ← Query.word 1 VoteEscrow.unlockSlotOff⟩
  compute := fun v slot => do
    Scalar.require (v.until_ ≤ slot) GErr.stillLocked
    Scalar.require (v.amount ≤ v.held) GErr.insufficient
    return v.held - v.amount
  fields := fun _ _ _ left => Writes.put VoteEscrow.amountOff left Writes.nil
  event := fun v _ left => ⟨2, v.amount, left, 0, 0⟩
  after := fun v _ left p => unlockTransfer.run v left p

end Percolator.GovernanceModule
