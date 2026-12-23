import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslPdaCanonical
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import Percolator.Governance.Impl.Layout

/-!
# Open a realm (Op 0)

A realm says which coin votes, for how long, and in which one vault the locked coins lie. The vault belongs to an
address that only this program can sign for.
-/
set_option autoImplicit false

namespace Percolator.GovernanceModule
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.DslPdaExt

accounts OpenRealm := realm, mint, vault, authority

namespace OpenRealm

/-- The owner of the vault's coins is at the one address that belongs to the realm. -/
@[inline] def vaultAuthority : PdaCheck (Fin count) where
  tag := TAG_GOV_ESCROW
  seed1 := .account realm
  account := authority
  err := GErr.pdaMismatch

/-- A mint of SPL Token whose accounts nobody can freeze. -/
@[inline] def mintOk : Query (Fin count) 9 Unit := do
  requireKeyEqConst (.owner mint) splTokenProgId GErr.mintMismatch
  Query.check ((← Query.byte mint 45) == 1) GErr.mintMismatch
  Query.check ((← Query.tag mint 46) == 0) GErr.mintMismatch

/-- A token account of this mint that belongs to `authority`. No delegate can spend from it, nobody can close it, and
it is not wrapped SOL. -/
@[inline] def vaultOk : Query (Fin count) 9 Unit := do
  Query.check (← Query.same (.field vault 0) (.account mint)) GErr.vaultMismatch
  Query.check (← Query.same (.field vault 32) (.account authority)) GErr.vaultMismatch
  Query.check ((← Query.tag vault 72) == 0) GErr.vaultMismatch
  Query.check ((← Query.byte vault 108) == 1) GErr.vaultMismatch
  Query.check ((← Query.tag vault 109) == 0) GErr.vaultMismatch
  Query.check ((← Query.tag vault 129) == 0) GErr.vaultMismatch

structure Terms where
  mint   : Pubkey
  vault  : Pubkey
  period : UInt64

/-- The first eight bytes of a realm: the magic number, version 1, and the bump of the vault authority. -/
@[inline] def headWord (bump : UInt8) : UInt64 :=
  GOV_REALM_MAGIC.toUInt64 ||| (1 : UInt64) <<< 32 ||| bump.toUInt64 <<< 40

/-- Op 0. Data: `[0, votingPeriodSlots : u64]`. The realm is an unused account of this program that signs. -/
@[inline] def handler (signer : PdaSigner (Fin count)) (_now : UInt64) : Handler 1 (Fin count) 9 Terms Unit where
  targets := fun _ => realm
  specs := [(realm, {
      writable := true
      signer := true
      owner := .program
      minSize := GovRealm.size
      exactSize := some GovRealm.size
      tag := some (GovRealm.magicOff, 0)
      errTag := Err.accountAlreadyInitialized }),
    (mint, { minSize := 82, exactSize := some 82, errSize := GErr.mintMismatch }),
    (vault, { owner := .ownerOf mint, minSize := 165, exactSize := some 165, errSize := GErr.vaultMismatch })]
  errAlias := GErr.aliased
  read := do
    mintOk
    vaultOk
    let period ← Query.arg 1
    Query.check (period > 0) GErr.badParams
    return ⟨← readKey mint, ← readKey vault, period⟩
  compute := fun _ _ => Pure.pure ()
  fields := fun _ v _ _ =>
    Writes.put GovRealm.magicOff (headWord signer.bump) <|
    putPubkey GovRealm.mintOff v.mint <|
    Writes.put GovRealm.votingPeriodSlotsOff v.period <|
    Writes.put GovRealm.nextProposalIdOff 0 <|
    putPubkey GovRealm.escrowVaultOff v.vault Writes.nil
  event := fun v _ _ => ⟨0, v.period, 0, 0, 0⟩

end OpenRealm
end Percolator.GovernanceModule
