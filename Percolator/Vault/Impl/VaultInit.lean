import Percolator.Vault.Impl.VaultSetMatcher
import Percolator.Vault.Impl.VaultGuardsDsl
import LeanSVM.Verify.SignedHandlerForm

/-!
# Percolator.Vault.Impl.VaultInit

Op 0 creates a vault in a new account, which signs. Core opens a portfolio, in a new account that signs too, for the
vault's authority, the canonical address of `"pvlt"` and the vault. Accounts: vault, DEX, portfolio, authority, fee token account, Core, matcher
program, oracle adapter program. The creator picks the adapter program as they pick Core, and the vault keeps both for
good: a depositor has to look at both. Instruction: `[0, _, markets:u8, _, lockup:u64, cap:u64, minDeposit:u64, market:u64 …, delay:u64]`.

The bump that the address check finds is stored in the vault, and the call to Core is signed with it. Nothing
dispatches to this file.
-/
set_option autoImplicit false

namespace Percolator.PercolatorVault.Queue

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.PercolatorVault

/-- What Op 0 writes into the new vault. -/
structure InitView where
  core : Pubkey
  dex : Pubkey
  portfolio : Pubkey
  feeToken : Pubkey
  matcher : Pubkey
  count : UInt64
  lockup : UInt64
  cap : UInt64
  minDeposit : UInt64
  delay : UInt64
  oracle : Pubkey
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64

/-- Market `j` of the instruction, or 0 when the vault has at most `j` markets. -/
@[inline] def marketArg (count j : UInt64) : Query (Fin 8) 36 UInt64 :=
  branch (j < count) (argAt (28 + 8 * j)) (Pure.pure 0)

/-- The token program the vault takes: the classic one. Token-2022 is refused when the vault is made, and the later
operations rely on it: they add no check of their own. -/
@[inline] def classicTokenOwner {ι : Type} {l : Nat} (i : ι) : Query ι l Unit where
  run p := do
    let classic ← LeanSVM.Token2022.keyIsSplToken (AccountView.ownerPtr (p.slot i))
    SolanaM.require classic VErr.feeTokBad
  eval x := if decide ((x.acct i).owner = splTokenProgId) then .ok () else .error VErr.feeTokBad
  bounded _ := True
  valid {x p s} h _ := by
    have hk := h.key (.owner i) trivial
    dsimp only [Key.ptr, Key.get] at hk
    simp only [Bind.bind, SolanaM.bind, SolanaM.require, result]
    rw [(LeanSVM.Verify.Token2022Specs.keyIsSplToken_spec ..).mpr ⟨rfl, rfl⟩]
    dsimp only
    rw [hk]
    split
    all_goals rfl

/-- The fee account is an empty token account of the DEX's quote mint that only the authority controls. -/
@[inline] def cleanFeeAccount : Query (Fin 8) 36 Unit := do
  classicTokenOwner 4
  exactSize 4 165
  let state ← byte 4 108
  let amount ← word 4 64
  check (state == 1 && amount == 0) VErr.feeTokBad
  check (← same (.field 4 0) (.field 1 DexOff.quoteMint)) PErr.mintMismatch
  check (← same (.field 4 32) (.account 3)) VErr.feeTokBad
  let delegate ← tag 4 72
  let closeAuthority ← tag 4 128
  check (delegate == 0 && closeAuthority == 0) VErr.feeTokBad
  check (!(← same (.account 4) (.field 1 DexOff.vaultPda))) PErr.aliasedAccounts

/-- The vault's account is new, the parameters are within their bounds, and the DEX and the fee account fit them. -/
def initRead : Query (Fin 8) 36 InitView := do
  exactSize 0 PvOff.fullSize
  check ((← tag 0 PvOff.magic) == 0) Err.accountAlreadyInitialized
  let count := (← argByteAt 2).toUInt64
  check (1 <= count && count <= MAX_LEGS && 36 + 8 * count <= (← ixLen)) PErr.invalidParams
  let lockup ← arg 4
  let cap ← arg 12
  let minDeposit ← arg 20
  let delay ← argAt (28 + 8 * count)
  check (lockup <= MAX_PV_LOCKUP && delay <= MAX_PV_WITHDRAW_DELAY && MIN_FIRST_PV_DEPOSIT <= minDeposit &&
    (cap == 0 || minDeposit <= cap)) PErr.invalidParams
  check (!(← same (.account 6) (.account 5))) VErr.matcherNotAllowed
  cleanFeeAccount
  let core ← DslPubkeyQuery.readKey 5
  let dex ← DslPubkeyQuery.readKey 1
  let portfolio ← DslPubkeyQuery.readKey 2
  let feeToken ← DslPubkeyQuery.readKey 4
  let matcher ← DslPubkeyQuery.readKey 6
  let oracle ← DslPubkeyQuery.readKey 7
  let m0 ← arg 28
  let m1 ← marketArg count 1
  let m2 ← marketArg count 2
  let m3 ← marketArg count 3
  let m4 ← marketArg count 4
  let m5 ← marketArg count 5
  let m6 ← marketArg count 6
  let m7 ← marketArg count 7
  return ⟨core, dex, portfolio, feeToken, matcher, count, lockup, cap, minDeposit, delay,
    oracle, m0, m1, m2, m3, m4, m5, m6, m7⟩

/-- All 44 words of the record. -/
@[inline] def initFields (bump : UInt8) (v : InitView) : LeanSVM.Writes :=
  Writes.nil
    |>.put PvOff.magic (MAGIC_PVAULT.toUInt64 ||| (bump.toUInt64 <<< 32) ||| (v.count <<< 40))
    |>.put 8 v.core.w0 |>.put 16 v.core.w1 |>.put 24 v.core.w2 |>.put 32 v.core.w3
    |>.put 40 v.dex.w0 |>.put 48 v.dex.w1 |>.put 56 v.dex.w2 |>.put 64 v.dex.w3
    |>.put 72 v.portfolio.w0 |>.put 80 v.portfolio.w1 |>.put 88 v.portfolio.w2 |>.put 96 v.portfolio.w3
    |>.put 104 v.feeToken.w0 |>.put 112 v.feeToken.w1 |>.put 120 v.feeToken.w2 |>.put 128 v.feeToken.w3
    |>.put PvOff.lockupSlots v.lockup
    |>.put PvOff.depositCap v.cap
    |>.put PvOff.totalShares 0
    |>.put PvOff.minDeposit v.minDeposit
    |>.put 168 v.matcher.w0 |>.put 176 v.matcher.w1 |>.put 184 v.matcher.w2 |>.put 192 v.matcher.w3
    |>.put 200 v.m0 |>.put 208 v.m1 |>.put 216 v.m2 |>.put 224 v.m3
    |>.put 232 v.m4 |>.put 240 v.m5 |>.put 248 v.m6 |>.put 256 v.m7
    |>.put PvOff.withdrawDelaySlots v.delay
    |>.put PvOff.totalDeposited 0
    |>.put PvOff.totalTakeoverFees 0
    |>.put PvOff.totalTakeoverCount 0
    |>.put PvOff.totalPendingShares 0
    |>.put PvOff.ammExitEpoch 0
    |>.put PvOff.armedPendingShares 0
    |>.put 320 v.oracle.w0 |>.put 328 v.oracle.w1 |>.put 336 v.oracle.w2 |>.put 344 v.oracle.w3

/-- `bump` is the authority's bump, as its address check found it. -/
def initVault (bump : UInt8) (_now : UInt64) : VerifiedHandlerN 1 (Fin 8) 36 InitView Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, signer := true, owner := .program, minSize := PvOff.fullSize }),
    (1, { writable := true, owner := .account 5, minSize := DexOff.size, exactSize := some DexOff.size,
          tag := some (DexOff.magic, MAGIC_DEX), errTag := PErr.invalidMagic }),
    (2, { writable := true, signer := true })]
  errAlias := PErr.aliasedAccounts
  read := initRead
  compute := fun _ _ => Pure.pure ()
  fields := fun _ v _ _ => initFields bump v
  event := fun v slot _ => ⟨0, slot, v.count, v.minDeposit, v.lockup⟩

/-- The vault's authority, at the one address of its seeds. -/
def initAuthority : PdaCheck (Fin 8) where
  tag     := TAG_PV_AUTH
  seed1   := .account 0
  account := 3

/-- Core's Op 5: open the portfolio of the vault's authority on the DEX. The portfolio signs the transaction and the
authority signs the call. -/
def openCall : BoundCpiSpecExt (Fin 8) InitView Unit :=
  .unsigned (.key (.account 5)) 5 256 16
    (fun _ _ _ => IxBytes.u8 5 IxBytes.nil)
    (fun _ _ _ => BoundEntries.cons 1 true false
      (BoundEntries.cons 2 true true (BoundEntries.cons 3 false true BoundEntries.nil)))

def initVaultEntry (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntryWith initAuthority (fun signer now => initVault signer.bump now) openCall
    (dupErr := PErr.aliasedAccounts) (input := input))

#eval show Lean.Elab.Command.CommandElabM Unit from do
  match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) ``initVaultEntry with
  | .ok res => IO.println s!"[STRICT-CERT OK] initVaultEntry: insns={res.insnCount}"
  | .error err => throwError "initVaultEntry does not certify: {err}"

end Percolator.PercolatorVault.Queue
