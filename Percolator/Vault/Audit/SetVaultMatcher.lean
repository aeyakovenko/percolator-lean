import Percolator.Vault.Audit.Requests
import LeanSVM.Verify.TransactionHandlerCall

/-!
# Percolator.Vault.Audit.SetVaultMatcher

Op 1 names the vault's AMM context, once. The holder of the vault account's key does it. Core binds the context to the
vault's portfolio, and no instruction of the vault changes or removes that. The context prices every trade against the
vault. Core puts no price bound of its own on a matcher fill beyond the taker's limit, so a depositor trusts the matcher
program completely.

Not promised: what the matcher program's own admin can change inside the context. Our own OracleAmm has no admin and
changes no parameter and no pause after creation. Quotes update its counters and average, and the portfolio's owner (the
vault authority) can start or cancel the exit cooldown, after which only fills that reduce inventory remain.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.SetVaultMatcher

open LeanSVM LeanSVM.Math LeanSVM.Verify
open Percolator.PercolatorVault.V3 (entry)
open Percolator.Core
open Percolator.Vault.Audit.Requests
open LeanSVM.Verify.DslPdaExt

/-- The AMM context, the fields the vault reads. -/
svm_struct Amm unmarked where
  | magic          : u32    @ 0
  | status         : u32    @ 4
  | lpPfl          : pubkey @ 80
  | dex            : pubkey @ 112
  | baseSpreadBps  : u64    @ 144
  | paused         : u8     @ 168
  | allowedCount   : u8     @ 169
  | crossBetaBps   : u16    @ 170
  | toxicMaxBps    : u16    @ 172
  | basisBps       : u16    @ 174
  | confMultBps    : u64    @ 248
  | maxUtilBps     : u64    @ 256
  | percolatorProg : pubkey @ 272
  | cooldownSlots  : u64    @ 304

def ammMagic : UInt32 := 0x5445524D

/-- The vault's authority: the program's address for `"pvlt"`, the vault and the bump in its record. -/
def Authority (pid vault : Pubkey) (bump : UInt8) (authority : Pubkey) : Prop :=
  IsProgramAddress ([0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes vault) bump pid authority

accounts SetMatcherAcc := vault, portfolio, authority, core, context

svm_call SetMatcher accounts SetMatcherAcc entry entry opcode 1 records vault : Rec.Vault,
  portfolio : Rec.Portfolio, context : Amm

namespace SetMatcher
variable (d : SetMatcher)

/-- Each market the context quotes has a standard feed, confidence at most 5% and a price age of 1 to 300 slots.
    Market `j` of the context starts at byte `384 + 184 j`. -/
def FeedsOk (context : ByteArray) (count : Nat) : Prop := ∀ j < count,
  byteArrayRead context (384 + 184 * j) ≠ 0 ∧ byteArrayReadU64 context (384 + 184 * j + 32) ≤ 500 ∧
  1 ≤ byteArrayReadU64 context (384 + 184 * j + 24) ∧ byteArrayReadU64 context (384 + 184 * j + 24) ≤ 300

/-- The context quotes only markets of the vault's list. -/
def MarketsListed : Prop := ∀ j < d.context.before.allowedCount.toNat, ∃ i < d.vault.before.allowedCount.toNat,
  byteArrayReadU64 d.context.old.data (176 + 8 * j) = byteArrayReadU64 d.vault.old.data (200 + 8 * i)

/-- The cooldown must be 0, which protects depositors: a vault whose matcher can only be stopped after a delay would
keep trading while they want it stopped. -/
def Allowed : Prop :=
  let v := d.vault.before
  let a := d.context.before
  d.metas.length = 5 ∧ 0 < d.ix.size ∧ d.vault.signed ∧ d.vault.writable ∧ d.portfolio.writable ∧
  IsRecord d.vault.old d.pid 320 vaultMagic ∧ v.percProg = d.core.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧ d.portfolio.before.matcherCtx = default ∧
  IsRecord d.context.old v.allowedMatcherProg 1856 ammMagic ∧ a.percolatorProg = v.percProg ∧ a.dex = v.dex ∧
  a.lpPfl = v.vaultPortfolio ∧
  1 ≤ a.allowedCount.toNat ∧ a.allowedCount.toNat ≤ 8 ∧ 1 ≤ v.allowedCount.toNat ∧ v.allowedCount.toNat ≤ 8 ∧
  d.MarketsListed ∧ FeedsOk d.context.old.data a.allowedCount.toNat ∧
  1 ≤ a.baseSpreadBps ∧ 10000 ≤ a.confMultBps ∧ 1 ≤ a.maxUtilBps ∧ a.maxUtilBps ≤ 20000 ∧
  a.cooldownSlots = 0 ∧
  Authority d.pid d.vault.key v.pdaBump d.authority.key

/-- The accounts Core is given: the portfolio, written, the vault's authority, which signs, and the context. -/
def bound : List (Pubkey × Bool × Bool) :=
  [(d.portfolio.key, true, false), (d.authority.key, false, true), (d.context.key, false, false)]

def OnlyIf : Prop := ∀ d : SetMatcher, d.ok → d.Allowed

/-- **An allowed call succeeds**, if Core accepts its one call. Also asked, though not a check of this program: the
portfolio is not a program, since Core is given it writable. -/
def Works : Prop := ∀ d : SetMatcher, d.Distinct → d.Allowed → d.portfolio.old.executable = false →
  (∀ c₁, Wrote d.c c₁ d.pid [] → Accepts d.cpi d.core.key [22] d.bound c₁) → d.ok

/-- One call, signed by the vault's authority: Core binds the context to the portfolio (operation 22). The vault program
writes nothing. -/
def Effect : Prop := ∀ d : SetMatcher, d.ok →
  (∃ made, d.calls = [made] ∧ made.Is d.core.key d.bound [22]) ∧ d.OnlyChanges [d.portfolio.key]

end SetMatcher
end Percolator.Vault.Audit.SetVaultMatcher
