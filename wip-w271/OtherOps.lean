import Percolator.Vault.Audit.Requests
import Percolator.Layout

/-! Ops 0 (create), 1 (name the AMM context) and 4 (take over a position): proposed text. Nothing is proved. -/
set_option autoImplicit false

namespace Percolator.Vault.Audit.OtherOps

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
def dexMagic : UInt32 := 0x58454450

/-- The signer of the vault's calls: the program's address for `"pvlt"`, the vault and the bump in its record. -/
def seeds (vault : Pubkey) : List UInt8 := [0x70, 0x76, 0x6c, 0x74] ++ pubkeyToBytes vault
def Authority (pid vault : Pubkey) (bump : UInt8) (authority : Pubkey) : Prop :=
  IsProgramAddress (seeds vault) bump pid authority

/-! ## Op 0, create a vault

Data: `[0, _, markets:u8, _, lockup:u64, cap:u64, minDeposit:u64, market:u64 ..., delay:u64]`. -/

accounts CreateAcc := vault, dex, portfolio, authority, feeToken, core, amm

svm_call Create accounts CreateAcc entry entry opcode 0 records vault : Rec.Vault

namespace Create
variable (d : Create)

def markets : Nat := (byteArrayRead d.ix 2).toNat
def market (i : Nat) : UInt64 := byteArrayReadU64 d.ix (28 + 8 * i)
def lockup : UInt64 := byteArrayReadU64 d.ix 4
def cap : UInt64 := byteArrayReadU64 d.ix 12
def minDeposit : UInt64 := byteArrayReadU64 d.ix 20
def delay : UInt64 := byteArrayReadU64 d.ix (28 + 8 * d.markets)
def quoteMint : Pubkey := byteArrayReadPubkey d.dex.old.data 8
def dexTokens : Pubkey := byteArrayReadPubkey d.dex.old.data 40

/-- An empty token account of the DEX's quote mint that only the vault's signing address controls. -/
def CleanFeeAccount (a : ByteArray) : Prop :=
  a.size = 165 ∧ byteArrayRead a 108 = 1 ∧ byteArrayReadU64 a 64 = 0 ∧
  byteArrayReadPubkey a 0 = d.quoteMint ∧ byteArrayReadPubkey a 32 = d.authority.key ∧
  byteArrayReadU32 a 72 = 0 ∧ byteArrayReadU32 a 128 = 0

/-- The vault's account is new and signs; its parameters are fixed here for good. -/
def Allowed : Prop :=
  36 + 8 * d.markets ≤ d.ix.size ∧ 1 ≤ d.markets ∧ d.markets ≤ 8 ∧
  d.vault.signed ∧ d.vault.writable ∧ d.dex.writable ∧ d.portfolio.writable ∧
  d.vault.old.owner = d.pid ∧ d.vault.old.data.size = 320 ∧ d.vault.old.lamports ≠ 0 ∧
  byteArrayReadU32 d.vault.old.data 0 = 0 ∧
  d.lockup ≤ 216000 ∧ d.delay ≤ 1512000 ∧ 1000000 ≤ d.minDeposit ∧ (d.cap = 0 ∨ d.minDeposit ≤ d.cap) ∧
  d.amm.old.executable ∧ d.amm.key ≠ d.core.key ∧
  d.dex.old.owner = d.core.key ∧ d.dex.old.data.size = 136 ∧ byteArrayReadU32 d.dex.old.data 0 = dexMagic ∧
  d.CleanFeeAccount d.feeToken.old.data ∧ d.feeToken.key ≠ d.dexTokens ∧
  AtCanonical (seeds d.vault.key) d.pid d.authority.key

def OnlyIf : Prop := ∀ d : Create, d.ok → d.Allowed

/-- NOT DEFINED YET: Core accepts the one call. -/
opaque CoreAccepts (d : Create) : Prop

def Works : Prop := ∀ d : Create, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- The record has the named accounts and parameters, no shares, queue or pause, and the canonical bump. The one call
    has Core open a portfolio for the signing address (operation 5). -/
def Effect : Prop := ∀ d : Create, d.ok →
  let v := d.vault.after
  v.magic = vaultMagic ∧
  tryFindPda (seeds d.vault.key) (pubkeyToBytes d.pid) = some (pubkeyToBytes d.authority.key, v.pdaBump) ∧
  v.percProg = d.core.key ∧ v.dex = d.dex.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  v.vaultFeeTok = d.feeToken.key ∧ v.allowedMatcherProg = d.amm.key ∧ v.allowedCount.toNat = d.markets ∧
  (∀ i < d.markets, byteArrayReadU64 d.vault.new.data (200 + 8 * i) = d.market i) ∧
  (∀ i < 8, d.markets ≤ i → byteArrayReadU64 d.vault.new.data (200 + 8 * i) = 0) ∧
  v.lockupSlots = d.lockup ∧ v.depositCap = d.cap ∧ v.minDeposit = d.minDeposit ∧ v.withdrawDelaySlots = d.delay ∧
  v.totalShares = 0 ∧ v.totalPendingShares = 0 ∧ v.ammExitEpoch = 0 ∧ v.totalDeposited = 0 ∧
  v.totalTakeoverFees = 0 ∧ v.totalTakeoverCount = 0 ∧ v.armedPendingShares = 0 ∧ v.reserved = 0 ∧
  d.vault.OnlyDataChanges ∧
  (∃ made, d.calls = [made] ∧ made.Is d.core.key
    [(d.dex.key, true, false), (d.portfolio.key, true, false), (d.authority.key, false, true)] [5]) ∧
  d.OnlyChanges [d.vault.key, d.dex.key, d.portfolio.key]

end Create

/-! ## Op 1, name the vault's AMM context, once -/

accounts SetMatcherAcc := vault, portfolio, authority, core, context

svm_call SetMatcher accounts SetMatcherAcc entry entry opcode 1 records vault : Rec.Vault,
  portfolio : Rec.Portfolio, context : Amm

namespace SetMatcher
variable (d : SetMatcher)

/-- Each market the context quotes has a standard feed, confidence at most 5% and a price age of 1 to 300 slots
    (the bounds of today's program). Market `j` of the context starts at byte `384 + 184 j`. -/
def FeedsOk (context : ByteArray) (count : Nat) : Prop := ∀ j < count,
  byteArrayRead context (384 + 184 * j) ≠ 0 ∧ byteArrayReadU64 context (384 + 184 * j + 32) ≤ 500 ∧
  1 ≤ byteArrayReadU64 context (384 + 184 * j + 24) ∧ byteArrayReadU64 context (384 + 184 * j + 24) ≤ 300

/-- The context quotes only markets of the vault's list. -/
def MarketsListed : Prop := ∀ j < d.context.before.allowedCount.toNat, ∃ i < d.vault.before.allowedCount.toNat,
  byteArrayReadU64 d.context.old.data (176 + 8 * j) = byteArrayReadU64 d.vault.old.data (200 + 8 * i)

def Allowed : Prop :=
  let v := d.vault.before
  let a := d.context.before
  0 < d.ix.size ∧ d.vault.signed ∧ d.vault.writable ∧ d.portfolio.writable ∧
  IsRecord d.vault.old d.pid 320 vaultMagic ∧ v.percProg = d.core.key ∧ v.vaultPortfolio = d.portfolio.key ∧
  IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧ d.portfolio.before.matcherCtx = default ∧
  IsRecord d.context.old v.allowedMatcherProg 1856 ammMagic ∧ a.percolatorProg = v.percProg ∧ a.dex = v.dex ∧
  a.lpPfl = v.vaultPortfolio ∧
  1 ≤ a.allowedCount.toNat ∧ a.allowedCount.toNat ≤ 8 ∧ 1 ≤ v.allowedCount.toNat ∧ v.allowedCount.toNat ≤ 8 ∧
  d.MarketsListed ∧ FeedsOk d.context.old.data a.allowedCount.toNat ∧
  1 ≤ a.baseSpreadBps ∧ 10000 ≤ a.confMultBps ∧ 1 ≤ a.maxUtilBps ∧ a.maxUtilBps ≤ 20000 ∧
  -- A pause must take effect at once (NEW).
  a.cooldownSlots = 0 ∧
  Authority d.pid d.vault.key v.pdaBump d.authority.key

def OnlyIf : Prop := ∀ d : SetMatcher, d.ok → d.Allowed

opaque CoreAccepts (d : SetMatcher) : Prop

def Works : Prop := ∀ d : SetMatcher, CoreAccepts d → d.Distinct → d.Allowed → d.ok

/-- One call, signed by the vault's address: Core binds the context to the portfolio (operation 22). -/
def Effect : Prop := ∀ d : SetMatcher, d.ok →
  (∃ made, d.calls = [made] ∧ made.Is d.core.key
    [(d.portfolio.key, true, false), (d.authority.key, false, true), (d.context.key, false, false)] [22]) ∧
  d.OnlyChanges [d.portfolio.key]

end SetMatcher

/-! ## Op 4, take over a position to be liquidated

Only for a liquidation vault (its AMM never quotes). Anybody may call it. Data `[4, quantity:u64]`. -/

opaque MarkReached (passed : List (AttemptAccount ByteArray)) (slot : UInt64) (market : Rec.Market) : Prop

accounts TakeoverAcc :=
  vault, context, dex, market, victim, feeToken, mint, dexVault, token, portfolio, authority, core

svm_call Takeover accounts TakeoverAcc entry entry opcode 4 records vault : Rec.Vault, context : Amm,
  portfolio : Rec.Portfolio, market : Rec.Market

namespace Takeover
variable (d : Takeover)

def quantity : UInt64 := byteArrayReadU64 d.ix 1
/-- The balance of the vault's fee account. -/
def fees (a : ByteArray) : UInt64 := byteArrayReadU64 a 64

/-- What must hold before the call. Core decides whether the position may be liquidated at all. -/
def Gates : Prop :=
  let v := d.vault.before
  let a := d.context.before
  let m := d.market.before
  9 ≤ d.ix.size ∧ IsRecord d.vault.old d.pid 320 vaultMagic ∧ v.percProg = d.core.key ∧ v.dex = d.dex.key ∧
  v.vaultPortfolio = d.portfolio.key ∧ v.vaultFeeTok = d.feeToken.key ∧
  IsRecord d.portfolio.old d.core.key 976 portfolioMagic ∧ d.portfolio.before.matcherCtx = d.context.key ∧
  IsRecord d.context.old v.allowedMatcherProg 1856 ammMagic ∧ a.percolatorProg = v.percProg ∧ a.dex = v.dex ∧
  a.paused = 1 ∧ IsRecord d.market.old d.core.key 464 marketMagic ∧ m.dex = v.dex ∧
  (∃ i < v.allowedCount.toNat, m.marketId = byteArrayReadU64 d.vault.old.data (200 + 8 * i)) ∧
  -- The price (CHANGED, see the note): this slot's mark, and the mark has reached its feed.
  m.lastOracleSlot = d.c.slot ∧ MarkReached (d.passed id) d.c.slot m ∧
  Authority d.pid d.vault.key v.pdaBump d.authority.key

def OnlyIf : Prop := ∀ d : Takeover, d.ok → d.Gates

/-- Core is asked to take over at most `quantity` of the position into the vault's portfolio (operation 12, mode 1),
    and then, if that paid a fee, to deposit the fee into the same portfolio (operation 6). -/
def Calls : Prop := ∀ d : Takeover, d.ok → ∃ take, take.Is d.core.key
    ([(d.dex.key, true, false), (d.market.key, true, false), (d.victim.key, true, false),
      (d.feeToken.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
      (d.token.key, false, false), (d.portfolio.key, true, false), (d.authority.key, false, true)] ++
      (d.passed id).map fun a => (a.key, false, false))
    (12 :: 1 :: u64ToLeBytes d.quantity) ∧
  ((d.calls = [take] ∧ (d.vault.writable → d.vault.after.totalTakeoverFees = d.vault.before.totalTakeoverFees)) ∨
   ∃ gained : UInt64, 0 < gained ∧
    (d.vault.writable → d.vault.after.totalTakeoverFees.toNat =
      min (2 ^ 64 - 1) (d.vault.before.totalTakeoverFees.toNat + gained.toNat)) ∧
    ∃ pay, d.calls = [take, pay] ∧ pay.Is d.core.key
    [(d.dex.key, true, false), (d.portfolio.key, true, false), (d.authority.key, false, true),
     (d.feeToken.key, true, false), (d.mint.key, false, false), (d.dexVault.key, true, false),
     (d.token.key, false, false)]
    (6 :: u64ToLeBytes gained))

/-- No fee stays outside the portfolio. Afterwards margin is at most a tenth of the vault's value. In the vault only
    the two takeover counters can change: no share, queue or receipt. -/
def Effect : Prop := ∀ d : Takeover, d.ok →
  let v := d.vault.before
  let v' := d.vault.after
  fees d.feeToken.new.data = fees d.feeToken.old.data ∧
  d.portfolio.after.totalIm.toNat ≤
    (d.portfolio.after.capital.toNat + d.portfolio.after.totalLockedMm.toNat) / 10 ∧
  v' = { v with totalTakeoverFees := v'.totalTakeoverFees, totalTakeoverCount := v'.totalTakeoverCount } ∧
  (d.vault.writable → v'.totalTakeoverCount.toNat = min (2 ^ 64 - 1) (v.totalTakeoverCount.toNat + 1)) ∧
  d.vault.OnlyDataChanges

end Takeover
end Percolator.Vault.Audit.OtherOps
