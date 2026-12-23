import LeanSVM.Verify.PromiseSyntax
import LeanSVM.Verify.TransactionHandlerCall
import Percolator.Core.Records
import Percolator.Vault.Audit.Requests

/-!
# Vault Op 0 `InitVault`

Anybody can create a vault: a portfolio in a dex that many people pay into and that one matcher program trades for.
Nobody has to agree. The rules of a vault never change.

Accounts: vault (writable, signs), dex, portfolio (writable, signs), the vault's authority, its fee account, Core,
matcher program, oracle program. Data: the byte 0, then the twelve numbers of `Terms`, eight bytes each.

The vault account exists already: it belongs to this program, has the size of a vault, and its first four bytes are 0.
Whatever stood in the rest before, sentence 2 says every byte after the call. The portfolio account exists too, made
for Core in the same way (Core Op 5). Both sign, so nobody else can use the accounts that you prepared.

The authority is the one address of "pvlt" and the vault. It has no key: only this program signs for it.
-/
set_option autoImplicit false

namespace Percolator.Vault.Audit.InitVault

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Vault.Audit.Requests (vaultMagic portfolioMagic)

/-- Only in this draft: the dex record of core-landing, which this branch does not have yet. -/
svm_struct Dex marker "PDEX" error Percolator.PErr.invalidMagic where
  | vaultBump       : u8     @ 4
  | decimals        : u8     @ 5
  | version         : u8     @ 6
  | allowFreeze     : u8     @ 7
  | quoteMint       : pubkey @ 8
  | vaultPda        : pubkey @ 40
  | nextMarketId    : u64    @ 72
  | nextPortfolioId : u64    @ 80

accounts Init := vault, dex, portfolio, authority, fees, core, matcher, oracle

/-- Only in this draft: the handler comes after the text. The record `Rec.Vault` still has the field `allowedCount`. It
goes: a vault always has eight places for markets, and 0 is an empty one. Core gives out numbers from 1 on. -/
def draftEntry : Ptr → SolanaM Unit := fun _ => pure ()

svm_call Call accounts Init entry draftEntry opcode 0 records vault : Rec.Vault, dex : Dex,
  portfolio : Rec.Portfolio

/-- What the creator chooses, one number after the other. -/
structure Terms where
  /-- For so many slots after your last deposit you cannot take anything out. -/
  lockupSlots : UInt64
  /-- No deposit may bring the vault above this value. 0: no limit. -/
  depositCap : UInt64
  /-- The least first deposit. Later ones may be smaller. -/
  minDeposit : UInt64
  /-- So many slots pass between your request for money and the payment. -/
  withdrawDelaySlots : UInt64
  /-- The numbers of the markets in which the vault may trade. 0: this place is empty. -/
  (market0 market1 market2 market3 market4 market5 market6 market7 : UInt64)

def Terms.markets (t : Terms) : List UInt64 :=
  [t.market0, t.market1, t.market2, t.market3, t.market4, t.market5, t.market6, t.market7]

def Call.number (d : Call) (i : Nat) : UInt64 := byteArrayReadU64 d.ix (1 + 8 * i)
def Call.terms (d : Call) : Terms :=
  ⟨d.number 0, d.number 1, d.number 2, d.number 3, d.number 4, d.number 5, d.number 6, d.number 7, d.number 8,
    d.number 9, d.number 10, d.number 11⟩

/-- What the address of the vault's authority is made of. -/
def authoritySeeds (vault : Pubkey) : List UInt8 := u32ToLeBytes TAG_PV_AUTH ++ pubkeyToBytes vault

/-! ### When it works -/

/-- The rules of the vault are sound. Every limit is here, none is somewhere else. -/
def Sound (t : Terms) (nextMarketId : UInt64) : Prop :=
  -- at most about a day, and at most about a week
  t.lockupSlots ≤ MAX_PV_LOCKUP ∧ t.withdrawDelaySlots ≤ MAX_PV_WITHDRAW_DELAY ∧
  -- the first deposit is large enough that rounding cannot make the shares of the next depositor worthless
  MIN_FIRST_PV_DEPOSIT ≤ t.minDeposit ∧ (t.depositCap = 0 ∨ t.minDeposit ≤ t.depositCap) ∧
  -- there is a market, and every market exists already: nobody can put a new market behind a number of the list later
  (∃ m ∈ t.markets, m ≠ 0) ∧ ∀ m ∈ t.markets, m < nextMarketId

/-- An empty account of the classic SPL Token program for the money of the dex. Only the authority controls it. -/
def EmptyFeeAccount (a : ChainAcct) (mint authority : Pubkey) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ byteArrayRead a.data 108 = 1 ∧ a.splMint = mint ∧
  a.splOwner = authority ∧ a.splAmount = 0 ∧ a.splDelegateOpt = 0 ∧ byteArrayReadU32 a.data 129 = 0

def Call.Allowed (d : Call) : Prop :=
  d.metas.length = Init.count ∧ d.Distinct ∧ d.ix.size = 97 ∧
  -- the vault account is this program's and was never used
  d.vault.writable ∧ d.vault.signed ∧ IsRecord d.vault.old d.pid Rec.Vault.size 0 ∧
  IsRecord d.dex.old d.core.key Dex.size Dex.marker ∧
  -- everything else about the portfolio is checked by Core
  d.portfolio.writable ∧ d.portfolio.signed ∧
  AtCanonical (authoritySeeds d.vault.key) d.pid d.authority.key ∧
  EmptyFeeAccount d.fees.old d.dex.before.quoteMint d.authority.key ∧
  Sound d.terms d.dex.before.nextMarketId

/-- The accounts that Core gets, with `writable` and `signer`. -/
def Call.toCore (d : Call) : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, false, false), (d.portfolio.key, true, true), (d.authority.key, false, true)]

/-- Core takes the call "make a portfolio", with these accounts as they were before. -/
def Call.CoreAgrees (d : Call) : Prop := ∀ now : Chain,
  (∀ k ∈ [d.dex.key, d.portfolio.key, d.authority.key], now.acctOrEmpty k = d.c.acctOrEmpty k) →
  Accepts d.cpi d.core.key [5] d.toCore now

/-- 1. Only these calls succeed, and they do if Core makes the portfolio. (An account that is a program cannot be
    writable. No portfolio is one, but Solana does not tell us.) -/
def Works : Prop := (∀ d : Call, d.ok → d.Allowed) ∧ Call.ExactlyThisManyAccounts ∧
  ∀ d : Call, d.Allowed → d.portfolio.old.executable = false → d.CoreAgrees → d.ok

/-! ### What it does -/

/-- 2. The new vault is exactly what you asked for. Every field is listed here; the others are 0: no shares, no
    deposits, no requests. The bump is that of the authority's one address. -/
def ExactlyAsAsked : Prop := ∀ d : Call, d.ok → d.vault.OnlyDataChanges ∧
  IsRecord d.vault.new d.pid Rec.Vault.size vaultMagic ∧
  ∃ bump, CanonicalBump (authoritySeeds d.vault.key) d.pid d.authority.key bump ∧
    d.vault.after = { Rec.Vault.readBytes ByteArray.empty with
      magic := vaultMagic, pdaBump := bump
      percProg := d.core.key, dex := d.dex.key, vaultPortfolio := d.portfolio.key, vaultFeeTok := d.fees.key
      allowedMatcherProg := d.matcher.key, oracleProg := d.oracle.key
      lockupSlots := d.terms.lockupSlots, depositCap := d.terms.depositCap, minDeposit := d.terms.minDeposit
      withdrawDelaySlots := d.terms.withdrawDelaySlots
      market0 := d.terms.market0, market1 := d.terms.market1, market2 := d.terms.market2, market3 := d.terms.market3
      market4 := d.terms.market4, market5 := d.terms.market5, market6 := d.terms.market6, market7 := d.terms.market7 }

/-- 3. Nothing else changes, and one other program is called, once: Core, to make a portfolio (its Op 5) in this dex,
    with the vault's authority as the owner. The authority signs that call and nothing more. -/
def NothingElseChanges : Prop := ∀ d : Call, d.ok → d.OnlyChanges [d.vault.key, d.portfolio.key] ∧
  ∃ made, d.calls = [made] ∧ made.Is d.core.key d.toCore [5]

/-- Core's own Op 5, called directly. Only in this draft: it is `Cranks.NewPfl` of Core. -/
abbrev NewPortfolio (coreEntry : Ptr → SolanaM Unit) := Attempt coreEntry 5 3

/-- 4. **The portfolio belongs to the vault, and it is empty.** If the program named as Core left the portfolio as
    Core's own Op 5 does with these three accounts, then its owner is the authority, its dex is this dex, and it
    has no money, no matcher and no position. -/
def ThePortfolioIsTheVaults (coreEntry : Ptr → SolanaM Unit) : Prop :=
  ∀ (d : Call) (core : NewPortfolio coreEntry), d.ok → core.ok → core.pid = d.core.key → core.ix = ⟨⟨[5]⟩⟩ →
    core.metas = [⟨d.dex.key, false⟩, ⟨d.portfolio.key, true⟩, ⟨d.authority.key, false⟩] →
    d.portfolio.new = core.after.acctOrEmpty d.portfolio.key →
    d.portfolio.after = { Rec.Portfolio.readBytes ByteArray.empty with
      dex := d.dex.key, owner := d.authority.key }

/-- 5. **Nobody else can sign for the authority.** Its address is not on the curve, so it has no key. -/
def TheAuthorityHasNoKey : Prop := ∀ d : Call, d.ok → ed25519IsOffCurve d.authority.key = true

/-- 6. An example that must exist. -/
def Example : Prop := ∃ d : Call, d.ok

/-! ### What stays for good -/

/-- These fields of a vault never change after its creation: its Core, dex, portfolio, authority, fee account, matcher
    program, oracle program, markets, and all of its rules. That every instruction of this program keeps them is ONE
    sentence about the whole program; it uses this list, and stands on the page of the whole vault program. -/
def SameRules (v v' : Rec.Vault) : Prop :=
  v' = { v with
    totalShares := v'.totalShares, totalDeposited := v'.totalDeposited, totalPendingShares := v'.totalPendingShares
    totalTakeoverFees := v'.totalTakeoverFees, totalTakeoverCount := v'.totalTakeoverCount
    ammExitEpoch := v'.ammExitEpoch, armedPendingShares := v'.armedPendingShares }

/-!
### Before you pay into somebody's vault

Read these fields of the vault; this program does not judge them:
- `percProg`: the money lies with this program. If it is not the real Core, it can take everything.
- `allowedMatcherProg` and the matcher's context: they set the price of every trade of the vault. Who holds the key of
  the vault account chooses the context, once (Op 1). Before that, nobody can trade with it.
- `oracleProg`: the vault believes the price records of this program.
- The markets: each has a price key and rules of its own, see "Before you use somebody's market" of Core's CreateMarket.
  A number that is given is never given again.
- The dex may have a mint that somebody can freeze (`allowFreeze`). Then nobody gets anything out while it is frozen.
- `lockupSlots` and `withdrawDelaySlots`: so long you wait, whatever the vault loses in the meantime.
-/
def Promises (coreEntry : Ptr → SolanaM Unit) : Prop := Works ∧ ExactlyAsAsked ∧ NothingElseChanges ∧
  ThePortfolioIsTheVaults coreEntry ∧ TheAuthorityHasNoKey ∧ Example

end Percolator.Vault.Audit.InitVault
