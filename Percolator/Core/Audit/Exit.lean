import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Audit.Headline
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Program

/-! # Nobody's money gets stuck

A market is dead if it winds down or its price is older than it allows. Its money can still be released, whatever
anybody did before, without anybody's signature, and nobody loses to the release itself. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact

/-! ### The premises -/

/-- `mkt` is a dead market of `dex`, on a chain that the program made. ASSUMED: nobody but the program can sign for the
vault (so on the real chain), the vault holds fewer than 2^64 - 1 tokens, and no account is larger than Solana
allows. -/
def DeadMarket (dep : Deployment) (c : Chain) (dex mkt : Pubkey) : Prop :=
  Reached Percolator.Core.program dep c ∧ DexOf c dep.progId dex ∧
  OnlyItSigns dep (dexAt c dex).vaultPda ∧ tokens c (dexAt c dex).vaultPda < most ∧
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧ MarketOf c dep.progId dex mkt ∧
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat))

/-- `holders` are the portfolios that have a position in `mkt`: an open one, or a closed one with an unpaid gain. -/
def Holders (c : Chain) (pid dex mkt : Pubkey) (holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders

/-- WARNING: `p`'s other markets that are still active have a young price. A second market with an old price needs to
be wound down first: anybody can, one more call for each. -/
def OthersAreYoung (c : Chain) (mkt p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market ≠ mkt → (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)

/-! ### The calls and the money -/

/-! Money is a portfolio's free and locked money (`Headline.money`). The last price of a market is the one that it
has now: winding down stops it. -/

/-- What `p`'s positions lose at the last price of each market, beyond their own unpaid gains. It is paid from the lock
    of that position and then from free money. The refresh settles every market, so losses in other markets are in it;
    money locked for one position never pays for another (`Portfolio.LocksAreSeparate`). -/
def lossNow (c : Chain) (p : Pubkey) : Nat := ((positions c p).map fun l => (-(Headline.booked c l)).toNat).sum
/-- What `p` gains in this market: the unpaid gain with the result at the last price booked. -/
def gainNow (c : Chain) (mkt p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = mkt)).map fun l => (Headline.booked c l).toNat).sum
/-- The unpaid gain of `p` in this market. -/
def gainKept (c : Chain) (mkt p : Pubkey) : Nat :=
  (((positions c p).filter (·.market = mkt)).map (·.posPnl.toNat)).sum

/-- A result before it is cut (`Portfolio.resultOf`). -/
def rawResult (m : Rec.Market) (l : Rec.Leg) : Int := if l.side = SIDE_FLAT then 0 else
  (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
/-- No gain of these holders in this market is cut: what it owes, with all their gains booked, stays below 18 trillion
    dollars. Above that the program drops what does not fit. -/
def NoGainCut (c : Chain) (mkt : Pubkey) (holders : List Pubkey) : Prop :=
  (marketAt c mkt).totalPosPnl.toNat + (holders.map fun p =>
    (((positions c p).filter (·.market = mkt)).map fun l => (rawResult (marketAt c mkt) l).toNat).sum).sum
    ≤ most

/-- What the market owes once every holder's result is booked. -/
def owedThen (c : Chain) (mkt : Pubkey) (holders : List Pubkey) : Nat :=
  (marketAt c mkt).totalPosPnl.toNat + (holders.map (gainNow c mkt)).sum - (holders.map (gainKept c mkt)).sum

/-- The market is resolved and no portfolio has a position in it: every unpaid gain there was claimed into its owner's
free money. Taking money out of a portfolio needs its owner's signature. -/
def Released (c : Chain) (pid dex mkt : Pubkey) : Prop :=
  MarketOf c pid dex mkt ∧ (marketAt c mkt).status = STATUS_RESOLVED ∧
  ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market ≠ mkt

/-- Each holder has at least what they had, less `lossNow`, plus their gain at the market's payout ratio. The ratio is
what the market has left when it is resolved over all that it owes then (`owedThen`), at most 1. It has left at least
what its pool holds now: so a lower bound of the payout is known before the first call. -/
def PaidOut (c c' : Chain) (mkt : Pubkey) (holders : List Pubkey) : Prop :=
  let m := marketAt c' mkt
  m.resolvedDen.toNat = owedThen c mkt holders ∧
  min (marketAt c mkt).realizedPool.toNat (owedThen c mkt holders) ≤ m.resolvedNum.toNat ∧
  m.resolvedNum ≤ m.resolvedDen ∧ ∀ p ∈ holders,
    Headline.money c p + gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat ≤
      Headline.money c' p + lossNow c p

/-! ### The promises -/

/-- **Nobody's money gets stuck, and this much of it is theirs.** At most `2 + 3 * holders.length` calls in one slot
release a dead market. They need no trader's help: a trader can hand their position over in between, which adds a
portfolio; nobody can open one. (A market without a price has no position.) -/
def NobodyStuckEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  DeadMarket dep c dex mkt → Holders c dep.progId dex mkt holders → (∀ p ∈ holders, OthersAreYoung c mkt p) →
  ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧ Released c' dep.progId dex mkt ∧
    (NoGainCut c mkt holders → PaidOut c c' mkt holders)

/-- **My own way out** does not depend on anybody else: at most 3 calls close my position in the dead market and free
its lock (wind down, then refresh, or Op 12 if I am broke, then close). My money falls by no more than `lossNow`, and
my gain there stays booked for me, to be claimed once the market is resolved.
WARNING: if I am broke, the middle call is Op 12. It closes every broke position, in other markets too, and leaves me
no free money. -/
def OwnExitEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt p : Pubkey),
  DeadMarket dep c dex mkt → PortfolioOf c dep.progId dex p → OthersAreYoung c mkt p →
  ∃ calls c', calls ≤ 3 ∧ Unsigned dep.progId c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

/-! ### A market that ran out of contracts -/

/-- An active market in which nobody has a contract. Holders can still have units there. -/
def NoContracts (m : Rec.Market) : Prop := m.status = STATUS_ACTIVE ∧ m.oiLong = 0 ∧ m.oiShort = 0

/-- `holders` are all portfolios with units in `mkt`. -/
def UnitHolders (c : Chain) (pid dex mkt : Pubkey) (holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) → p ∈ holders

/-- Positions can be opened in `mkt` again: it is active, its price is young and neither side has units. -/
def Reopened (c : Chain) (mkt : Pubkey) : Prop :=
  let m := marketAt c mkt
  m.status = STATUS_ACTIVE ∧ Young c m ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0

/-- `mkt` winds down because its buffer is empty. -/
def WindsDown (c : Chain) (mkt : Pubkey) : Prop :=
  (marketAt c mkt).status = STATUS_WINDDOWN ∧ (marketAt c mkt).buffer = 0

/-- **A market without contracts opens again.** While units are left with no contract behind them, no trade can open a
position there. At most two calls per holder, in one slot, signed by nobody, clear these units, and positions can be
opened again; or a loss on the way empties the buffer and the market winds down. No holder's money falls by more than
`lossNow`; unpaid gains are not spoken of here.
ASSUMED: nobody but the program can sign for the vault, it holds fewer than 2^64 - 1 tokens, no account is larger than
Solana allows, and the price of this market and of the holders' other active markets is young.
WARNING: a holder who is broke is closed by Op 12, in other markets too, and that can wind those down. -/
def MarketOpensAgain : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt → NoContracts (marketAt c mkt) → Young c (marketAt c mkt) →
  UnitHolders c dep.progId dex mkt holders → (∀ p ∈ holders, OthersAreYoung c mkt p) →
  ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
    (Reopened c' mkt ∨ WindsDown c' mkt) ∧
    ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p

end Percolator.Core.Audit.Exit
