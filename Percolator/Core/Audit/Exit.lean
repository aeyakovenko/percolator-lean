import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Audit.Headline
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Program

/-! # Nobody's money gets stuck

PROVED: `Proofs.Exit.nobodyStuck` in `Proofs/ExitRelease.lean`. What each holder keeps: the end of this file. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact

/-- So many successful calls of the program in one slot, each the only instruction of its transaction, and NOBODY signs
    any of them. (A transaction has a fee payer who signs for the fee; the program does not look at that signature
    here.) -/
inductive Unsigned (pid : Pubkey) : Chain → Nat → Chain → Prop where
  | done (c : Chain) : Unsigned pid c 0 c
  | step {op : UInt8} {n : Nat} {c' : Chain} (d : Attempt Percolator.Core.program op 0) (mine : d.pid = pid)
      (nobody : d.sg = []) (ok : d.ok) (rest : Unsigned pid d.after n c') : Unsigned pid d.c (n + 1) c'

/-- **Nobody's money gets stuck.** A market's price is older than it allows, or the market already winds down.
    `holders` are the portfolios that have a position in it: an open one, or a closed one with an unpaid gain. Then at
    most `2 + 3 * holders.length` calls in one slot, which need nobody's signature, leave the market resolved and no
    portfolio with a position in it: every unpaid gain there was claimed into its owner's free money, at the market's
    ratio (what the market has left, over all gains that it owes; at most all of it). Taking money out of a portfolio
    needs its owner's signature.

    A market without a price has no position, so nobody's money is stuck there.

    The calls need no trader's help. A trader can hand their position over in between, which adds a portfolio; nobody
    can open one.

    WARNING: a holder with a position in a second market whose price is too old needs that market wound down first
    (anybody can, one more call for each such market). So it is assumed here: every other market of a holder winds
    down, is resolved, or is active with a young price.

    ASSUMED: the vault holds what the DEX's records say (`VaultCovers`) and fewer than 2^64 - 1 tokens, the chain is
    one the program made (`Sane`, `ExactCounts`), and no account is larger than Solana allows. -/
def NobodyStuck : Prop := ∀ (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → (c.acctOrEmpty vault).data.size = 165 → tokens c vault < most →
  DexOf c pid dex →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c pid dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  holders.Nodup → (∀ p ∈ holders, PortfolioOf c pid dex p) →
  (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
    ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) →
  ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned pid c calls c' ∧
    MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
    ∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt

/-- **The same in every history**: whatever anybody did before, the money in a market with an old price, or one that
    winds down, can still be released.

    ASSUMED: nobody but the program can sign for the vault (`OnlyItSigns`; so on the real chain), the vault holds fewer
    than 2^64 - 1 tokens, no account is larger than Solana allows, and a holder's other markets that are still active
    have a young price (the WARNING above). -/
def NobodyStuckEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Headline.OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  holders.Nodup → (∀ p ∈ holders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)) →
  ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
    MarketOf c' dep.progId dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
    ∀ p, PortfolioOf c' dep.progId dex p → ∀ l ∈ positions c' p, l.market ≠ mkt

/-! ### What it costs: the floor under each holder's money

PROVED: `ownExit` and `keepsTheirMoney` in `Proofs/ExitRelease.lean`, their `...Ever` forms in `Proofs/RowTables.lean`.
Money is a portfolio's free and locked money (`Headline.money`). The last price of a market is the one that it has now:
winding down stops it. -/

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

/-- **My own way out** does not depend on anybody else: at most 3 calls that nobody signs close my position in the dead
    market and free its lock (wind down, then refresh, or Op 12 if I am broke, then close). My money falls by no more
    than `lossNow`, and my gain there stays booked for me, to be claimed once the market is resolved.
    WARNING: each of my other markets that is active with an old price needs one more wind-down first.
    WARNING: if I am broke, the middle call is Op 12. It closes every broke position, in other markets too, and leaves
    me no free money. -/
def OwnExit : Prop := ∀ (c : Chain) (pid dex mkt vault p : Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → (c.acctOrEmpty vault).data.size = 165 → tokens c vault < most →
  DexOf c pid dex →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c pid dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  PortfolioOf c pid dex p →
  (∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
    ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) →
  ∃ calls c', calls ≤ 3 ∧ Unsigned pid c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

/-- What the market owes once every holder's result is booked. -/
def owedThen (c : Chain) (mkt : Pubkey) (holders : List Pubkey) : Nat :=
  (marketAt c mkt).totalPosPnl.toNat + (holders.map (gainNow c mkt)).sum - (holders.map (gainKept c mkt)).sum

/-- **Nobody's money gets stuck, and this much of it is theirs**: after the calls of `NobodyStuck`, each holder has at
    least what they had, less `lossNow`, plus their gain in this market at the market's payout ratio. The ratio is what
    the market has left when it is resolved over all that it owes then, at most 1. It owes `owedThen`, and what it has
    left is at least what its pool holds now: so a lower bound of the payout is known today. -/
def KeepsTheirMoney : Prop := ∀ (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → (c.acctOrEmpty vault).data.size = 165 → tokens c vault < most →
  DexOf c pid dex →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c pid dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  holders.Nodup → (∀ p ∈ holders, PortfolioOf c pid dex p) →
  (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
    ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market))) →
  NoGainCut c mkt holders →
  ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned pid c calls c' ∧
    MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
    (∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
    let m := marketAt c' mkt
    m.resolvedDen.toNat = owedThen c mkt holders ∧
    min (marketAt c mkt).realizedPool.toNat (owedThen c mkt holders) ≤ m.resolvedNum.toNat ∧
    m.resolvedNum ≤ m.resolvedDen ∧ ∀ p ∈ holders,
      Headline.money c p + gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat ≤
        Headline.money c' p + lossNow c p

/-- `OwnExit` in every history, with the assumptions of `NobodyStuckEver`. -/
def OwnExitEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt p : Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Headline.OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  PortfolioOf c dep.progId dex p →
  (∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)) →
  ∃ calls c', calls ≤ 3 ∧ Unsigned dep.progId c calls c' ∧
    (∀ l ∈ positions c' p, l.market = mkt → l.side = SIDE_FLAT ∧ l.lockedMm = 0) ∧
    Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
    (NoGainCut c mkt [p] → gainKept c' mkt p = gainNow c mkt p)

/-- `KeepsTheirMoney` in every history. -/
def KeepsTheirMoneyEver : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Headline.OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧
    (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat)) →
  holders.Nodup → (∀ p ∈ holders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt →
    (marketAt c l.market).status = STATUS_ACTIVE → Young c (marketAt c l.market)) →
  NoGainCut c mkt holders →
  ∃ calls c', calls ≤ 2 + 3 * holders.length ∧ Unsigned dep.progId c calls c' ∧
    MarketOf c' dep.progId dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
    (∀ p, PortfolioOf c' dep.progId dex p → ∀ l ∈ positions c' p, l.market ≠ mkt) ∧
    let m := marketAt c' mkt
    m.resolvedDen.toNat = owedThen c mkt holders ∧
    min (marketAt c mkt).realizedPool.toNat (owedThen c mkt holders) ≤ m.resolvedNum.toNat ∧
    m.resolvedNum ≤ m.resolvedDen ∧ ∀ p ∈ holders,
      Headline.money c p + gainNow c mkt p * m.resolvedNum.toNat / m.resolvedDen.toNat ≤
        Headline.money c' p + lossNow c p

end Percolator.Core.Audit.Exit
