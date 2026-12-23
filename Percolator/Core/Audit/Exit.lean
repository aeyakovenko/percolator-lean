import Percolator.Core.Audit.ExactCounts
import LeanSVM.Verify.PromiseHandler
import Percolator.Core.Program

/-! # Nobody's money gets stuck

PROVED in `Proofs/ExitRelease.lean` (`nobodyStuck_of`), given that the refresh and mode 0 keep `ExactCounts`
(`KeepsCounts`), which is not yet proved. -/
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
    one the program made (`Sane`, `ExactCounts`, no market has the number 0, the DEX account holds SOL), and no account
    is larger than Solana allows. -/
def NobodyStuck : Prop := ∀ (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → (c.acctOrEmpty vault).data.size = 165 → tokens c vault < most →
  DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
  (∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0) →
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

end Percolator.Core.Audit.Exit
