import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Program

/-! # Nobody's money gets stuck (NOT YET PROVED) -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact

/-- One instruction of the program: the accounts and the data. -/
abbrev Instruction := List TxAccMeta × ByteArray

/-- These instructions, one after the other in one slot, each succeeds and NOBODY signs any of them. (A transaction
    has a fee payer who signs for the fee; the program does not look at that signature here.) -/
inductive Unsigned (pid : Pubkey) : Chain → List Instruction → Chain → Prop where
  | done (c : Chain) : Unsigned pid c [] c
  | step {c c' : Chain} {metas : List TxAccMeta} {ix : ByteArray} {rest : List Instruction}
      (bounds : AgaveTxBounds c metas [] ix)
      (ok : HandlerContract.Contract.succeeded (Percolator.Core.program ACC_MEM_LO (serializeTx c metas [] ix pid)) = true)
      (next : Unsigned pid (executeChainTxn c pid Percolator.Core.program metas [] ix) rest c') :
      Unsigned pid c ((metas, ix) :: rest) c'

/-- **Nobody's money gets stuck.** A market's price is older than it allows, or the market already winds down.
    `holders` are the portfolios that have a position in it: an open one, or a closed one with an unpaid gain. Then at
    most `2 + 3 * holders.length` calls in one slot, which need nobody's signature, leave the market resolved and no
    portfolio with a position in it: every unpaid gain there was claimed into its owner's free money, at the market's
    ratio (what the market has left, over all gains that it owes; at most all of it). Taking money out of a portfolio
    needs its owner's signature.

    The calls need no trader's help. A trader can hand their position over in between, which adds a portfolio; nobody
    can open one.

    WARNING: a holder with a position in a second market whose price is too old needs that market wound down first
    (anybody can, one more call for each such market). So it is assumed here: every other active market of a holder
    has a young price.

    ASSUMED: the vault holds what the DEX's records say (`VaultCovers`) and fewer than 2^64 - 1 tokens, the chain is
    one the program made (`Sane`, `ExactCounts`, no market has the number 0, the DEX account holds SOL), and no account
    is larger than Solana allows. -/
def NobodyStuck : Prop := ∀ (c : Chain) (pid dex mkt vault : Pubkey) (holders : List Pubkey),
  Sane c pid dex → ExactCounts c pid dex → VaultCovers c pid dex vault → vault = (Rec.Dex.readBytes
    (c.acctOrEmpty dex).data).vaultPda → tokens c vault < most →
  DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
  (∀ k, MarketOf c pid dex k → (marketAt c k).marketId ≠ 0) →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c pid dex mkt →
  ((marketAt c mkt).status = STATUS_WINDDOWN ∨ ((marketAt c mkt).status = STATUS_ACTIVE ∧ ¬ Young c (marketAt c mkt))) →
  holders.Nodup → (∀ p ∈ holders, PortfolioOf c pid dex p) →
  (∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) → p ∈ holders) →
  (∀ p ∈ holders, ∀ l ∈ positions c p, l.market ≠ mkt → (marketAt c l.market).status = STATUS_ACTIVE →
    Young c (marketAt c l.market)) →
  ∃ calls c', calls.length ≤ 2 + 3 * holders.length ∧ Unsigned pid c calls c' ∧
    MarketOf c' pid dex mkt ∧ (marketAt c' mkt).status = STATUS_RESOLVED ∧
    ∀ p, PortfolioOf c' pid dex p → ∀ l ∈ positions c' p, l.market ≠ mkt

end Percolator.Core.Audit.Exit
