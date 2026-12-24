import Percolator.Core.Audit.Never
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Proofs.WithdrawSane

/-! # Everybody can take their money out at the same time

`WorksWithoutPositions` says that one owner can take their free money out. The goal: all of them can, one after the
other in the same slot, in any order, and the last one is still paid in full.

Issue #428. Close the five `sorry`s. Allowed axioms: propext, Classical.choice, Quot.sound. No native_decide, no
bv_decide. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)

/-! ### Words -/

/-- The free money of a portfolio. -/
def free (c : Chain) (p : Pubkey) : Nat := (portfolioAt c p).capital.toNat
/-- No position is open. An unpaid gain of a closed one may be left; it stays booked. -/
def NoOpenPosition (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side = SIDE_FLAT

/-- Portfolios, each with the token account that its owner names for the money. -/
abbrev Leavers := List (Pubkey × Pubkey)
/-- Those who have free money. The program refuses to pay out 0. -/
def asking (c : Chain) (leavers : Leavers) : Leavers := leavers.filter fun l => decide (free c l.1 ≠ 0)
/-- What all of them together have sent to the account `k`. -/
def paidTo (c : Chain) (leavers : Leavers) (k : Pubkey) : Nat :=
  ((leavers.filter fun l => decide (l.2 = k)).map fun l => free c l.1).sum

/-- One successful withdrawal after the other, in one slot, each the only instruction of its transaction: for each
portfolio of the list its owner, and nobody else, signs for all of its free money, to the account next to it. -/
inductive Leave (pid dex : Pubkey) : Chain → Leavers → Chain → Prop where
  | done (c : Chain) : Leave pid dex c [] c
  | step {p to : Pubkey} {rest : Leavers} {c' : Chain} (d : Withdraw.Call) (mine : d.pid = pid) (here : d.dex.key = dex)
      (whose : d.pfl.key = p) (into : d.dest.key = to) (signs : d.sg = [(portfolioAt d.c p).owner])
      (all : d.amount = (portfolioAt d.c p).capital) (ok : d.ok) (more : Leave pid dex d.after rest c') :
      Leave pid dex d.c ((p, to) :: rest) c'

/-- ASSUMED of the token of the DEX, as it is on Solana: the mint is a mint with the decimals that the DEX noted when
it was made, the vault is no program, and no account is larger than Solana allows. -/
structure TokenInOrder (c : Chain) (dex : Pubkey) : Prop where
  mint : let m := c.acctOrEmpty (dexAt c dex).quoteMint
    m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧
    byteArrayRead m.data 44 = (dexAt c dex).decimals
  vault : (c.acctOrEmpty (vaultOf c dex)).executable = false
  sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- The account `to` can receive the money of the portfolio `p`: a token account of the DEX's mint that is not frozen,
not the vault and no wrapped SOL account. It need not belong to the owner, and several owners can name the same one.
The withdrawal names seven accounts, and they must differ.
WARNING: so a withdrawal is always refused for a portfolio whose owner is the key of the mint itself. -/
structure CanReceive (c : Chain) (dex p to : Pubkey) : Prop where
  token : (c.acctOrEmpty to).isInitSplTokenV1 ∧ (c.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
    (c.acctOrEmpty to).splIsNative = 0
  lives : (c.acctOrEmpty to).lamports ≠ 0 ∧ (c.acctOrEmpty to).executable = false
  differ : [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vaultOf c dex, splTokenProgId].Nodup

/-! ### The goal -/

/-- **Everybody can take their money out at the same time.** Whatever anybody did before: take any portfolios of one
DEX without an open position, in any order. If each owner signs one withdrawal of all their free money, every one of
them succeeds, also the last. Each account gets exactly the free money of those who named it, the vault pays exactly
that, no free and no locked money is left in these portfolios, and no other account changes.
Who has no free money needs no call, and nothing is asked of the account that they name.
ASSUMED: only the program signs for the vault; `TokenInOrder`; `CanReceive`; and each account has room for the sum that
it gets. (On Solana it always has: all tokens of a mint together are a 64 bit number.)
WARNING: if the DEX was made with `allowFreeze`, the issuer of the token can freeze the vault, and then nobody is paid.
The histories of `Reached` have no freezing. -/
def EverybodyCanLeave : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (leavers : Leavers),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → (leavers.map (·.1)).Nodup →
  (∀ l ∈ leavers, PortfolioOf c dep.progId dex l.1 ∧ NoOpenPosition c l.1) →
  (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
  ∃ c', Leave dep.progId dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
    tokens c' (vaultOf c dex) + (leavers.map fun l => free c l.1).sum = tokens c (vaultOf c dex) ∧
    (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
    ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vaultOf c dex →
      c'.acctOrEmpty k = c.acctOrEmpty k

/-! ### Step 1: the vault is at the address that the DEX can sign for -/

/-- In every history the address of a vault is the one for the bump that its DEX stores.
Hint: induction over the history, like `HistoryMoney.money_reached`. `InitDex.ExactlyThisDex` gives it for a new DEX,
`Never.ADexStays` keeps it. -/
theorem vault_address {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump := by
  sorry

/-- Proved: what `Payment.VaultReady` asks of the address. -/
theorem address_ready {pid dex vault : Pubkey} {bump : UInt8}
    (at_ : CanonicalBump (InitDex.vaultSeeds dex) pid vault bump) :
    ConcreteIsOffCurvePda vault ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes vault := by
  have spec := tryFindPda_some_spec _ _ (show tryFindPda (InitDex.vaultSeeds dex) (pubkeyToBytes pid) = _ from at_)
  refine ⟨?_, spec.2.2.1.symm⟩
  have off := spec.2.2.2.2.1
  change (!ed25519IsOnCurve vault) = true
  rw [ed25519IsOnCurve_eq_isOnCurveBytes]
  exact off

/-! ### Step 2: one withdrawal -/

/-- What a withdrawal needs of the chain, and keeps. It does not ask for `Reached`: a withdrawal is signed, and the
signer of an `Attempt` need not be one that `dep` allows. -/
structure Payable (c : Chain) (pid dex vault : Pubkey) : Prop where
  dexIs : DexOf c pid dex
  named : vaultOf c dex = vault
  sane : Sane c pid dex
  backed : VaultCovers c pid dex vault
  usable : Headline.VaultUsable c dex
  lives : (c.acctOrEmpty vault).lamports ≠ 0
  address : CanonicalBump (InitDex.vaultSeeds dex) pid vault (dexAt c dex).vaultBump
  order : TokenInOrder c dex

/-- Hint: `Never.staysSane`; the lamports are in `HistoryMoney.Safe` (`HistoryMoney.money_reached`). -/
theorem payable {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (only : OnlyItSigns dep (vaultOf c dex)) (order : TokenInOrder c dex) :
    Payable c dep.progId dex (vaultOf c dex) := by
  sorry

/-- Without an open position nothing is locked and no margin is needed. Hint: `Sane`, there `SumsExact`. -/
theorem nothing_locked {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (closed : NoOpenPosition c p) : (portfolioAt c p).totalLockedMm = 0 ∧ (portfolioAt c p).totalIm = 0 := by
  sorry

/-- One owner leaves, and the chain is as ready for the next one as before. Hint: build the call with the accounts
`[dex, p, owner, to, mint, vault, token program]`; `Withdraw.worksWithoutPositions`, then the sentences 4 to 8 of
`Audit/WithdrawCollateral.lean`. -/
theorem one_leaves {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) (some_ : free c p ≠ 0)
    (can : CanReceive c dex p to) (room : tokens c to + free c p < 2 ^ 64) :
    ∃ d : Withdraw.Call, d.c = c ∧ d.pid = pid ∧ d.dex.key = dex ∧ d.pfl.key = p ∧ d.dest.key = to ∧
      d.sg = [(portfolioAt c p).owner] ∧ d.amount = (portfolioAt c p).capital ∧ d.ok ∧
      Payable d.after pid dex vault ∧ d.after.slot = c.slot ∧
      tokens d.after to = tokens c to + free c p ∧ tokens d.after vault + free c p = tokens c vault ∧
      portfolioAt d.after p = { portfolioAt c p with capital := 0 } ∧ positions d.after p = positions c p ∧
      ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  sorry

/-! ### Step 3: all of them -/

/-- Hint: induction over the list, from a `Payable` chain, with `one_leaves`. Of the sum that an account
gets, less is left to come after each step, so its room lasts. -/
theorem everybodyCanLeave : EverybodyCanLeave := by
  sorry

end Percolator.Core.Proofs.EverybodyOut
