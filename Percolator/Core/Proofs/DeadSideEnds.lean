import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.HistoryOps

/-! # A market without contracts opens again: anybody can clear what is left in it

If the closing of a broke position takes the last contract of a market, the holders on the other side keep units: a
claim to zero contracts. What such a position earned or lost before is booked when it is refreshed, and its locked money
becomes free when it is cleared. Until all units are gone, nobody can open a position there (`Fits`, sentence 17 of the
trade page). The goal: anybody can end that.

Issue #422. Close the `sorry`s. Allowed axioms: propext, Classical.choice, Quot.sound. No native_decide, no bv_decide.
To build on: `release`, `settle`, `clear`, `Holder`, `Move` (ExitRelease.lean) do the same for a market that winds down;
`nobody_left` below says when a side has no units. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

/-! ### Words -/

/-- An active market in which nobody has a contract. Both sides can still have units. -/
def NoContracts (m : Rec.Market) : Prop := m.status = STATUS_ACTIVE ∧ m.oiLong = 0 ∧ m.oiShort = 0

/-- `holders` are the portfolios with units in `mkt`. -/
def UnitHolders (c : Chain) (pid dex mkt : Pubkey) (holders : List Pubkey) : Prop :=
  holders.Nodup ∧ (∀ p ∈ holders, PortfolioOf c pid dex p) ∧
  ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) → p ∈ holders

/-- The market is active, its price is young, and no side has units: what `Fits` asks before a position is opened. -/
def Reopened (c : Chain) (mkt : Pubkey) : Prop :=
  let m := marketAt c mkt
  m.status = STATUS_ACTIVE ∧ Young c m ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0

/-- It winds down, because its buffer is empty. -/
def WindsDown (c : Chain) (mkt : Pubkey) : Prop :=
  (marketAt c mkt).status = STATUS_WINDDOWN ∧ (marketAt c mkt).buffer = 0

/-! ### Proved: the two ends -/

/-- A position in a market without contracts is worth no contract, so `ClearPosition` may close it. -/
theorem worthless {l : Rec.Leg} {m : Rec.Market} (none : NoContracts m) (units : sideUnits l m ≠ 0) :
    contracts l m = 0 := by
  have zero : sideContracts l m = 0 := by
    unfold sideContracts
    split
    · exact none.2.1
    · exact none.2.2
  unfold contracts
  rw [zero, ite_eq_right fun le => units (UInt64.le_antisymm le (UInt64.zero_le))]
  simp

/-- A side on which nobody has a position has no units. -/
theorem nobody_left {c : Chain} {pid dex mkt : Pubkey} (exact_ : ExactCounts c pid dex) (is : MarketOf c pid dex mkt)
    (none : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT) :
    (marketAt c mkt).rawBasisLong = 0 ∧ (marketAt c mkt).rawBasisShort = 0 := by
  obtain ⟨⟨ps, -, are, -, counted⟩, -⟩ := exact_
  obtain ⟨long, short, -⟩ := counted mkt is
  have sum_zero : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0 := by
    intro l all
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.sum_cons, all a (List.mem_cons_self ..), ih fun n m => all n (List.mem_cons_of_mem _ m)]
  have zero (side : UInt8) (open_ : SIDE_FLAT ≠ side) : heldIn c ps mkt (units side) = 0 := by
    unfold heldIn
    refine sum_zero fun n m => ?_
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
    refine sum_zero fun n m => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp m
    obtain ⟨inside, here⟩ := List.mem_filter.mp has
    refine ite_eq_right ?_
    rw [none p (are p mem) l inside (by simpa using here)]
    exact open_
  exact ⟨UInt64.toNat_inj.mp (long.symm.trans (zero _ (by decide))),
    UInt64.toNat_inj.mp (short.symm.trans (zero _ (by decide)))⟩

/-- **It plugs into sentence 17**: these two conditions of `Fits` hold for every trade in that market. -/
theorem fits_again {c : Chain} {mkt : Pubkey} (open_ : Reopened c mkt) (f : TradeText.Fill) (here : f.market = mkt) :
    (0 < f.bothOpen c → (f.m c).status = STATUS_ACTIVE) ∧
    (0 < f.bothOpen c → ((f.m c).oiLong = 0 → (f.m c).rawBasisLong = 0) ∧
      ((f.m c).oiShort = 0 → (f.m c).rawBasisShort = 0)) ∧
    (f.bothClose c < f.qty → (f.m c).status = STATUS_ACTIVE → Young c (f.m c)) := by
  subst here
  exact ⟨fun _ => open_.1, fun _ => ⟨fun _ => open_.2.2.1, fun _ => open_.2.2.2⟩, fun _ _ => open_.2.1⟩

/-! ### To prove -/

/-- Warm-up 1, one call: a refresh or Op 12 leaves a market without contracts without contracts, and it winds down only
    with an empty buffer. Hint: `positionsStay` if the position is not broke, `othersInTheMarket` if it is. -/
theorem stays_or_winds {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (mkt : Pubkey) (is : MarketOf r.c r.pid r.dex.key mkt) (none : NoContracts (marketAt r.c mkt)) :
    NoContracts (marketAt r.after mkt) ∨ WindsDown r.after mkt := by
  sorry

/-- Warm-up 2, one call: a settled position in a market without contracts can be cleared by anybody. Hint: `clear` in
    ExitRelease.lean, with `worthless` where it uses that the market winds down. -/
theorem clear_worthless {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p ∧ Headline.money c' p = Headline.money c p ∧
      NoContracts (marketAt c' mkt) := by
  sorry

/-- Warm-up 3, one holder: at most two calls. Hint: `settle`, then `clear_worthless` if a position is left. `settle`
    does not say which call it made, so take its proof and add `stays_or_winds`. -/
theorem one_holder {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  sorry

/-- **A market without contracts opens again.** In every history: if an active market with a young price has no contract
left, at most two calls for each portfolio with units there, in one slot, signed by nobody, clear them all, and
positions can be opened there again; or the market winds down, because a loss there emptied its buffer. No holder loses
money to it, except what the prices took already (`lossNow`).
ASSUMED, as in `NobodyStuckEver`: nobody but the program can sign for the vault, it holds fewer than 2^64 - 1 tokens, no
account is larger than Solana allows, and the OTHER active markets of these holders have a young price.
WARNING: a holder who is broke is closed by Op 12, in other markets too, and that can wind those down. -/
def MarketOpensAgain : Prop := ∀ (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  Headline.OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  MarketOf c dep.progId dex mkt → NoContracts (marketAt c mkt) → Young c (marketAt c mkt) →
  UnitHolders c dep.progId dex mkt holders → (∀ p ∈ holders, OthersAreYoung c mkt p) →
  ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
    (Reopened c' mkt ∨ WindsDown c' mkt) ∧
    ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p

theorem marketOpensAgain : MarketOpensAgain := by
  sorry

end Percolator.Core.Proofs.DeadSideEnds
