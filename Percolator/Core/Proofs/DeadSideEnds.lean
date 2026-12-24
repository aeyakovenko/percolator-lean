import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow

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

theorem stays_or_winds_held {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (mkt : Pubkey) (none : NoContracts (marketAt r.c mkt))
    {l : Rec.Leg} (inside : l ∈ r.mine) (here : l.market = mkt) :
    NoContracts (marketAt r.after mkt) ∨ WindsDown r.after mkt := by
  have toClose : r.Broke l → r.isClose := by
    intro _
    have h_use : r.isRefresh → ¬r.Broke l := fun (x_0 : r.isRefresh) =>
      PortfolioMoney.brokeIsRefused r x_0 h l inside
    have h_lem := @Proofs.PortfolioMoney.othersInTheMarket
    have h_lem_1 := @UInt64.toNat_inj
    subst here
    simp_all only [not_true_eq_false, imp_false, PortfolioText.OthersInTheMarket, OnlyMoneyAndSides,
      Call.m, STATUS_WINDDOWN, ne_eq, STATUS_ACTIVE, NoContracts, false_or]
  have stay : ¬r.Broke l → OnlyMoneyMoved (r.m l) (marketAt r.after l.market) :=
    by
    intro _
    have h_use := Proofs.PortfolioThen.positionsStay r which h
    have h_lem := @Proofs.PortfolioMoney.othersInTheMarket
    have h_lem_1 := @UInt64.toNat_inj
    subst here
    obtain ⟨left, right⟩ := h_use
    (grind [NoContracts, WindsDown, Call.m, OnlyMoneyMoved, STATUS_ACTIVE, STATUS_WINDDOWN,
        Audit.PortfolioText.OthersInTheMarket, Audit.PortfolioText.PositionsStay,
        Audit.PortfolioText.BrokeIsRefused, OnlyMoneyAndSides,
        Proofs.PortfolioMoney.othersInTheMarket, UInt64.toNat_inj])
  by_cases h_case_7 : r.Broke l
  · have h_lem := @Proofs.PortfolioMoney.othersInTheMarket
    have h_lem_1 := @UInt64.toNat_inj
    subst here
    have fwd : r.isClose := toClose h_case_7
    (grind [NoContracts, WindsDown, Call.m, OnlyMoneyMoved, STATUS_ACTIVE, STATUS_WINDDOWN,
        Audit.PortfolioText.OthersInTheMarket, Audit.PortfolioText.PositionsStay,
        Audit.PortfolioText.BrokeIsRefused, OnlyMoneyAndSides,
        Proofs.PortfolioMoney.othersInTheMarket, UInt64.toNat_inj])
  · have h_lem := @Proofs.PortfolioMoney.othersInTheMarket
    have h_lem_1 := @UInt64.toNat_inj
    subst here
    have fwd : OnlyMoneyMoved (r.m l) (marketAt (Attempt.after r) l.market) := stay h_case_7
    (grind [NoContracts, WindsDown, Call.m, OnlyMoneyMoved, STATUS_ACTIVE, STATUS_WINDDOWN,
        Audit.PortfolioText.OthersInTheMarket, Audit.PortfolioText.PositionsStay,
        Audit.PortfolioText.BrokeIsRefused, OnlyMoneyAndSides,
        Proofs.PortfolioMoney.othersInTheMarket, UInt64.toNat_inj])

/-- Warm-up 1, one call: a refresh or Op 12 leaves a market without contracts without contracts, and it winds down only
    with an empty buffer. Hint: `positionsStay` if the position is not broke, `othersInTheMarket` if it is. -/
theorem stays_or_winds {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (mkt : Pubkey) (is : MarketOf r.c r.pid r.dex.key mkt) (none : NoContracts (marketAt r.c mkt)) :
    NoContracts (marketAt r.after mkt) ∨ WindsDown r.after mkt := by
  have only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have h_use := (Proofs.PortfolioRan.onlyTheseAccounts r which h.1).1
    have h_lem := @stays_or_winds_held
    have h_lem_1 := @List.Perm.mem_iff.{0}
    have h_lem_2 := @List.mem_cons.{0}
    have h_lem_3 := @List.mem_map.{0, 0}
    simp_all only [NoContracts, marketAt, and_imp, List.mem_cons, implies_true, List.mem_map]
  have whole :
    PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      (r.markets.map (·.key)).Perm (r.mine.map (·.market)) :=
    by
    have h_use := Proofs.PortfolioRan.wholePortfolio r which h
    have h_lem := @stays_or_winds_held
    have h_lem_1 := @List.Perm.mem_iff.{0}
    have h_lem_2 := @List.mem_cons.{0}
    have h_lem_3 := @List.mem_map.{0, 0}
    simp_all only [NoContracts, marketAt, and_imp, List.mem_cons, implies_true, List.mem_map,
      and_self]
  have notP : mkt ≠ r.portfolio.key := by
    have h_use := is.2.1
    have h_use_1 := whole.1.2.1
    have h_lem := @stays_or_winds_held
    have h_lem_1 := @List.Perm.mem_iff.{0}
    have h_lem_2 := @List.mem_cons.{0}
    have h_lem_3 := @List.mem_map.{0, 0}
    simp_all only [NoContracts, marketAt, Rec.Market.size, UInt64.reduceToNat,
      Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      and_imp, List.mem_cons, implies_true, List.mem_map, ne_eq]
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right_1⟩ := whole
    obtain ⟨left_2, right⟩ := right
    have fwd :
      Membership.mem (γ := List Pubkey)
          (List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets) mkt ↔
        Membership.mem (γ := List Pubkey) (List.map (fun (x : Rec.Leg) => x.market) r.mine) mkt :=
      List.Perm.mem_iff right_1
    simp_all only [List.mem_map]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use_1 (by decide)
  have h_use :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ r.portfolio.key :: List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets →
        (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
    r.after_of_onlyChanges h.1 only
  by_cases h_case_19 : ∃ l ∈ r.mine, l.market = mkt
  · have h_lem := @stays_or_winds_held
    have h_lem_1 := @List.Perm.mem_iff.{0}
    have h_lem_2 := @List.mem_cons.{0}
    have h_lem_3 := @List.mem_map.{0, 0}
    simp_all only [NoContracts, marketAt, ne_eq, not_or, not_exists, not_and, and_imp,
      List.mem_cons, implies_true, List.mem_map, not_false_eq_true]
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right_1⟩ := whole
    obtain ⟨w, h_1⟩ := h_case_19
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_2⟩ := h_1
    subst right_2
    (grind [NoContracts, marketAt, stays_or_winds_held, List.Perm.mem_iff, List.mem_cons,
        List.mem_map])
  · have h_lem := @stays_or_winds_held
    have h_lem_1 := @List.Perm.mem_iff.{0}
    have h_lem_2 := @List.mem_cons.{0}
    have h_lem_3 := @List.mem_map.{0, 0}
    simp_all only [NoContracts, marketAt, ne_eq, not_or, not_exists, not_and, and_imp,
      List.mem_cons, implies_true, List.mem_map, not_false_eq_true]
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right_1⟩ := whole
    obtain ⟨left_2, right⟩ := right
    have fwd :
      Membership.mem (γ := List Pubkey)
          (List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets) mkt ↔
        Membership.mem (γ := List Pubkey) (List.map (fun (x : Rec.Leg) => x.market) r.mine) mkt :=
      List.Perm.mem_iff right_1
    simp_all only [List.mem_map, not_false_eq_true]
    (grind [NoContracts, marketAt, stays_or_winds_held, List.Perm.mem_iff, List.mem_cons,
        List.mem_map])

theorem clear_nodup {mkt p : Pubkey} (ne : mkt ≠ p) :
    ([writable mkt, writable p].map TxAccMeta.key).Nodup := by
  have h_lem := @List.nodup_cons.{0}
  have h_lem_1 := @List.mem_singleton.{0}
  simp_all only [ne_eq, List.nodup_cons, implies_true, List.mem_cons, List.not_mem_nil, or_false,
    writable, List.map_cons, List.map_nil, or_self, not_false_eq_true, List.nodup_nil, and_self]

theorem clear_fits {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) :
    AgaveTxBounds c [writable mkt, writable p] [] ⟨#[IxOp.clearDeadLeg]⟩ := by
  have ne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := h.is.2.1
    have h_lem := @ConstructiveChainAuto.LocalTxSetup.mk
    have h_lem_1 := @clear_nodup
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, MAX_TX_ACCOUNTS, PACKET_DATA_SIZE, ne_eq,
      List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have h_use :
    ∀ {x_0 : Chain} {x_1 : List TxAccMeta} {x_2 : List Pubkey} {x_3 : ByteArray},
      ConstructiveChainAuto.LocalTxSetup x_0 x_1 x_2 x_3 pid → AgaveTxBounds x_0 x_1 x_2 x_3 :=
    ConstructiveChainAuto.LocalTxSetup.bounds (progId := pid)
  have h_use_1 := h.ready.sizes
  have h_lem := @ConstructiveChainAuto.LocalTxSetup.mk
  have h_lem_1 := @clear_nodup
  have fwd : (List.map TxAccMeta.key [writable mkt, writable p]).Nodup := clear_nodup ne
  simp_all only [ne_eq, MAX_TX_ACCOUNTS, PACKET_DATA_SIZE, List.map_cons, List.map_nil,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
    and_self, and_true, or_self]
  have fwd : (List.map TxAccMeta.key [writable mkt, writable p]).Nodup := clear_nodup ne
  simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
    List.not_mem_nil, or_self, List.nodup_nil, and_self]
  apply @h_use
  apply @h_lem
  · intro m a
    simp_all only [List.mem_cons, List.not_mem_nil, or_false]
  · simp_all only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff]
  · decide
  ·
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]

theorem clear_opcode :
    (0 : UInt64).toNat < (⟨#[IxOp.clearDeadLeg]⟩ : ByteArray).size ∧
      byteArrayRead ⟨#[IxOp.clearDeadLeg]⟩ 0 = IxOp.clearDeadLeg := by
  simp_all only [UInt64.toNat_zero, IxOp.clearDeadLeg, byteArrayRead]
  decide

def clearCall {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) : Audit.ClearPosition.Call :=
  { c := c, pid := pid, sg := [], ix := ⟨#[IxOp.clearDeadLeg]⟩, metas := [writable mkt, writable p],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _,
    fits := clear_fits h is, opcode := clear_opcode,
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }

theorem sideUnits_ne_zero {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt)
    (open_ : l.side ≠ SIDE_FLAT) : sideUnits l (marketAt c mkt) ≠ 0 := by
  have one : (positions c p).filter (·.market = mkt) = [l] :=
    by
    have h_use := Exit.one_here h.ready.sane is h.is inside here
    have h_lem := @UInt64.toNat_inj
    subst here
    simp_all only [SIDE_FLAT, ne_eq]
  have sides :
    (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) :=
    by
    have h_use := (h.ready.sane.2.1 p h.is).2.2.2 l inside
    have h_lem := @UInt64.toNat_inj
    subst here
    simp_all only [SIDE_FLAT, ne_eq, not_false_eq_true, true_or, SIDE_LONG, SIDE_SHORT, false_or,
      false_iff, forall_const, Nat.reducePow, true_and, or_true, and_self]
  have bounds :
    heldIn c [p] mkt (units SIDE_LONG) ≤ (marketAt c mkt).rawBasisLong.toNat ∧
      heldIn c [p] mkt (units SIDE_SHORT) ≤ (marketAt c mkt).rawBasisShort.toNat :=
    by
    have h_use :
      [p].Nodup →
        (∀ (p_1 : Pubkey), p_1 ∈ [p] → PortfolioOf c pid dex p_1) →
          have m := marketAt c mkt;
          heldIn c [p] mkt (units SIDE_LONG) ≤ m.rawBasisLong.toNat ∧
            heldIn c [p] mkt (units SIDE_SHORT) ≤ m.rawBasisShort.toNat ∧
              (heldIn c [p] mkt fun (x : Rec.Leg) => x.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
                (heldIn c [p] mkt fun (l : Rec.Leg) => if l.side = SIDE_FLAT then 0 else 1) ≤
                  m.activeLegs.toNat :=
      fun (x_0 : [p].Nodup) (x_1 : ∀ (p_1 : Pubkey), p_1 ∈ [p] → PortfolioOf c pid dex p_1) =>
      h.ready.sane.left [p] x_0 x_1 mkt is
    have h_use_1 := h.is
    have h_lem := @List.nodup_cons.{0}
    have h_lem_1 := @List.mem_singleton.{0}
    have h_lem_2 := @UInt64.toNat_inj
    subst here
    simp_all only [SIDE_FLAT, ne_eq, SIDE_LONG, SIDE_SHORT, false_or, false_iff, List.nodup_cons,
      implies_true, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
      and_self, heldIn, List.map_cons, units, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, ↓reduceIte, forall_const]
  have h_lem := @UInt64.toNat_inj
  subst here
  simp_all only [SIDE_FLAT, ne_eq, SIDE_LONG, SIDE_SHORT, false_or, false_iff, heldIn,
    List.map_cons, units, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, sideUnits,
    beq_iff_eq]
  obtain ⟨left, right⟩ := sides
  obtain ⟨left_1, right_1⟩ := bounds
  apply Not.intro
  intro a
  (grind [sideUnits, heldIn, units, UInt64.toNat_inj, SIDE_LONG, SIDE_SHORT, SIDE_FLAT])

theorem clear_ok {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    (clearCall h is).ok := by
  have ne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := h.is.2.1
    subst here
    simp_all only [ne_eq, Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, NoContracts, Rec.Market.size, UInt64.reduceToNat]
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right⟩ := right
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have c0 : contracts l (marketAt c mkt) = 0 :=
    by
    have h_lem := @worthless
    have h_lem_1 := @sideUnits_ne_zero
    subst here
    simp_all only [ne_eq, NoContracts, and_imp]
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right⟩ := right
    (grind [worthless, sideUnits_ne_zero, clearCall, Audit.ClearPosition.ItWorks,
        Audit.ClearPosition.OnlyDeadOrWindingDown, Audit.ClearPosition.Call.m,
        Audit.ClearPosition.Call.dex, Audit.ClearPosition.Call.h, NoContracts, Attempt.accountAt,
        Attempt.account, metaIsWritable, writable])
  have entry : l.entryK = index (marketAt c mkt) l.side :=
    by
    have h_use := legs l inside
    subst here
    simp_all only [ne_eq, false_implies, not_false_eq_true, forall_const, true_and, NoContracts]
  have h_use := Proofs.ClearPosition.itWorks (clearCall h is) l vault
  have h_use_1 := h.ready.sane
  have h_use_2 := h.ready.backed
  have h_use_3 := h.is
  have h_use_4 := h.is.2.2.2
  have h_use_5 := is
  subst here h_use_4
  simp_all only [ne_eq, NoContracts, clearCall, writable, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, ClearPosition.Call.mkt, Attempt.account, Attempt.accountAt,
    Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil, metaIsWritable, List.any_cons, BEq.rfl,
    Bool.and_self, Bool.and_true, List.any_nil, Bool.or_false, Bool.true_or, ClearPosition.Call.pfl,
    Fin.val_one, List.getElem_cons_succ, Bool.or_true, ClearPosition.Call.dex, ClearPosition.Call.h,
    ClearPosition.OnlyDeadOrWindingDown, not_false_eq_true, ClearPosition.Call.m, true_and, and_imp,
    forall_const]
  obtain ⟨left, right⟩ := none
  obtain ⟨left_1, right⟩ := right
  apply h_use
  · exact h_use_1
  · exact h_use_2
  · exact h_use_3
  · decide
  · exact is
  · rfl
  · apply Or.inr
    apply And.intro
    · exact left
    · exact c0

theorem clear_worthless_outside {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    ∀ k ∉ [mkt, p], (clearCall h is).after.acctOrEmpty k = c.acctOrEmpty k := by
  intro k
  intro _
  have keys : (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p :=
    by
    have h_lem := @Attempt.after_of_onlyChanges
    rename_i a
    simp_all only [clearCall, writable, List.mem_cons, List.not_mem_nil, or_false, not_or,
      ClearPosition.Call.mkt, ClearPosition.Call.pfl]
    obtain ⟨left, right⟩ := a
    apply And.intro
    · rfl
    · rfl
  have only : (clearCall h is).OnlyChanges [(clearCall h is).mkt.key, (clearCall h is).pfl.key] :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.2.2.2.2.1
    have h_lem := @Attempt.after_of_onlyChanges
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  have h_use := done.1
  have h_lem := @Attempt.after_of_onlyChanges
  rename_i a
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  obtain ⟨left, right⟩ := a
  obtain ⟨left_1, right_1⟩ := keys
  apply @h_lem
  · simp_all only
  · exact only
  · simp_all only [List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true]

theorem clear_worthless_mkt_iff {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) (k : Pubkey) :
    MarketOf (clearCall h is).after pid dex k ↔ MarketOf c pid dex k := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst h_use
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, ClearPosition.Call.pfl,
      ClearPosition.Call.dex, portfolioAt]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.1
    simp_all only [MarketOf, marketAt, and_self, and_true]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    rfl
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.2.1
    simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, and_self, and_true]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := mkt'
    obtain ⟨left_2, right_2⟩ := h_use
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    rfl
  have diff : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat :=
    by
    simp_all only [MarketOf, Rec.Market.size, UInt64.reduceToNat, marketAt, PortfolioOf,
      Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      portfolioAt, ne_eq]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := mkt'
    obtain ⟨left_2, right_2⟩ := pfl'
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    decide
  have out : k ≠ mkt → k ≠ p → (clearCall h is).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    intro _
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @List.mem_cons.{0}
    have h_lem_1 := @List.not_mem_nil.{0}
    have fwd : ¬Membership.mem (γ := List Pubkey) [] mkt := List.not_mem_nil
    have fwd_1 : ¬Membership.mem (γ := List Chain) [] c := List.not_mem_nil
    have fwd_2 : ¬Membership.mem (γ := List Pubkey) [] p := List.not_mem_nil
    have fwd_3 : ¬Membership.mem (γ := List Pubkey) [] dex := List.not_mem_nil
    have fwd_4 : ¬Membership.mem (γ := List Pubkey) [] k := List.not_mem_nil
    have fwd_5 : ¬Membership.mem (γ := List Pubkey) [] vault := List.not_mem_nil
    have fwd_6 : ¬Membership.mem (γ := List Pubkey) [] pid := List.not_mem_nil
    simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, or_false, not_or, and_imp, List.mem_cons,
      implies_true, List.not_mem_nil, not_false_eq_true]
  have h_use := is
  have h_use_1 := h.is
  by_cases h_case_14 : k = mkt
  · by_cases h_case_15 : k = p
    · subst h_case_14 h_case_15
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        MarketOf, marketAt, PortfolioOf, portfolioAt, false_and, and_false]
    · subst h_case_14
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        PortfolioOf, portfolioAt, MarketOf, marketAt, not_true_eq_false, forall_const,
        false_implies, and_self]
  · by_cases h_case_15 : k = p
    · subst h_case_15
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        MarketOf, marketAt, PortfolioOf, not_false_eq_true, portfolioAt, not_true_eq_false,
        false_implies, imp_self, true_and, and_congr_right_iff]
      intro a a_1
      simp_all only [not_true_eq_false]
    · have fwd : (Attempt.after (clearCall h is)).acctOrEmpty k = c.acctOrEmpty k :=
        out h_case_14 h_case_15
      simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
        Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, not_false_eq_true, imp_self]

theorem clear_worthless_pfl_iff {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) (k : Pubkey) :
    PortfolioOf (clearCall h is).after pid dex k ↔ PortfolioOf c pid dex k := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst h_use
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, ClearPosition.Call.pfl,
      ClearPosition.Call.dex, portfolioAt]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.1
    simp_all only [MarketOf, marketAt, and_self, and_true]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    rfl
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.2.1
    simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, and_self, and_true]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := mkt'
    obtain ⟨left_2, right_2⟩ := h_use
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    rfl
  have diff : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat :=
    by
    simp_all only [MarketOf, Rec.Market.size, UInt64.reduceToNat, marketAt, PortfolioOf,
      Rec.Portfolio.accountSize, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      portfolioAt, ne_eq]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := mkt'
    obtain ⟨left_2, right_2⟩ := pfl'
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    decide
  have out : k ≠ mkt → k ≠ p → (clearCall h is).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    intro _
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @List.mem_cons.{0}
    have h_lem_1 := @List.not_mem_nil.{0}
    have fwd : ¬Membership.mem (γ := List Pubkey) [] k := List.not_mem_nil
    have fwd_1 : ¬Membership.mem (γ := List Pubkey) [] dex := List.not_mem_nil
    have fwd_2 : ¬Membership.mem (γ := List Pubkey) [] vault := List.not_mem_nil
    have fwd_3 : ¬Membership.mem (γ := List Pubkey) [] mkt := List.not_mem_nil
    have fwd_4 : ¬Membership.mem (γ := List Pubkey) [] p := List.not_mem_nil
    have fwd_5 : ¬Membership.mem (γ := List Chain) [] c := List.not_mem_nil
    have fwd_6 : ¬Membership.mem (γ := List Pubkey) [] pid := List.not_mem_nil
    simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
      Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, or_false, not_or, and_imp, List.mem_cons,
      implies_true, List.not_mem_nil, not_false_eq_true]
  have h_use := is
  have h_use_1 := h.is
  by_cases h_case_32 : k = mkt
  · by_cases h_case_33 : k = p
    · subst h_case_32 h_case_33
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        MarketOf, marketAt, PortfolioOf, portfolioAt, false_and, and_false]
    · subst h_case_32
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        PortfolioOf, portfolioAt, MarketOf, marketAt, not_true_eq_false, forall_const,
        false_implies, false_and, and_false]
  · by_cases h_case_33 : k = p
    · subst h_case_33
      simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
        MarketOf, marketAt, PortfolioOf, not_false_eq_true, portfolioAt, not_true_eq_false,
        false_implies, imp_self, and_self]
    · have fwd : (Attempt.after (clearCall h is)).acctOrEmpty k = c.acctOrEmpty k :=
        out h_case_32 h_case_33
      simp_all only [MarketOf, marketAt, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul,
        Nat.reducePow, Nat.add_mod_mod, portfolioAt, ne_eq, not_false_eq_true, imp_self]

theorem clear_worthless_ready {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Ready (clearCall h is).after pid dex vault := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    subst h_use
    simp_all only [ne_eq, writable, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_self, not_false_eq_true, List.nodup_nil, and_self, implies_true,
      MarketOf, clearCall, or_false, not_or, and_imp, ClearPosition.Call.mkt,
      ClearPosition.Call.pfl, ClearPosition.Call.dex]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have notVault : vault ∉ [mkt, p] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil,
      and_self, and_true, MarketOf, not_or, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right⟩ := right
    (grind [clear_nodup, clear_worthless_outside, MarketOf, PortfolioOf])
  have counts : ExactCounts (clearCall h is).after pid dex :=
    by
    have h_use := Proofs.Exact.clear_keeps (clearCall h is) done
    have h_use_1 := h.ready.exact
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    apply h_use
    exact h_use_1
  have booked : MoneyBooked pid dex vault [mkt, p] c (clearCall h is).after :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.1
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    apply h_use
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
  have sane' : Sane (clearCall h is).after pid dex :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.2.2.2.2.2.2
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true,
      MarketOf, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
    have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
    simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
      List.not_mem_nil, or_self, List.nodup_nil, and_self]
    exact h_use
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (clear_worthless_mkt_iff h is done mkt).mpr is
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, ne_eq,
      List.map_cons, List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self,
      and_true, and_imp]
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (clear_worthless_pfl_iff h is done p).mpr h.is
    have h_lem := @clear_nodup
    have h_lem_1 := @clear_worthless_outside
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, PortfolioOf,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons,
      List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true, and_imp]
  have h_use :
    ∀ {x_0 : List Pubkey} {x_1 : Chain},
      x_0.Nodup →
        (∀ (k : Pubkey), k ∈ x_0 → MarketOf c pid dex k ∨ PortfolioOf c pid dex k) →
          (∀ (k : Pubkey), ¬k ∈ x_0 → x_1.acctOrEmpty k = c.acctOrEmpty k) →
            (∀ (k : Pubkey),
                k ∈ x_0 → (x_1.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) →
              Sane x_1 pid dex →
                ExactCounts x_1 pid dex →
                  MoneyBooked pid dex vault x_0 c x_1 → Ready x_1 pid dex vault :=
    h.ready.step
  have h_use_1 := is
  have h_use_2 := h.is
  have h_lem := @clear_nodup
  have h_lem_1 := @clear_worthless_outside
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MarketOf, PortfolioOf,
    UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, List.map_cons,
    List.map_nil, List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true, and_imp]
  obtain ⟨left, right⟩ := keys
  obtain ⟨left_1, right_1⟩ := notVault
  obtain ⟨left_2, right_2⟩ := mkt'
  obtain ⟨left_3, right_3⟩ := pfl'
  obtain ⟨left_4, right_4⟩ := h_use_1
  obtain ⟨left_5, right_5⟩ := h_use_2
  obtain ⟨left_6, right⟩ := right
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_3⟩ := right_3
  obtain ⟨left_9, right_4⟩ := right_4
  obtain ⟨left_10, right_5⟩ := right_5
  obtain ⟨left_11, right_2⟩ := right_2
  obtain ⟨left_12, right_3⟩ := right_3
  obtain ⟨left_13, right_4⟩ := right_4
  obtain ⟨left_14, right_5⟩ := right_5
  subst left_4 right_4
  have fwd : (List.map TxAccMeta.key [writable vault, writable p]).Nodup := clear_nodup right_1
  have fwd_1 : (List.map TxAccMeta.key [writable vault, writable mkt]).Nodup := clear_nodup left_1
  simp_all only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_false_eq_true,
    List.not_mem_nil, or_self, List.nodup_nil, and_self]
  (grind [clear_nodup, clear_worthless_outside, MarketOf, PortfolioOf])

theorem clear_worthless_calm {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) (done : (clearCall h is).Happened)
    (k : Pubkey) (isK : MarketOf c pid dex k) :
    Calm (marketAt c k) (marketAt (clearCall h is).after k) := by
  have ne : mkt ≠ p := by
    have h_use := is.2.1
    have h_use_1 := h.is.2.1
    have h_lem := @Calm.refl
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, Calm, true_or, index, implies_true,
      and_self, ne_eq]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have neP : k ≠ p := by
    have h_use := isK.2.1
    have h_use_1 := h.is.2.1
    have h_lem := @Calm.refl
    simp_all only [ne_eq, Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, Calm, true_or, index,
      implies_true, and_self]
    apply Not.intro
    intro a
    subst a
    simp_all only
    exact absurd h_use (by decide)
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    have h_lem := @Calm.refl
    simp_all only [clearCall, writable, ne_eq, Calm, true_or, index, implies_true, and_self,
      ClearPosition.Call.m, ClearPosition.Call.mkt, marketAt, ClearPosition.Call.m']
    apply And.intro
    · rfl
    · rfl
  have same :
    (clearCall h is).m'.markPrice = (clearCall h is).m.markPrice ∧
      (clearCall h is).m'.lastOracleSlot = (clearCall h is).m.lastOracleSlot ∧
        (clearCall h is).m'.maxStaleness = (clearCall h is).m.maxStaleness ∧
          (clearCall h is).m'.marketId = (clearCall h is).m.marketId ∧
            (clearCall h is).m'.status = (clearCall h is).m.status ∧
              (clearCall h is).m'.kLong = (clearCall h is).m.kLong ∧
                (clearCall h is).m'.kShort = (clearCall h is).m.kShort :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    have h_lem := @Calm.refl
    obtain ⟨left, right⟩ := m_eq
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_1
    obtain ⟨left_2, right_1⟩ := right_1
    (grind [Audit.ClearPosition.OthersKeepTheirs, Calm.refl, Calm, index, marketAt])
  have out : k ≠ mkt → (clearCall h is).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @Calm.refl
    simp_all only [ne_eq, marketAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
      Calm, true_or, index, implies_true, and_self, not_false_eq_true]
  by_cases h_case_15 : k = mkt
  · have h_lem := @Calm.refl
    subst h_case_15
    simp_all only [ne_eq, not_false_eq_true, Calm, true_or, index, implies_true, and_self, marketAt,
      not_true_eq_false, false_implies]
  · have h_lem := @Calm.refl
    have fwd : (Attempt.after (clearCall h is)).acctOrEmpty k = c.acctOrEmpty k := out h_case_15
    simp_all only [ne_eq, marketAt, not_false_eq_true, imp_self, Calm, true_or, index, implies_true,
      and_self]

theorem clear_worthless_move {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) (done : (clearCall h is).Happened) :
    Move c (clearCall h is).after pid dex p := by
  have diff : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat :=
    by
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [ne_eq, Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod]
    decide
  have neM : ∀ q, PortfolioOf c pid dex q → q ≠ mkt :=
    by
    intro q
    intro _
    have h_use := is.2.1
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    rename_i a
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      PortfolioOf, and_imp]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    subst left right
    apply Not.intro
    intro a
    subst a
    simp_all only
  have notDex : dex ≠ mkt ∧ dex ≠ p :=
    by
    have h_use := h.there.2.1
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, Rec.Dex.size]
    have fwd : Calm (marketAt c mkt) (marketAt (Attempt.after (clearCall h is)) mkt) :=
      clear_worthless_calm h is ok done mkt is
    simp_all only
    have fwd : MarketOf (Attempt.after (clearCall h is)) pid dex vault ↔ MarketOf c pid dex vault :=
      clear_worthless_mkt_iff h is done vault
    have fwd_1 : MarketOf (Attempt.after (clearCall h is)) pid dex mkt ↔ MarketOf c pid dex mkt :=
      clear_worthless_mkt_iff h is done mkt
    have fwd_2 : MarketOf (Attempt.after (clearCall h is)) pid dex pid ↔ MarketOf c pid dex pid :=
      clear_worthless_mkt_iff h is done pid
    have fwd_3 : MarketOf (Attempt.after (clearCall h is)) pid dex p ↔ MarketOf c pid dex p :=
      clear_worthless_mkt_iff h is done p
    have fwd_4 : MarketOf (Attempt.after (clearCall h is)) pid dex dex ↔ MarketOf c pid dex dex :=
      clear_worthless_mkt_iff h is done dex
    simp_all only
    have fwd :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex vault ↔ PortfolioOf c pid dex vault :=
      clear_worthless_pfl_iff h is done vault
    have fwd_1 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex mkt ↔ PortfolioOf c pid dex mkt :=
      clear_worthless_pfl_iff h is done mkt
    have fwd_2 : PortfolioOf (Attempt.after (clearCall h is)) pid dex p ↔ PortfolioOf c pid dex p :=
      clear_worthless_pfl_iff h is done p
    have fwd_3 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex dex ↔ PortfolioOf c pid dex dex :=
      clear_worthless_pfl_iff h is done dex
    have fwd_4 :
      PortfolioOf (Attempt.after (clearCall h is)) pid dex pid ↔ PortfolioOf c pid dex pid :=
      clear_worthless_pfl_iff h is done pid
    simp_all only
    (grind [Move.mk, clear_worthless_mkt_iff, clear_worthless_pfl_iff, clear_worthless_calm])
  have slot : (clearCall h is).after.slot = c.slot :=
    by
    have h_use := Exit.slot_after (clearCall h is) ok
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq]
    obtain ⟨left, right⟩ := notDex
    rfl
  have dexSame : (clearCall h is).after.acctOrEmpty dex = c.acctOrEmpty dex :=
    by
    have h_use := clear_worthless_outside h is done
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, not_false_eq_true]
  have others :
    ∀ q, q ≠ p → PortfolioOf c pid dex q → (clearCall h is).after.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := clear_worthless_outside h is done
    have h_lem := @Move.mk
    have h_lem_1 := @clear_worthless_mkt_iff
    have h_lem_2 := @clear_worthless_pfl_iff
    have h_lem_3 := @clear_worthless_calm
    rename_i a_1
    have fwd : q ≠ mkt := neM q a_1
    simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
      List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true, or_false, not_or, and_imp]
  have h_lem := @Move.mk
  have h_lem_1 := @clear_worthless_mkt_iff
  have h_lem_2 := @clear_worthless_pfl_iff
  have h_lem_3 := @clear_worthless_calm
  simp_all only [UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq,
    not_false_eq_true, and_self, implies_true]

theorem clear_worthless_state {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (ok : (clearCall h is).ok) :
    Ready (clearCall h is).after pid dex vault ∧ Move c (clearCall h is).after pid dex p := by
  have done : (clearCall h is).Happened :=
    by
    have h_use := ok
    have h_use_1 := h.ready.sane
    have h_use_2 := h.is.2.2.2
    have h_lem := @clear_worthless_ready
    have h_lem_1 := @clear_worthless_move
    subst h_use_2
    simp_all only [ClearPosition.Call.Happened, clearCall, ClearPosition.Call.dex, and_imp,
      true_and]
    exact h_use_1
  have h_lem := @clear_worthless_ready
  have h_lem_1 := @clear_worthless_move
  simp_all only [and_self]

theorem clear_keys {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p := by
  simp_all only [ClearPosition.Call.mkt, clearCall, writable, ClearPosition.Call.pfl]
  apply And.intro
  · rfl
  · rfl

theorem clear_close1 {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    ∃ l', Audit.ClearPosition.OnlyDeadOrWindingDown (clearCall h is) l' ∧
      Audit.ClearPosition.MyMoneyIsFree (clearCall h is) l' := by
  have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  (grind [])

theorem clear_only_dead (r : Audit.ClearPosition.Call) {l' : Rec.Leg}
    (only : Audit.ClearPosition.OnlyDeadOrWindingDown r l') :
    l' ∈ positions r.c r.pfl.key ∧ l'.market = r.mkt.key := by
  simp_all only [ClearPosition.OnlyDeadOrWindingDown, ne_eq, and_self]

theorem clear_my_money_free (r : Audit.ClearPosition.Call) {l' : Rec.Leg}
    (free : Audit.ClearPosition.MyMoneyIsFree r l') :
    ∀ x, x ∈ positions r.after r.pfl.key →
      (x ∈ positions r.c r.pfl.key ∧ x.marketId ≠ l'.marketId) ∨ (x.side = SIDE_FLAT ∧ x.lockedMm = 0) := by
  intro x
  intro _
  simp_all only [ClearPosition.MyMoneyIsFree, ne_eq]
  obtain ⟨left, right⟩ := free
  obtain ⟨left_1, right⟩ := right
  (grind [Audit.ClearPosition.MyMoneyIsFree])

theorem clear_worthless_l_mkt {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    ∃ l', l' ∈ positions c p ∧ l'.market = mkt ∧ ∀ x, x ∈ positions (clearCall h is).after p →
      (x ∈ positions c p ∧ x.marketId ≠ l'.marketId) ∨ (x.side = SIDE_FLAT ∧ x.lockedMm = 0) := by
  have h_use := clear_keys h is
  have h_use_1 := clear_close1 h is done
  have h_lem := @clear_only_dead
  have h_lem_1 := @clear_my_money_free
  obtain ⟨left, right⟩ := h_use
  obtain ⟨w, h_1⟩ := h_use_1
  obtain ⟨left_1, right_1⟩ := h_1
  have fwd :
    w ∈ positions (clearCall h is).c (clearCall h is).pfl.key ∧
      w.market = (clearCall h is).mkt.key :=
    clear_only_dead (clearCall h is) left_1
  obtain ⟨left_2, right_2⟩ := fwd
  apply Exists.intro
  · apply And.intro
    · exact left_2
    · apply And.intro
      · exact right_2
      · intro x a
        have h_fwd := @h_lem_1 (clearCall h is) _ right_1 x a
        exact h_fwd

theorem clear_worthless_freed {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Freed (clearCall h is).after mkt p := by
  intro l
  intro _
  intro _
  have h_use :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions c p →
        MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
    h.leg
  have h_lem := @clear_worthless_l_mkt
  rename_i a_1
  subst a_1
  simp_all only [ne_eq]
  (grind [clear_worthless_l_mkt, Freed])

theorem clear_worthless_money {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (done : (clearCall h is).Happened) :
    Headline.money (clearCall h is).after p = Headline.money c p := by
  have keys :
    (clearCall h is).mkt.key = mkt ∧ (clearCall h is).pfl.key = p ∧ (clearCall h is).dex = dex :=
    by
    have h_use := h.is.2.2.2
    subst h_use
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, ClearPosition.Call.pfl,
      ClearPosition.Call.dex]
    apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · rfl
  have notVault : vault ∉ [mkt, p] :=
    by
    have h_use := h.ready.token
    have h_use_1 := is.2.1
    have h_use_2 := h.is.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, UInt64.toNat_add,
      UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, List.mem_cons, List.not_mem_nil, or_false,
      not_or]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right⟩ := right
    (grind [MoneyBooked, owedByAll, tokens])
  have booked : MoneyBooked pid dex vault [mkt, p] c (clearCall h is).after :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).2.1
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right⟩ := right
    apply h_use
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
  have sameMoney :
    (clearCall h is).m'.realizedPool = (clearCall h is).m.realizedPool ∧
      (clearCall h is).m'.insurance = (clearCall h is).m.insurance ∧
        (clearCall h is).m'.rewardAccrued = (clearCall h is).m.rewardAccrued ∧
          (clearCall h is).m'.buffer = (clearCall h is).m.buffer :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    obtain ⟨left, right⟩ := keys
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right_1⟩ := h_1
    obtain ⟨left_3, right_1⟩ := right_1
    (grind [Audit.ClearPosition.OthersKeepTheirs, MoneyBooked, owedByAll, tokens])
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    simp_all only [clearCall, writable, ClearPosition.Call.mkt, List.mem_cons, List.not_mem_nil,
      or_false, not_or, MoneyBooked, owedByAll, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, tokens, and_imp, ClearPosition.Call.m', ClearPosition.Call.m]
    obtain ⟨left, right⟩ := keys
    obtain ⟨left_1, right_1⟩ := notVault
    obtain ⟨left_2, right_2⟩ := booked
    obtain ⟨left_3, right_3⟩ := sameMoney
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_3⟩ := right_3
    apply And.intro
    · rfl
    · rfl
  have mkt' : MarketOf (clearCall h is).after pid dex mkt :=
    by
    have h_use := (clear_worthless_mkt_iff h is done mkt).mpr is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
  have pfl' : PortfolioOf (clearCall h is).after pid dex p :=
    by
    have h_use := (clear_worthless_pfl_iff h is done p).mpr h.is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, and_imp]
  have outside : (clearCall h is).after.acctOrEmpty vault = c.acctOrEmpty vault :=
    by
    have h_use := clear_worthless_outside h is done
    have fwd : (Attempt.after (clearCall h is)).acctOrEmpty vault = c.acctOrEmpty vault :=
      h_use vault notVault
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, or_self,
      not_false_eq_true, Nat.add_right_cancel_iff, and_imp]
  have owedM : owedBy (clearCall h is).after pid dex mkt = owedBy c pid dex mkt :=
    by
    have h_use := is
    have h_lem := @Booked.owedBy_market
    have fwd :
      owedBy (Attempt.after (clearCall h is)) pid pid mkt =
        if dex = pid then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_1 :
      owedBy (Attempt.after (clearCall h is)) pid dex mkt =
        if dex = dex then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_2 :
      owedBy c pid dex mkt =
        if dex = dex then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_3 :
      owedBy c pid pid mkt =
        if dex = pid then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_4 :
      owedBy (Attempt.after (clearCall h is)) pid p mkt =
        if dex = p then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_5 :
      owedBy c pid vault mkt =
        if dex = vault then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_6 :
      owedBy c pid p mkt =
        if dex = p then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    have fwd_7 :
      owedBy (Attempt.after (clearCall h is)) pid vault mkt =
        if dex = vault then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_8 :
      owedBy (Attempt.after (clearCall h is)) pid mkt mkt =
        if dex = mkt then
          (marketAt (Attempt.after (clearCall h is)) mkt).realizedPool.toNat +
                (marketAt (Attempt.after (clearCall h is)) mkt).insurance.toNat +
              (marketAt (Attempt.after (clearCall h is)) mkt).rewardAccrued.toNat +
            (marketAt (Attempt.after (clearCall h is)) mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market mkt'
    have fwd_9 :
      owedBy c pid mkt mkt =
        if dex = mkt then
          (marketAt c mkt).realizedPool.toNat + (marketAt c mkt).insurance.toNat +
              (marketAt c mkt).rewardAccrued.toNat +
            (marketAt c mkt).buffer.toNat
        else 0 :=
      Booked.owedBy_market is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, ↓reduceIte, marketAt, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      tokens, Nat.add_right_cancel_iff, and_imp, Nat.add_left_cancel_iff]
  have owedP0 : owedBy c pid dex p = Headline.money c p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy c pid x_0 p =
          if dex = x_0 then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio h.is
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens, ↓reduceIte,
      portfolioAt, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_imp, Headline.money]
  have owedP1 : owedBy (clearCall h is).after pid dex p = Headline.money (clearCall h is).after p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy (Attempt.after (clearCall h is)) pid x_0 p =
          if dex = x_0 then
            (portfolioAt (Attempt.after (clearCall h is)) p).capital.toNat +
              (portfolioAt (Attempt.after (clearCall h is)) p).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio pfl'
    simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
      List.map_cons, ↓reduceIte, portfolioAt, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, tokens, Headline.money, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff,
      and_imp]
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, MoneyBooked, owedByAll,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tokens,
    Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_imp]

theorem clear_worthless_none {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (done : (clearCall h is).Happened) :
    NoContracts (marketAt (clearCall h is).after mkt) := by
  have m_eq :
    (clearCall h is).m = marketAt c mkt ∧
      (clearCall h is).m' = marketAt (clearCall h is).after mkt :=
    by
    simp_all only [NoContracts, clearCall, writable, ClearPosition.Call.m, ClearPosition.Call.mkt,
      ClearPosition.Call.m']
    obtain ⟨left, right⟩ := none
    obtain ⟨left_1, right⟩ := right
    apply And.intro
    · rfl
    · rfl
  have active : (clearCall h is).m.status = STATUS_ACTIVE :=
    by
    have h_use := none.1
    simp_all only [NoContracts, true_and]
  have oi0 : (clearCall h is).m.oiLong = 0 ∧ (clearCall h is).m.oiShort = 0 :=
    by
    have h_use := none.2
    simp_all only [NoContracts, and_self, and_true]
  have others : ∃ l', Audit.ClearPosition.OthersKeepTheirs (clearCall h is) l' :=
    by
    have h_use := (Proofs.ClearPosition.closesOnePosition (clearCall h is) done).1
    obtain ⟨left, right⟩ := m_eq
    obtain ⟨left_1, right_1⟩ := oi0
    obtain ⟨w, h_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_1
    obtain ⟨left_3, right_2⟩ := right_2
    (grind [Audit.ClearPosition.OthersKeepTheirs, NoContracts, UInt64.toNat_inj])
  have diff : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by
    simp_all [NoContracts, STATUS_ACTIVE, and_self, ClearPosition.OthersKeepTheirs, STATUS_WINDDOWN,
      ↓reduceIte, Nat.add_zero, UInt64.toNat_zero, exists_and_left, ne_eq, not_false_eq_true]
  obtain ⟨left, right⟩ := m_eq
  obtain ⟨left_1, right_1⟩ := oi0
  obtain ⟨w, h_1⟩ := others
  (grind [Audit.ClearPosition.OthersKeepTheirs, NoContracts, UInt64.toNat_inj])

theorem clear_worthless_end {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (ok : (clearCall h is).ok) :
    Freed (clearCall h is).after mkt p ∧ Headline.money (clearCall h is).after p = Headline.money c p ∧
      NoContracts (marketAt (clearCall h is).after mkt) := by
  have done : (clearCall h is).Happened :=
    by
    have h_use := ok
    have h_use_1 := h.ready.sane
    have h_use_2 := h.is.2.2.2
    have h_lem := @clear_worthless_freed
    have h_lem_1 := @clear_worthless_money
    have h_lem_2 := @clear_worthless_none
    subst h_use_2
    simp_all only [ClearPosition.Call.Happened, clearCall, ClearPosition.Call.dex, and_imp,
      true_and]
    exact h_use_1
  have h_lem := @clear_worthless_freed
  have h_lem_1 := @clear_worthless_money
  have h_lem_2 := @clear_worthless_none
  simp_all only [and_self]

/-- Warm-up 2, one call: a settled position in a market without contracts can be cleared by anybody. Hint: `clear` in
    ExitRelease.lean, with `worthless` where it uses that the market winds down. -/
theorem clear_worthless {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (legs : Legs c p)
    {l : Rec.Leg} (inside : l ∈ positions c p) (here : l.market = mkt) (open_ : l.side ≠ SIDE_FLAT) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Freed c' mkt p ∧ Headline.money c' p = Headline.money c p ∧
      NoContracts (marketAt c' mkt) := by
  have ok : (clearCall h is).ok := by
    have h_lem := @clear_ok
    have h_lem_1 := @clear_worthless_state
    have h_lem_2 := @clear_worthless_end
    subst here
    simp_all only [ne_eq]
    (grind [clear_ok, clear_worthless_state, clear_worthless_end])
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (clearCall h is).pid (Attempt.after (clearCall h is)) x_0 x_1 →
        Unsigned (clearCall h is).pid (clearCall h is).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (clearCall h is) rfl ok
  have h_lem := @clear_worthless_state
  have h_lem_1 := @clear_worthless_end
  subst here
  simp_all only [ne_eq]
  have fwd :
    Ready (Attempt.after (clearCall h is)) pid dex vault ∧
      Move c (Attempt.after (clearCall h is)) pid dex p :=
    clear_worthless_state h is ok
  simp_all only [and_self]
  (refine ⟨(clearCall h is).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

theorem ix_small (op : UInt8) : (⟨#[op]⟩ : ByteArray).size ≤ 2 := by
  simp_all only [ByteArray.size, Array.size, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceLeDiff]

theorem ix_long (op : UInt8) : (0 : UInt64).toNat < (⟨#[op]⟩ : ByteArray).size := by
  simp_all only [UInt64.toNat_zero, ByteArray.size, Array.size, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.lt_add_one]

theorem ix_byte (op : UInt8) : byteArrayRead ⟨#[op]⟩ 0 = op := by
  simp_all only [byteArrayRead]
  rfl

def settleCall {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) : Call op :=
  h.call op ⟨#[op]⟩ (ix_small op) (ix_long op) (ix_byte op)

theorem settle_keys {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).markets.map (·.key) = keysOf c p := by
  have h_lem := @List.map_map.{0, 0, 0}
  simp_all only [List.map_map, Function.comp_def, implies_true, Call.markets, Attempt.passed,
    Attempt.accountAt, settleCall, Holder.call, metasOf, writable, List.not_mem_nil,
    List.drop_succ_cons, List.drop, List.map_id_fun', id_eq]

theorem settle_rising {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    ((settleCall h op).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise (· < ·) := by
  have keys : (settleCall h op).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @List.map_map.{0, 0, 0}
    have fwd :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (settleCall h op).markets =
        keysOf c p :=
      settle_keys h op
    simp_all only [List.map_map, implies_true]
  have h_use := h.rising
  have h_lem := @List.map_map.{0, 0, 0}
  simp_all only [List.map_map, implies_true]
  (grind [List.map_map])

theorem settle_up {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).portfolio.writable ∧ ∀ m ∈ (settleCall h op).markets, m.writable := by
  have can_ : ∀ k, k = p ∨ k ∈ keysOf c p → metaIsWritable (metasOf c dex p) k = true :=
    by
    intro k
    intro _
    have h_lem := @List.mem_map.{0, 0}
    simp_all only [List.mem_map, implies_true, metaIsWritable, metasOf, writable, List.any_cons,
      Bool.and_false, Bool.and_true, List.any_map, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, Function.comp_apply, exists_eq_right]
    (grind [metaIsWritable, metasOf, writable, settleCall, Holder.call, Attempt.passed,
        Attempt.account, Attempt.accountAt, List.drop, List.mem_map])
  have h_use := can_
  have h_lem := @List.mem_map.{0, 0}
  simp_all only [metasOf, writable, forall_eq_or_imp, implies_true, and_self, List.mem_map,
    Call.portfolio, Attempt.account, Attempt.accountAt, PortfolioText.Accounts.count, settleCall,
    Holder.call, PortfolioText.Accounts.portfolio, Fin.isValue, Fin.val_one, List.getElem_cons_succ,
    List.getElem_cons_zero, List.not_mem_nil, Call.markets, Attempt.passed, List.drop_succ_cons,
    List.drop, List.map_map, Function.comp_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

theorem settle_pfl_key {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).portfolio.key = p := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, settleCall, Holder.call,
    metasOf, writable, PortfolioText.Accounts.portfolio, Fin.isValue, Fin.val_one,
    List.getElem_cons_succ, List.getElem_cons_zero, List.not_mem_nil]

theorem settle_dex_key {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p) (op : UInt8) :
    (settleCall h op).dex.key = dex := by
  simp_all only [Call.dex, Attempt.account, Attempt.accountAt, settleCall, Holder.call, metasOf,
    PortfolioText.Accounts.dex, Fin.isValue, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil]

theorem settle_ok_refresh {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (healthy : ∀ l ∈ positions c p, ¬ (settleCall h IxOp.refreshLeg).Broke l) :
    (settleCall h IxOp.refreshLeg).ok := by
  have rc : (settleCall h IxOp.refreshLeg).c = c ∧ (settleCall h IxOp.refreshLeg).pid = pid :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [settleCall, Holder.call, PortfolioText.OneOfThemWorks, forall_exists_index,
      and_imp, and_self]
  have keys : (settleCall h IxOp.refreshLeg).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have pk : (settleCall h IxOp.refreshLeg).portfolio.key = p :=
    by
    have h_lem := @settle_pfl_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have dk : (settleCall h IxOp.refreshLeg).dex.key = dex :=
    by
    have h_lem := @settle_dex_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have mine : (settleCall h IxOp.refreshLeg).mine = positions c p :=
    by
    have h_use := pk
    have h_use_1 := rc
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [and_self, PortfolioText.OneOfThemWorks, Call.mine, forall_exists_index, and_imp]
  have up :
    (settleCall h IxOp.refreshLeg).portfolio.writable ∧
      ∀ m ∈ (settleCall h IxOp.refreshLeg).markets, m.writable :=
    by
    have h_lem := @settle_up
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp, true_and]
    intro m a
    obtain ⟨left, right⟩ := rc
    (grind [settle_up, Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks])
  have rising :
    ((settleCall h IxOp.refreshLeg).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise
      (· < ·) :=
    by
    have h_lem := @settle_rising
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have perm :
    ((settleCall h IxOp.refreshLeg).markets.map (·.key)).Perm
      ((settleCall h IxOp.refreshLeg).mine.map (·.market)) :=
    by
    have h_lem := @Holder.keys_perm
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  have ix : (settleCall h IxOp.refreshLeg).ix = ⟨#[IxOp.refreshLeg]⟩ :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [settleCall, Holder.call, and_self, PortfolioText.OneOfThemWorks,
      forall_exists_index, and_imp]
  have h_use := h.ready.sane
  have h_use_1 := h.ready.backed
  have h_use_2 := h.ready.few
  have h_use_3 := h.there
  have h_use_4 := h.is
  have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
  simp_all only [PortfolioText.OneOfThemWorks, forall_exists_index, and_imp]
  obtain ⟨left, right⟩ := rc
  obtain ⟨left_1, right_1⟩ := up
  (grind [Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks])

theorem settle_ok_close {c : Chain} {pid dex vault p : Pubkey} (h : Holder c pid dex vault p)
    (can : Settles c p) (broke : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l) :
    (settleCall h IxOp.liquidate).ok := by
  have rc : (settleCall h IxOp.liquidate).c = c ∧ (settleCall h IxOp.liquidate).pid = pid :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, settleCall, Holder.call, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp, and_self]
  have keys : (settleCall h IxOp.liquidate).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have pk : (settleCall h IxOp.liquidate).portfolio.key = p :=
    by
    have h_lem := @settle_pfl_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have dk : (settleCall h IxOp.liquidate).dex.key = dex :=
    by
    have h_lem := @settle_dex_key
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have mine : (settleCall h IxOp.liquidate).mine = positions c p :=
    by
    have h_use := pk
    have h_use_1 := rc
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, and_self, PortfolioText.OneOfThemWorks, Call.mine, Call.m,
      forall_exists_index, and_imp]
  have up :
    (settleCall h IxOp.liquidate).portfolio.writable ∧
      ∀ m ∈ (settleCall h IxOp.liquidate).markets, m.writable :=
    by
    have h_lem := @settle_up
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp,
      true_and]
    intro m a
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := rc
    obtain ⟨left_1, right_1⟩ := h_1
    (grind [settle_up, Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks,
        Call.m, Settles])
  have rising :
    ((settleCall h IxOp.liquidate).markets.map fun m => (marketAt c m.key).marketId.toNat).Pairwise
      (· < ·) :=
    by
    have h_lem := @settle_rising
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have perm :
    ((settleCall h IxOp.liquidate).markets.map (·.key)).Perm
      ((settleCall h IxOp.liquidate).mine.map (·.market)) :=
    by
    have h_lem := @Holder.keys_perm
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp]
  have ix : (settleCall h IxOp.liquidate).ix = ⟨#[IxOp.liquidate]⟩ :=
    by
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, settleCall, Holder.call, and_self, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp]
  have notFlat : ∀ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l → l.side ≠ SIDE_FLAT :=
    by
    intro l
    intro _
    intro _
    have h_lem := @Exit.flat_not_broke
    have h_lem_1 := @Proofs.PortfolioWorkable.oneOfThemWorks
    simp_all only [Settles, PortfolioText.OneOfThemWorks, Call.m, forall_exists_index, and_imp,
      ne_eq]
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := rc
    obtain ⟨left_1, right_1⟩ := up
    obtain ⟨left_2, right_2⟩ := h_1
    apply Not.intro
    intro a_2
    simp_all only
  have noRes :
    ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED :=
    by
    intro l
    intro _
    intro _
    have h_use := (h.ready.sane.2.1 p h.is).2.2.2
    have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
    rename_i a a_1
    have fwd :
      MarketOf c pid dex l.market ∧
        l.marketId = (marketAt c l.market).marketId ∧
          (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
            (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
              (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
                (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
                  l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 :=
      h_use l a
    simp_all only [Settles, ne_eq, Nat.reducePow, PortfolioText.OneOfThemWorks, Call.m,
      forall_exists_index, and_imp, not_false_eq_true, true_or, false_or, imp_self, and_self,
      and_true, true_and]
  have h_use := h.ready.sane
  have h_use_1 := h.ready.backed
  have h_use_2 := h.ready.few
  have h_use_3 := h.there
  have h_use_4 := h.is
  have h_use_5 := can
  have h_lem := @Proofs.PortfolioWorkable.oneOfThemWorks
  simp_all only [Settles, ne_eq, implies_true, PortfolioText.OneOfThemWorks, Call.m,
    forall_exists_index, and_imp]
  obtain ⟨w, h_1⟩ := broke
  obtain ⟨left, right⟩ := rc
  obtain ⟨left_1, right_1⟩ := up
  obtain ⟨left_2, right_2⟩ := h_1
  have fwd : ¬w.side = SIDE_FLAT := notFlat w left_2 right_2
  have fwd_1 : ¬(marketAt c w.market).status = STATUS_RESOLVED := noRes w left_2 fwd
  simp_all only [not_false_eq_true]
  (grind [Proofs.PortfolioWorkable.oneOfThemWorks, Audit.PortfolioText.OneOfThemWorks, Call.m,
      Settles])

theorem settle_stays_or_winds_close {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (broke : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  have ok : (settleCall h IxOp.liquidate).ok :=
    by
    have h_lem := @settle_ok_close
    simp_all only [forall_exists_index, and_imp]
    obtain ⟨w, h_1⟩ := broke
    obtain ⟨left, right⟩ := h_1
    (grind [settle_ok_close])
  have keys : (settleCall h IxOp.liquidate).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    simp_all only
  have moved :
    Ready (settleCall h IxOp.liquidate).after pid dex vault ∧
      Move c (settleCall h IxOp.liquidate).after pid dex p ∧
        Legs (settleCall h IxOp.liquidate).after p ∧
          Headline.money c p ≤ Headline.money (settleCall h IxOp.liquidate).after p + lossNow c p ∧
            ∀ mkt,
              MarketOf c pid dex mkt →
                (marketAt c mkt).status = STATUS_WINDDOWN →
                  Exit.Paid c (settleCall h IxOp.liquidate).after mkt p :=
    by
    have h_use :=
      Exit.moved Exit.keepsCounts h (settleCall h IxOp.liquidate) (.inr rfl) ok rfl rfl rfl rfl keys
    simp_all only [implies_true, and_self]
  have sw :
    NoContracts (marketAt (settleCall h IxOp.liquidate).after mkt) ∨
      WindsDown (settleCall h IxOp.liquidate).after mkt :=
    by
    have h_use :=
      stays_or_winds (settleCall h IxOp.liquidate) (.inr rfl) ⟨ok, h.ready.sane⟩ mkt is none
    simp_all only [settleCall, Holder.call]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (settleCall h IxOp.liquidate).pid (Attempt.after (settleCall h IxOp.liquidate)) x_0
          x_1 →
        Unsigned (settleCall h IxOp.liquidate).pid (settleCall h IxOp.liquidate).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (settleCall h IxOp.liquidate) rfl ok
  obtain ⟨w, h_1⟩ := broke
  obtain ⟨left, right⟩ := moved
  obtain ⟨left_1, right_1⟩ := h_1
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  (refine ⟨(settleCall h IxOp.liquidate).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

theorem settle_stays_or_winds_refresh {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (healthy : ∀ l ∈ positions c p, ¬ (settleCall h IxOp.liquidate).Broke l) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  have healthy0 : ∀ l ∈ positions c p, ¬(settleCall h IxOp.refreshLeg).Broke l :=
    by
    intro l
    intro _
    have h_use :=
      Exit.broke_same (settleCall h IxOp.refreshLeg) (settleCall h IxOp.liquidate) rfl rfl
    rename_i a
    have fwd : ¬(settleCall h IxOp.liquidate).Broke l := healthy l a
    simp_all only [not_false_eq_true]
  have ok : (settleCall h IxOp.refreshLeg).ok :=
    by
    have h_lem := @settle_ok_refresh
    simp_all only [not_false_eq_true, implies_true]
  have keys : (settleCall h IxOp.refreshLeg).markets.map (·.key) = keysOf c p :=
    by
    have h_lem := @settle_keys
    simp_all only
  have moved :
    Ready (settleCall h IxOp.refreshLeg).after pid dex vault ∧
      Move c (settleCall h IxOp.refreshLeg).after pid dex p ∧
        Legs (settleCall h IxOp.refreshLeg).after p ∧
          Headline.money c p ≤ Headline.money (settleCall h IxOp.refreshLeg).after p + lossNow c p ∧
            ∀ mkt,
              MarketOf c pid dex mkt →
                (marketAt c mkt).status = STATUS_WINDDOWN →
                  Exit.Paid c (settleCall h IxOp.refreshLeg).after mkt p :=
    by
    have h_use :=
      Exit.moved Exit.keepsCounts h (settleCall h IxOp.refreshLeg) (.inl rfl) ok rfl rfl rfl rfl
        keys
    simp_all only [implies_true, and_self]
  have sw :
    NoContracts (marketAt (settleCall h IxOp.refreshLeg).after mkt) ∨
      WindsDown (settleCall h IxOp.refreshLeg).after mkt :=
    by
    have h_use :=
      stays_or_winds (settleCall h IxOp.refreshLeg) (.inl rfl) ⟨ok, h.ready.sane⟩ mkt is none
    simp_all only [settleCall, Holder.call]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (settleCall h IxOp.refreshLeg).pid (Attempt.after (settleCall h IxOp.refreshLeg)) x_0
          x_1 →
        Unsigned (settleCall h IxOp.refreshLeg).pid (settleCall h IxOp.refreshLeg).c (x_0 + 1)
          x_1 :=
    Exit.of_call Percolator.Core.itself (settleCall h IxOp.refreshLeg) rfl ok
  obtain ⟨left, right⟩ := moved
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (refine ⟨(settleCall h IxOp.refreshLeg).after, ?_⟩)
  simp_all only [and_self, and_true]
  intro m c'' a
  apply @h_use
  exact a

theorem settle_stays_or_winds {c : Chain} {pid dex vault p mkt : Pubkey}
    (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Ready c' pid dex vault ∧ Move c c' pid dex p ∧ Legs c' p ∧
      Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      (NoContracts (marketAt c' mkt) ∨ WindsDown c' mkt) := by
  by_cases h_case_68 : ∃ l ∈ positions c p, (settleCall h IxOp.liquidate).Broke l
  · have h_lem := @settle_stays_or_winds_close
    have h_lem_1 := @settle_stays_or_winds_refresh
    simp_all only [forall_exists_index, and_imp]
    obtain ⟨w, h_1⟩ := h_case_68
    obtain ⟨left, right⟩ := h_1
    (grind [settle_stays_or_winds_close, settle_stays_or_winds_refresh])
  · have h_lem := @settle_stays_or_winds_close
    have h_lem_1 := @settle_stays_or_winds_refresh
    simp_all only [not_exists, not_and, forall_exists_index, and_imp, not_false_eq_true,
      implies_true]

theorem one_holder_clear {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt))
    (still : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h1 : Holder c1 pid dex vault p :=
    by
    have h_use := Exit.Holder.move h ready1 move1 h.is
    have h_lem := @clear_worthless
    have h_lem_1 := @Nat.add_comm
    have h_lem_2 := @Nat.add_assoc
    simp_all only [ne_eq]
  have is1 : MarketOf c1 pid dex mkt :=
    by
    have h_use := (move1.market mkt is).1
    have h_lem := @clear_worthless
    have h_lem_1 := @Nat.add_comm
    have h_lem_2 := @Nat.add_assoc
    simp_all only [ne_eq]
  have h_use : ∀ {x_0 : Chain}, Move c1 x_0 pid dex p → Move c x_0 pid dex p := move1.trans
  have h_lem := @clear_worthless
  have h_lem_1 := @Nat.add_comm
  have h_lem_2 := @Nat.add_assoc
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨w, h_1⟩ := still
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  subst left_1
  (refine ⟨2, ?_⟩)
  simp_all only [Std.le_refl, true_and]
  (grind [clear_worthless, Nat.add_comm, Nat.add_assoc])

theorem one_holder_keep {c c1 : Chain} {pid dex vault p mkt : Pubkey}
    (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt))
    (gone : ¬ ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have freed1 : Freed c1 mkt p := by
    intro l
    intro _
    intro _
    have h_use := legs1
    have h_lem := @Nat.add_comm
    rename_i a_1
    subst a_1
    simp_all only [Legs, ne_eq, implies_true, not_false_eq_true, and_self, not_exists, not_and,
      Decidable.not_not]
  have h_lem := @Nat.add_comm
  simp_all only [ne_eq, not_exists, not_and, Decidable.not_not, exists_and_left]
  apply Exists.intro
  · simp_all only
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [and_self, true_or]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a); rotate_right 1)
    (rotate_left 1; (focus simp_all only); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · simp_all only [Nat.reduceLeDiff]
    simp_all only

theorem one_holder_after {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_use := one_holder_clear h is path1 ready1 move1 legs1 money1 none1
  have h_use_1 := one_holder_keep path1 ready1 move1 legs1 money1 none1
  by_cases h_case_9 : ∃ l ∈ positions c1 p, l.market = mkt ∧ l.side ≠ SIDE_FLAT
  · have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              Ready c' pid dex vault ∧
                Move c c' pid dex p ∧
                  Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
                    (NoContracts (marketAt c' mkt) ∧ Freed c' mkt p ∨ WindsDown c' mkt) :=
      h_use h_case_9
    simp_all only [ne_eq, exists_and_left, forall_const, not_true_eq_false, implies_true]
  · have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              Ready c' pid dex vault ∧
                Move c c' pid dex p ∧
                  Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
                    (NoContracts (marketAt c' mkt) ∧ Freed c' mkt p ∨ WindsDown c' mkt) :=
      h_use_1 h_case_9
    simp_all only [ne_eq, exists_and_left, false_implies, not_false_eq_true, forall_const,
      not_exists, not_and, Decidable.not_not]

theorem one_holder_winds {c c1 : Chain} {pid dex vault p mkt : Pubkey}
    (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_lem := @Nat.add_comm
  simp_all only [exists_and_left]
  apply Exists.intro
  · simp_all only
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [or_true, and_self]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a); rotate_right 1)
    (rotate_left 1; (focus simp_all only); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · simp_all only [Nat.reduceLeDiff]
    simp_all only

theorem one_holder_step {c c1 : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p)
    (is : MarketOf c pid dex mkt) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) (legs1 : Legs c1 p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (sw : NoContracts (marketAt c1 mkt) ∨ WindsDown c1 mkt) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  set_option tactic.hygienic false in cases h_case_11 : sw
  · have h_lem := @one_holder_after
    have h_lem_1 := @one_holder_winds
    subst h_case_11
    simp_all only [exists_and_left]
    apply @h_lem
    · simp_all only
    · simp_all only
    · intro m c'' a
      have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a
      simp_all only
    · exact ready1
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only
  · have h_lem := @one_holder_after
    have h_lem_1 := @one_holder_winds
    subst h_case_11
    simp_all only [exists_and_left]
    apply @h_lem_1
    · intro m c'' a
      have fwd : Unsigned pid c (m + 1) c'' := path1 m c'' a
      simp_all only
    · simp_all only
    · simp_all only
    · simp_all only
    · exact h_1

/-- Warm-up 3, one holder: at most two calls. Hint: `settle`, then `clear_worthless` if a position is left. `settle`
    does not say which call it made, so take its proof and add `stays_or_winds`. -/
theorem one_holder {c : Chain} {pid dex vault p mkt : Pubkey} (h : Holder c pid dex vault p) (can : Settles c p)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) :
    ∃ n c', n ≤ 2 ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧ Ready c' pid dex vault ∧
      Move c c' pid dex p ∧ Headline.money c p ≤ Headline.money c' p + lossNow c p ∧
      ((NoContracts (marketAt c' mkt) ∧ Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_use := settle_stays_or_winds h can is none
  have h_lem := @one_holder_step
  simp_all only [exists_and_left]
  obtain ⟨w, h_1⟩ := h_use
  obtain ⟨left, right⟩ := h_1
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  apply @h_lem
  · simp_all only
  · simp_all only
  intro m c'' a
  (rotate_left 3;
    (focus { exact left_3
      });
    rotate_right 3)
  simp_all only
  · simp_all only
  · simp_all only
  · simp_all only
  · simp_all only

theorem marketOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, Never.MarketOpStep op := by
  intro op
  intro _
  have h_use := (id MarketEach.initDex_market)
  have h_use_1 := (id MarketEach.createMarket_market)
  have h_use_2 := (id MarketEach.price_market)
  have h_use_3 := (id MarketEach.newPfl_market)
  have h_use_4 := (id (MarketEach.deposit_market .portfolio))
  have h_use_5 := (id MarketEach.withdraw_market)
  have h_use_6 := (id (MarketEach.deposit_market .insurance))
  have h_use_7 := (id (MarketEach.potPayout_market .insurance))
  have h_use_8 := (id MarketEach.refresh_market)
  have h_use_9 := TradeSignedAttempts.laterRows.market
  have h_use_10 := (id MarketEach.liquidate_market)
  have h_use_11 := (id MarketEach.clear_market)
  have h_use_12 := (id MarketEach.windDown_market)
  have h_use_13 := TakeoverAttempts.laterRows.market
  have h_use_14 := (id MarketEach.resolve_market)
  have h_use_15 := (id MarketEach.claim_market)
  have h_use_16 := (id MarketEach.closePortfolio_market)
  have h_use_17 := (id MarketEach.claimReward_market)
  have h_use_18 := (id MarketEach.matcher_market)
  have h_use_19 := TradeWithMatcherAttempts.laterRows.market
  have h_use_20 := (id (MarketEach.deposit_market .buffer))
  have h_use_21 := (id (MarketEach.potPayout_market .buffer))
  have h_use_22 := (id MarketEach.closeMarket_market)
  rename_i a
  simp_all only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    PayIn.Goal.op, PotPayout.Pot.op]
  cases a with
  | inl h =>
    subst h
    simp_all only
  | inr h_1 =>
    cases h_1 with
    | inl h =>
      subst h
      simp_all only
    | inr h_2 =>
      cases h_2 with
      | inl h =>
        subst h
        simp_all only
      | inr h_1 =>
        cases h_1 with
        | inl h =>
          subst h
          simp_all only
        | inr h_2 =>
          cases h_2 with
          | inl h =>
            subst h
            simp_all only
          | inr h_1 =>
            cases h_1 with
            | inl h =>
              subst h
              simp_all only
            | inr h_2 =>
              cases h_2 with
              | inl h =>
                subst h
                simp_all only
              | inr h_1 =>
                cases h_1 with
                | inl h =>
                  subst h
                  simp_all only
                | inr h_2 =>
                  cases h_2 with
                  | inl h =>
                    subst h
                    simp_all only
                  | inr h_1 =>
                    cases h_1 with
                    | inl h =>
                      subst h
                      simp_all only
                    | inr h_2 =>
                      cases h_2 with
                      | inl h =>
                        subst h
                        simp_all only
                      | inr h_1 =>
                        cases h_1 with
                        | inl h =>
                          subst h
                          simp_all only
                        | inr h_2 =>
                          cases h_2 with
                          | inl h =>
                            subst h
                            simp_all only
                          | inr h_1 =>
                            cases h_1 with
                            | inl h =>
                              subst h
                              simp_all only
                            | inr h_2 =>
                              cases h_2 with
                              | inl h =>
                                subst h
                                simp_all only
                              | inr h_1 =>
                                cases h_1 with
                                | inl h =>
                                  subst h
                                  simp_all only
                                | inr h_2 =>
                                  cases h_2 with
                                  | inl h =>
                                    subst h
                                    simp_all only
                                  | inr h_1 =>
                                    cases h_1 with
                                    | inl h =>
                                      subst h
                                      simp_all only
                                    | inr h_2 =>
                                      cases h_2 with
                                      | inl h =>
                                        subst h
                                        simp_all only
                                      | inr h_1 =>
                                        cases h_1 with
                                        | inl h =>
                                          subst h
                                          simp_all only
                                        | inr h_2 =>
                                          cases h_2 with
                                          | inl h =>
                                            subst h
                                            simp_all only
                                          | inr h_1 =>
                                            cases h_1 with
                                            | inl h =>
                                              subst h
                                              simp_all only
                                            | inr h_2 =>
                                              subst h_2
                                              simp_all only

theorem release_units_winds_money {c c1 : Chain} {pid dex p q : Pubkey} {rest : List Pubkey}
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (hq : q ∈ p :: rest) :
    Headline.money c q ≤ Headline.money c1 q + lossNow c q := by
  have h_use := move1.others
  have h_use_1 := each
  have h_use_2 := money1
  by_cases h_case_2 : q = p
  · subst h_case_2
    simp_all only [List.mem_cons, and_self, implies_true, Headline.money, portfolioAt, true_or,
      ne_eq, forall_eq_or_imp]
  · have fwd : PortfolioOf c pid dex q ∧ Settles c q := each q hq
    simp_all only [List.mem_cons, and_self, implies_true, Headline.money, portfolioAt, false_or,
      ne_eq, forall_eq_or_imp, not_false_eq_true, Nat.le_add_right]

theorem release_units_winds {c c1 : Chain} {pid dex mkt p : Pubkey} {rest : List Pubkey}
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      WindsDown c' mkt := by
  have out_c : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := move1.others
    have h_lem := @List.mem_cons.{0}
    have h_lem_1 := @List.length_cons.{0}
    simp_all only [forall_eq_or_imp, not_or, ne_eq, List.mem_cons, implies_true, List.length_cons,
      Nat.add_left_cancel_iff, not_false_eq_true]
  have all_money : ∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c1 q + lossNow c q :=
    by
    intro q
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest → Headline.money c x_0 ≤ Headline.money c1 x_0 + lossNow c x_0 :=
      release_units_winds_money each move1 money1
    have h_lem := @List.length_cons.{0}
    rename_i a
    have fwd : PortfolioOf c pid dex q ∧ Settles c q := each q a
    have fwd_1 : Headline.money c q ≤ Headline.money c1 q + lossNow c q := h_use a
    simp_all only [List.mem_cons, forall_eq_or_imp, true_or, not_or, and_imp, List.length_cons,
      Nat.add_left_cancel_iff, implies_true]
  have h_use := move1.portfolio
  have h_lem := @List.length_cons.{0}
  simp_all only [List.mem_cons, forall_eq_or_imp, true_or, not_or, and_imp, List.length_cons,
    Nat.add_left_cancel_iff, implies_true, exists_and_left]
  obtain ⟨left, right⟩ := each
  obtain ⟨left_1, right_1⟩ := all_money
  obtain ⟨left, right_2⟩ := left
  apply Exists.intro
  · apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 1; (focus intro m c'' a); rotate_right 1)
    (rotate_left 1; (focus apply path1); rotate_right 1)
    · (omega)
    exact a
    · simp_all only [implies_true, not_false_eq_true, and_self]

theorem release_units_ih_hyps {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p) :
    rest.Nodup ∧ Ready c1 pid dex vault ∧ DexOf c1 pid dex ∧ (c1.acctOrEmpty dex).lamports ≠ 0 ∧
      Exit.Numbers c1 pid dex ∧ MarketOf c1 pid dex mkt ∧ Young c1 (marketAt c1 mkt) ∧
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ Settles c1 q) := by
  have apart : p ∉ rest ∧ rest.Nodup :=
    by
    have h_use := List.nodup_cons.mp once
    have h_lem := @Exit.Move.keeps
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
      List.mem_cons, forall_eq_or_imp]
  have h_all : ∀ q ∈ rest, Exit.Holder c pid dex vault q :=
    by
    intro q
    intro _
    have h_use := ready
    have h_use_1 := there
    have h_use_2 := lives
    have h_use_3 := numbers
    have h_use_4 := each
    have h_lem := @Exit.Holder.mk
    have h_lem_1 := @Exit.Move.keeps
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
      List.mem_cons, implies_true, forall_eq_or_imp, and_imp]
  have h_use := apart.2
  have h_use_1 := move1.dexSame
  have h_use_2 := lives
  have h_use_3 := move1.back
  have h_use_4 := move1.market
  have h_use_5 := move1.slot
  have h_use_6 := move1.portfolio
  have h_use_7 := numbers
  have h_use_8 := each
  have h_lem := @Exit.Move.keeps
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, DexOf, ne_eq, Numbers, Young,
    List.mem_cons, implies_true, and_true, Calm, forall_eq_or_imp, true_and]
  intro q a
  have fwd : Holder c pid dex vault q := h_all q a
  simp_all only
  obtain ⟨left, right⟩ := there
  obtain ⟨left_1, right_1⟩ := young
  obtain ⟨left_2, right_2⟩ := h_use_8
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_2, right_3⟩ := left_2
  subst left
  (grind [Exit.Move.keeps, DexOf, Exit.Numbers, Young, Exit.Calm])

theorem release_units_rest_loss {c c1 : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a) (move1 : Move c c1 pid dex p)
    (hq : q ∈ rest) :
    c1.acctOrEmpty q = c.acctOrEmpty q ∧ lossNow c1 q = lossNow c q := by
  have apart : p ∉ rest := by
    have h_use := List.nodup_cons.mp once
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, ne_eq, List.mem_cons,
      forall_eq_or_imp]
  have isQ : PortfolioOf c pid dex q := by
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons, and_self,
      implies_true, forall_eq_or_imp]
  have ne : q ≠ p := by
    have h_use := apart
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
    obtain ⟨left, right⟩ := each
    obtain ⟨left, right_1⟩ := left
    apply Not.intro
    intro a
    subst a
    simp_all only
  have same : c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := move1.others q ne isQ
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
  have pos : positions c1 q = positions c q :=
    by
    have h_use := same
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp, positions, decide_not]
  have hq_holder : Exit.Holder c pid dex vault q :=
    by
    have h_use := ready
    have h_use_1 := isQ
    have h_use_2 := there
    have h_use_3 := lives
    have h_use_4 := numbers
    have h_lem := @Exit.Holder.mk
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp]
    obtain ⟨left, right⟩ := each
    obtain ⟨left, right_1⟩ := left
    apply @h_lem
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only [not_false_eq_true]
    · intro k a
      apply Not.intro
      intro a_1
      apply h_use_4
      · exact a
      · simp_all only
  have idx :
    ∀ l ∈ positions c q, index (marketAt c1 l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := move1.market
    have h_use_1 :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q →
          MarketOf c pid dex x_0.market ∧ x_0.marketId = (marketAt c x_0.market).marketId :=
      hq_holder.leg
    rename_i a
    have fwd : MarketOf c pid dex l.market ∧ l.marketId = (marketAt c l.market).marketId :=
      h_use_1 a
    simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
      forall_eq_or_imp, Calm, and_self]
  have h_use := Exit.lossNow_same pos idx
  simp_all only [List.nodup_cons, not_false_eq_true, true_and, ne_eq, List.mem_cons,
    forall_eq_or_imp, and_self]

theorem release_units_rest_money {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a) (move1 : Move c c1 pid dex p)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (q : Pubkey) (hq : q ∈ rest) :
    Headline.money c q ≤ Headline.money c' q + lossNow c q := by
  have h_use := release_units_rest_loss once ready there lives numbers each move1 hq
  have h_use_1 := money' q hq
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, Headline.money,
    portfolioAt]

theorem mem_cons_all {P : Pubkey → Prop} {p : Pubkey} {rest : List Pubkey}
    (hp : P p) (hrest : ∀ q ∈ rest, P q) (q : Pubkey) (hq : q ∈ p :: rest) : P q := by
  by_cases h_case_2 : q = p
  · have h_lem := @List.mem_cons.{0}
    subst h_case_2
    simp_all only [List.mem_cons, implies_true, true_or]
  · have h_lem := @List.mem_cons.{0}
    simp_all only [false_or, List.mem_cons, implies_true]

theorem release_units_p_same {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    c'.acctOrEmpty p = c1.acctOrEmpty p := by
  have h_use := untouched'
  have h_use_1 := List.nodup_cons.mp once
  have h_use_2 := move1.portfolio
  have h_use_3 := each
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
    forall_eq_or_imp]

theorem release_units_p_money {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := release_units_p_same once each move1 untouched'
  have h_use_1 := money1
  simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, Headline.money, portfolioAt,
    not_false_eq_true]

theorem release_units_p_freed {c c1 c' : Chain} {pid dex mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (each : ∀ a ∈ p :: rest, PortfolioOf c pid dex a ∧ Settles c a)
    (move1 : Move c c1 pid dex p) (freed1 : Freed c1 mkt p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    Freed c' mkt p := by
  intro l
  intro _
  intro _
  have h_use := release_units_p_same once each move1 untouched'
  have h_use_1 := freed1
  rename_i a a_1
  subst a_1
  simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, positions, ne_eq, decide_not,
    not_false_eq_true, List.mem_filter, List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_false_iff_not, Freed, and_imp, forall_exists_index,
    forall_apply_eq_imp_iff₂, and_self, implies_true]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := each
  obtain ⟨left_2, right_2⟩ := a
  obtain ⟨left_1, right_3⟩ := left_1
  obtain ⟨w, h⟩ := left_2
  obtain ⟨left_2, right_4⟩ := h
  subst right_4
  simp_all only [not_false_eq_true, and_self]

theorem release_units_out_c {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    (move1 : Move c c1 pid dex p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (q : Pubkey) (hq : q ∉ p :: rest) (isQ : PortfolioOf c pid dex q) :
    c'.acctOrEmpty q = c.acctOrEmpty q := by
  have h_use := untouched'
  have h_use_1 := move1.portfolio
  have h_use_2 := move1.others
  have h_lem := @List.mem_cons.{0}
  simp_all only [not_false_eq_true, implies_true, not_or, ne_eq, List.mem_cons]

theorem release_units_pf_iff {c c1 c' : Chain} {pid dex p : Pubkey}
    (move1 : Move c c1 pid dex p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (k : Pubkey) :
    PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by
  have h_use := portfolios'
  have h_use_1 := move1.portfolio
  simp_all only [implies_true]

theorem release_units_le_comb {n n' : Nat} {p : Pubkey} {rest : List Pubkey}
    (small : n ≤ 2) (small' : n' ≤ 2 * rest.length) : n + n' ≤ 2 * (p :: rest).length := by
  have h_lem := @List.length_cons.{0}
  simp_all only [List.length_cons, Nat.add_left_cancel_iff, implies_true, ge_iff_le]
  (omega)

theorem release_units_path_comb {c c1 c' : Chain} {pid : Pubkey} {n n' : Nat}
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') :
    ∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + n' + m) c2 := by
  intro m
  intro c2
  intro _
  have h_lem := @Nat.add_assoc
  rename_i a
  have fwd : Unsigned pid c1 (n' + m) c2 := path' m c2 a
  have fwd_1 : Unsigned pid c (n + (n' + m)) c2 := path (n' + m) c2 fwd
  simp_all only

theorem release_units_combine_head {c c1 c' : Chain} {pid dex p : Pubkey} {rest : List Pubkey}
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) :
    n + n' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + n' + m) c2) ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) := by
  have h_use : ∀ {x_0 : Pubkey}, n + n' ≤ 2 * (x_0 :: rest).length :=
    release_units_le_comb small small'
  have h_use_1 := release_units_path_comb path path'
  have h_use_2 := release_units_pf_iff move1 portfolios'
  have h_use_3 := release_units_out_c move1 untouched'
  simp_all only [List.length_cons, forall_const, List.mem_cons, not_or, not_false_eq_true, and_imp,
    implies_true, and_self]

theorem release_units_combine_done_tail {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (done' : Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) :
    (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    mem_cons_all (P := fun q => Headline.money c q ≤ Headline.money c' q + lossNow c q)
      (release_units_p_money once each move1 money1 untouched')
      (release_units_rest_money once ready there lives numbers each move1 money')
  have h_use_1 :=
    mem_cons_all (P := fun q => Freed c' mkt q)
      (release_units_p_freed once each move1 freed1 untouched') done'.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, or_true, implies_true,
    and_true, and_self, true_or]

theorem release_units_combine_winds_tail {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (winds' : WindsDown c' mkt) :
    (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    mem_cons_all (P := fun q => Headline.money c q ≤ Headline.money c' q + lossNow c q)
      (release_units_p_money once each move1 money1 untouched')
      (release_units_rest_money once ready there lives numbers each move1 money')
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, implies_true, and_self,
    or_true]

theorem release_units_combine_done {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (done' : Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use := release_units_combine_head small small' path path' move1 portfolios' untouched'
  have h_use_1 :=
    release_units_combine_done_tail once ready there lives numbers each move1 money1 freed1
      untouched' money' done'
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons, not_or,
    not_false_eq_true, and_imp, implies_true, and_true, true_and, exists_and_left, and_self]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := done'
  obtain ⟨left_2, right_2⟩ := h_use
  obtain ⟨left_3, right_3⟩ := h_use_1
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_3, right_4⟩ := left_3
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_1⟩ := right_1
  apply Exists.intro
  · apply And.intro
    · exact left_2
    · (grind [])

theorem release_units_pack {c c' : Chain} {pid dex vault mkt : Pubkey} {todo : List Pubkey} {n : Nat}
    (head : n ≤ 2 * todo.length ∧ (∀ m c2, Unsigned pid c' m c2 → Unsigned pid c (n + m) c2) ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q))
    (tail : (∀ q ∈ todo, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ todo, Freed c' mkt q) ∨ WindsDown c' mkt)) :
    ∃ n'' c'', n'' ≤ 2 * todo.length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ todo, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ todo, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := head
  obtain ⟨left_1, right_1⟩ := tail
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  apply Exists.intro
  · apply And.intro
    · exact left
    · (grind [])

theorem release_units_combine_winds {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (winds' : WindsDown c' mkt) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use :=
    release_units_pack
      (release_units_combine_head small small' path path' move1 portfolios' untouched')
      (release_units_combine_winds_tail once ready there lives numbers each move1 money1 untouched'
        money' winds')
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons, not_or,
    and_imp, exists_and_left]

theorem release_units_combine {c c1 c' : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n n' : Nat} (small : n ≤ 2) (small' : n' ≤ 2 * rest.length)
    (path : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (path' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (freed1 : Freed c1 mkt p)
    (portfolios' : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k)
    (untouched' : ∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q)
    (money' : ∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q)
    (end' : (Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt) :
    ∃ n'' c'', n'' ≤ 2 * (p :: rest).length ∧ (∀ m c2, Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
      (∀ k, PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
      ((Ready c'' pid dex vault ∧ MarketOf c'' pid dex mkt ∧ NoContracts (marketAt c'' mkt) ∧
        Young c'' (marketAt c'' mkt) ∧ ∀ q ∈ p :: rest, Freed c'' mkt q) ∨ WindsDown c'' mkt) := by
  have h_use :=
    release_units_combine_done once ready there lives numbers each small small' path path' move1
      money1 freed1 portfolios' untouched' money'
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      WindsDown c' x_0 →
        ∃ (n'' : Nat),
          ∃ (c'' : Chain),
            n'' ≤ 2 * (p :: rest).length ∧
              (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
                (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                  (∀ (q : Pubkey),
                      ¬q ∈ p :: rest →
                        PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                    (∀ (q : Pubkey),
                        q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                      ((Ready c'' pid dex vault ∧
                          MarketOf c'' pid dex x_0 ∧
                            NoContracts (marketAt c'' x_0) ∧
                              Young c'' (marketAt c'' x_0) ∧
                                ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' x_0 q) ∨
                        WindsDown c'' x_0) :=
    release_units_combine_winds once ready there lives numbers each small small' path path' move1
      money1 portfolios' untouched' money'
  set_option tactic.hygienic false in cases h_case_51 : end'
  · subst h_case_51
    have fwd :
      ∃ (n'' : Nat),
        ∃ (c'' : Chain),
          n'' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
              (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest →
                      PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                    ((Ready c'' pid dex vault ∧
                        MarketOf c'' pid dex mkt ∧
                          NoContracts (marketAt c'' mkt) ∧
                            Young c'' (marketAt c'' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                      WindsDown c'' mkt) :=
      h_use h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, implies_true, and_self,
      List.length_cons, not_or, and_imp, exists_and_left, forall_const]
  · subst h_case_51
    have fwd :
      ∃ (n'' : Nat),
        ∃ (c'' : Chain),
          n'' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c2 : Chain), Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
              (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest →
                      PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                    ((Ready c'' pid dex vault ∧
                        MarketOf c'' pid dex mkt ∧
                          NoContracts (marketAt c'' mkt) ∧
                            Young c'' (marketAt c'' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                      WindsDown c'' mkt) :=
      h_use_1 h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, List.length_cons,
      not_or, and_imp, exists_and_left]

theorem release_units_nil {c : Chain} {pid dex vault mkt : Pubkey}
    (ready : Ready c pid dex vault) (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (young : Young c (marketAt c mkt)) :
    ∃ n c', n ≤ 2 * ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ ([] : List Pubkey) → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ ([] : List Pubkey), Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ p ∈ ([] : List Pubkey), Freed c' mkt p) ∨ WindsDown c' mkt) := by
  have h_lem := @Nat.zero_add
  have h_lem_1 := @List.not_mem_nil.{0}
  have fwd : ¬Membership.mem (γ := List Chain) [] c := List.not_mem_nil
  have fwd_1 : ¬Membership.mem (γ := List Pubkey) [] pid := List.not_mem_nil
  have fwd_2 : ¬Membership.mem (γ := List Pubkey) [] vault := List.not_mem_nil
  have fwd_3 : ¬Membership.mem (γ := List Pubkey) [] dex := List.not_mem_nil
  have fwd_4 : ¬Membership.mem (γ := List Pubkey) [] mkt := List.not_mem_nil
  simp_all only [Nat.zero_add, implies_true, List.not_mem_nil, not_false_eq_true, List.length_nil,
    Nat.mul_zero, Nat.le_zero_eq, forall_const, false_implies, Freed, and_true, true_and,
    exists_and_left, exists_eq_left]
  (grind [List.not_mem_nil, Freed])

theorem release_units_ih_call {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (none1 : NoContracts (marketAt c1 mkt)) :
    ∃ n' c', n' ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c1 pid dex k) ∧
      (∀ q, q ∉ rest → PortfolioOf c1 pid dex q → c'.acctOrEmpty q = c1.acctOrEmpty q) ∧
      (∀ q ∈ rest, Headline.money c1 q ≤ Headline.money c' q + lossNow c1 q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    ih (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1 move1).2.2.2.2.2.1
      none1
      (release_units_ih_hyps once ready there lives numbers is young each ready1
                      move1).2.2.2.2.2.2.1
      (release_units_ih_hyps once ready there lives numbers is young each ready1
                      move1).2.2.2.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const]

theorem release_units_after_one_cont {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (none1 : NoContracts (marketAt c1 mkt)) (freed1 : Freed c1 mkt p) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    release_units_ih_call once ready there lives numbers is young each ih ready1 move1 none1
  have h_use_1 :
    ∀ (x_0 : Chain) (x_1 : Nat),
      x_1 ≤ 2 * rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c1 (x_1 + m) c'') →
          (∀ (k : Pubkey), PortfolioOf x_0 pid dex k ↔ PortfolioOf c1 pid dex k) →
            (∀ (q : Pubkey),
                ¬q ∈ rest → PortfolioOf c1 pid dex q → x_0.acctOrEmpty q = c1.acctOrEmpty q) →
              (∀ (q : Pubkey),
                  q ∈ rest → Headline.money c1 q ≤ Headline.money x_0 q + lossNow c1 q) →
                (Ready x_0 pid dex vault ∧
                      MarketOf x_0 pid dex mkt ∧
                        NoContracts (marketAt x_0 mkt) ∧
                          Young x_0 (marketAt x_0 mkt) ∧
                            ∀ (q : Pubkey), q ∈ rest → Freed x_0 mkt q) ∨
                    WindsDown x_0 mkt →
                  ∃ (n'' : Nat),
                    ∃ (c'' : Chain),
                      n'' ≤ 2 * (p :: rest).length ∧
                        (∀ (m : Nat) (c2 : Chain),
                            Unsigned pid c'' m c2 → Unsigned pid c (n'' + m) c2) ∧
                          (∀ (k : Pubkey), PortfolioOf c'' pid dex k ↔ PortfolioOf c pid dex k) ∧
                            (∀ (q : Pubkey),
                                ¬q ∈ p :: rest →
                                  PortfolioOf c pid dex q → c''.acctOrEmpty q = c.acctOrEmpty q) ∧
                              (∀ (q : Pubkey),
                                  q ∈ p :: rest →
                                    Headline.money c q ≤ Headline.money c'' q + lossNow c q) ∧
                                ((Ready c'' pid dex vault ∧
                                    MarketOf c'' pid dex mkt ∧
                                      NoContracts (marketAt c'' mkt) ∧
                                        Young c'' (marketAt c'' mkt) ∧
                                          ∀ (q : Pubkey), q ∈ p :: rest → Freed c'' mkt q) ∨
                                  WindsDown c'' mkt) :=
    fun (x_0 : Chain) (x_1 : Nat) (x_2 : x_1 ≤ 2 * rest.length)
      (x_3 : ∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c1 (x_1 + m) c'') =>
    release_units_combine once ready there lives numbers each small x_2 path1 x_3 move1 money1
      freed1
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const, List.length_cons, not_or, and_imp]
  obtain ⟨left, right⟩ := once
  obtain ⟨left_1, right_1⟩ := each
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left_1, right_2⟩ := left_1
  obtain ⟨left_2, right_3⟩ := h
  obtain ⟨w_1, h⟩ := right_3
  obtain ⟨left_3, right_3⟩ := h
  obtain ⟨left_4, right_3⟩ := right_3
  obtain ⟨left_5, right_3⟩ := right_3
  obtain ⟨left_6, right_3⟩ := right_3
  have fwd :
    ∃ (n'' : Nat),
      n'' ≤ 2 * (rest.length + 1) ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c2 : Chain), Unsigned pid x m c2 → Unsigned pid c (n'' + m) c2) ∧
            (∀ (k : Pubkey), PortfolioOf x pid dex k ↔ PortfolioOf c pid dex k) ∧
              (∀ (q : Pubkey),
                  ¬q = p →
                    ¬q ∈ rest → PortfolioOf c pid dex q → x.acctOrEmpty q = c.acctOrEmpty q) ∧
                (Headline.money c p ≤ Headline.money x p + lossNow c p ∧
                    ∀ (a : Pubkey),
                      a ∈ rest → Headline.money c a ≤ Headline.money x a + lossNow c a) ∧
                  ((Ready x pid dex vault ∧
                      MarketOf x pid dex mkt ∧
                        NoContracts (marketAt x mkt) ∧
                          Young x (marketAt x mkt) ∧
                            Freed x mkt p ∧ ∀ (a : Pubkey), a ∈ rest → Freed x mkt a) ∨
                    WindsDown x mkt) :=
    h_use_1 w_1 w left_2 left_3 left_4 left_5 left_6 right_3
  simp_all only [implies_true]

theorem release_units_after_one_winds {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (move1 : Move c c1 pid dex p) (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (winds1 : WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use := release_units_winds each small path1 move1 money1 winds1
  simp_all only [List.mem_cons, forall_eq_or_imp, List.length_cons, not_or, and_imp,
    exists_and_left]
  obtain ⟨left, right⟩ := each
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left, right_1⟩ := left
  obtain ⟨left_1, right_2⟩ := h
  obtain ⟨w_1, h⟩ := right_2
  obtain ⟨left_2, right_2⟩ := h
  obtain ⟨left_3, right_2⟩ := right_2
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_5, right_3⟩ := left_5
  apply Exists.intro
  · apply And.intro
    · exact left_1
    · (grind [])

theorem release_units_after_one {c c1 : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt))
    {n : Nat} (small : n ≤ 2) (path1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'')
    (ready1 : Ready c1 pid dex vault) (move1 : Move c c1 pid dex p)
    (money1 : Headline.money c p ≤ Headline.money c1 p + lossNow c p)
    (end1 : (NoContracts (marketAt c1 mkt) ∧ Freed c1 mkt p) ∨ WindsDown c1 mkt) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :
    ∀ {x_0 x_1 : Pubkey},
      WindsDown c1 x_0 →
        ∃ (n' : Nat),
          ∃ (c' : Chain),
            n' ≤ 2 * (p :: rest).length ∧
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
                (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                  (∀ (q : Pubkey),
                      ¬q ∈ p :: rest →
                        PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                    (∀ (q : Pubkey),
                        q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                      ((Ready c' pid dex x_1 ∧
                          MarketOf c' pid dex x_0 ∧
                            NoContracts (marketAt c' x_0) ∧
                              Young c' (marketAt c' x_0) ∧
                                ∀ (q : Pubkey), q ∈ p :: rest → Freed c' x_0 q) ∨
                        WindsDown c' x_0) :=
    release_units_after_one_winds each small path1 move1 money1
  have h_use_1 :=
    release_units_after_one_cont once ready there lives numbers is young each ih small path1 ready1
      move1 money1
  set_option tactic.hygienic false in cases h_case_26 : end1
  · subst h_case_26
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
      forall_const, List.length_cons, not_or, and_imp]
  · subst h_case_26
    have fwd :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex dex ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_1 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex pid ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_2 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_3 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex mkt ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    have fwd_4 :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (p :: rest).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ p :: rest → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex p ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ p :: rest → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      h_use h
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
      forall_const, List.length_cons, not_or, and_imp, implies_true]

theorem release_units_one {c : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q) :
    ∃ n c1, n ≤ 2 ∧ (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n + m) c'') ∧
      Ready c1 pid dex vault ∧ Move c c1 pid dex p ∧
      Headline.money c p ≤ Headline.money c1 p + lossNow c p ∧
      ((NoContracts (marketAt c1 mkt) ∧ Freed c1 mkt p) ∨ WindsDown c1 mkt) := by
  have h_use :=
    one_holder (Exit.Holder.mk ready (each p (List.mem_cons_self ..)).1 there lives numbers)
      (each p (List.mem_cons_self ..)).2 is none
  simp_all only [ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left]

theorem release_units_cons {c : Chain} {pid dex vault mkt p : Pubkey} {rest : List Pubkey}
    (once : (p :: rest).Nodup) (ready : Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (is : MarketOf c pid dex mkt) (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ Settles c q)
    (ih : ∀ {c : Chain}, rest.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
      Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
      Young c (marketAt c mkt) → (∀ q ∈ rest, PortfolioOf c pid dex q ∧ Settles c q) →
      ∃ n c', n ≤ 2 * rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
        (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
        (∀ q, q ∉ rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
        (∀ q ∈ rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
        ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
          Young c' (marketAt c' mkt) ∧ ∀ q ∈ rest, Freed c' mkt q) ∨ WindsDown c' mkt)) :
    ∃ n' c', n' ≤ 2 * (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ q ∈ p :: rest, Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ q ∈ p :: rest, Freed c' mkt q) ∨ WindsDown c' mkt) := by
  have h_use :=
    release_units_after_one once ready there lives numbers is young each ih
      (Classical.choose_spec
          (Classical.choose_spec (release_units_one ready there lives numbers is none each))).1
      (Classical.choose_spec
            (Classical.choose_spec (release_units_one ready there lives numbers is none each))).2.1
      (Classical.choose_spec
              (Classical.choose_spec
                (release_units_one ready there lives numbers is none each))).2.2.1
      (Classical.choose_spec
                (Classical.choose_spec
                  (release_units_one ready there lives numbers is none each))).2.2.2.1
      (Classical.choose_spec
                  (Classical.choose_spec
                    (release_units_one ready there lives numbers is none each))).2.2.2.2.1
      (Classical.choose_spec
                  (Classical.choose_spec
                    (release_units_one ready there lives numbers is none each))).2.2.2.2.2
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, forall_eq_or_imp, exists_and_left,
    forall_const, List.length_cons, not_or, and_imp]

theorem release_units {pid dex vault mkt : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Ready c pid dex vault → DexOf c pid dex → (c.acctOrEmpty dex).lamports ≠ 0 →
    Exit.Numbers c pid dex → MarketOf c pid dex mkt → NoContracts (marketAt c mkt) →
    Young c (marketAt c mkt) → (∀ p ∈ todo, PortfolioOf c pid dex p ∧ Settles c p) →
    ∃ n c', n ≤ 2 * todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      (∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
      (∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
      (∀ p ∈ todo, Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
      ((Ready c' pid dex vault ∧ MarketOf c' pid dex mkt ∧ NoContracts (marketAt c' mkt) ∧
        Young c' (marketAt c' mkt) ∧ ∀ p ∈ todo, Freed c' mkt p) ∨ WindsDown c' mkt) := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · have h_lem := @release_units_nil
    have h_lem_1 := @release_units_cons
    rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 * List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬Membership.mem (γ := List Pubkey) [] q →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (p : Pubkey),
                      Membership.mem (γ := List Pubkey) [] p →
                        Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (p : Pubkey),
                                Membership.mem (γ := List Pubkey) [] p → Freed c' mkt p) ∨
                      WindsDown c' mkt) :=
      release_units_nil a_1 a_5 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Nat.mul_zero, Nat.le_zero_eq, not_false_eq_true, forall_const, and_true,
      true_and, exists_and_left, exists_eq_left, Nat.zero_add, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp, List.length_cons, not_or, and_imp]
  · have h_lem := @release_units_nil
    have h_lem_1 := @release_units_cons
    rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n' : Nat),
        ∃ (c' : Chain),
          n' ≤ 2 * (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n' + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬q ∈ head :: tail →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (q : Pubkey),
                      q ∈ head :: tail → Headline.money c q ≤ Headline.money c' q + lossNow c q) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (q : Pubkey), q ∈ head :: tail → Freed c' mkt q) ∨
                      WindsDown c' mkt) :=
      release_units_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 @tail_ih
    have fwd_1 :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ 2 * List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              (∀ (k : Pubkey), PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k) ∧
                (∀ (q : Pubkey),
                    ¬Membership.mem (γ := List Pubkey) [] q →
                      PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q) ∧
                  (∀ (p : Pubkey),
                      Membership.mem (γ := List Pubkey) [] p →
                        Headline.money c p ≤ Headline.money c' p + lossNow c p) ∧
                    ((Ready c' pid dex vault ∧
                        MarketOf c' pid dex mkt ∧
                          NoContracts (marketAt c' mkt) ∧
                            Young c' (marketAt c' mkt) ∧
                              ∀ (p : Pubkey),
                                Membership.mem (γ := List Pubkey) [] p → Freed c' mkt p) ∨
                      WindsDown c' mkt) :=
      release_units_nil a_1 a_5 a_6 a_7
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
      List.length_nil, Nat.mul_zero, Nat.le_zero_eq, List.not_mem_nil, not_false_eq_true,
      forall_const, false_implies, implies_true, and_true, true_and, exists_eq_left, Nat.zero_add,
      List.length_cons, not_or, and_imp, and_self]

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

theorem marketOpensAgain_settles_leg {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (statuses : Exit.Statuses) (reached : Reached Percolator.Core.program dep c)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders) (others : ∀ p ∈ holders, OthersAreYoung c mkt p)
    {p : Pubkey} (hp : p ∈ holders) {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt c l.market).status = STATUS_WINDDOWN ∨ (marketAt c l.market).status = STATUS_RESOLVED ∨
      ((marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)) := by
  have isP : PortfolioOf c dep.progId dex p :=
    by
    have h_use := uh.2.1 p hp
    have fwd : OthersAreYoung c mkt p := others p hp
    simp_all only [NoContracts, OthersAreYoung, ne_eq]
  have h_use := Exit.reachedSettles statuses reached ready isP (others p hp)
  have h_use_1 := none.1
  have h_use_2 := young
  by_cases h_case_10 : l.market = mkt
  · subst h_case_10
    have fwd : OthersAreYoung c l.market p := others p hp
    simp_all only [NoContracts, true_and, OthersAreYoung, ne_eq, and_self, or_true]
  · have fwd : OthersAreYoung c mkt p := others p hp
    have fwd_1 :
      (marketAt c l.market).status = STATUS_WINDDOWN ∨
        (marketAt c l.market).status = STATUS_RESOLVED ∨
          (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
      h_use l hl h_case_10
    simp_all only [NoContracts, true_and, OthersAreYoung, ne_eq, not_false_eq_true]

theorem marketOpensAgain_settles {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (statuses : Exit.Statuses) (reached : Reached Percolator.Core.program dep c)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda) (is : MarketOf c dep.progId dex mkt)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders) (others : ∀ p ∈ holders, OthersAreYoung c mkt p) :
    ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p := by
  intro p
  intro _
  have h_use := uh.2.1
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 ∈ holders →
        ∀ {l : Rec.Leg},
          l ∈ positions c x_0 →
            (marketAt c l.market).status = STATUS_WINDDOWN ∨
              (marketAt c l.market).status = STATUS_RESOLVED ∨
                (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
    marketOpensAgain_settles_leg statuses reached ready none young uh others
  rename_i a
  have fwd : OthersAreYoung c mkt p := others p a
  have fwd_1 : PortfolioOf c dep.progId dex p := h_use p a
  simp_all only [Settles, true_and]
  intro l a_1
  have fwd :
    (marketAt c l.market).status = STATUS_WINDDOWN ∨
      (marketAt c l.market).status = STATUS_RESOLVED ∨
        (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) :=
    h_use_1 a a_1
  simp_all only

theorem marketOpensAgain_flat {c c' : Chain} {pid dex mkt : Pubkey} {holders : List Pubkey}
    (uh : UnitHolders c pid dex mkt holders)
    (portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (freed' : ∀ p ∈ holders, Freed c' mkt p)
    (p : Pubkey) (isP : PortfolioOf c' pid dex p) (l : Rec.Leg) (inside : l ∈ positions c' p)
    (here : l.market = mkt) : l.side = SIDE_FLAT := by
  have h_use := uh.2.2
  have h_use_1 := portfolios
  have h_use_2 := untouched
  have h_use_3 := freed'
  by_cases h_case_15 : p ∈ holders
  · subst here
    have fwd : Freed c' l.market p := freed' p h_case_15
    simp_all only [implies_true, not_false_eq_true, positions, ne_eq, decide_not, List.mem_filter,
      List.mem_map, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      UnitHolders, and_true, Freed, and_imp, forall_exists_index, forall_apply_eq_imp_iff₂,
      and_self]
    obtain ⟨left, right⟩ := inside
    obtain ⟨left_1, right_1⟩ := uh
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right_2⟩ := h
    subst right_2
    simp_all only [not_false_eq_true]
  · subst here
    (grind [UnitHolders, Freed, positions])

theorem marketOpensAgain_reopened {c c' : Chain} {pid dex vault mkt : Pubkey} {holders : List Pubkey}
    (uh : UnitHolders c pid dex mkt holders)
    (portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (ready' : Ready c' pid dex vault) (is' : MarketOf c' pid dex mkt) (none' : NoContracts (marketAt c' mkt))
    (young' : Young c' (marketAt c' mkt)) (freed' : ∀ p ∈ holders, Freed c' mkt p) :
    Reopened c' mkt := by
  have bases : (marketAt c' mkt).rawBasisLong = 0 ∧ (marketAt c' mkt).rawBasisShort = 0 :=
    by
    have h_use :=
      nobody_left ready'.exact is' (marketOpensAgain_flat uh portfolios untouched freed')
    simp_all only [and_self]
  have h_use := none'.1
  have h_use_1 := young'
  have h_use_2 := bases
  simp_all only [and_self, Reopened]

theorem marketOpensAgain_after_done {dep : Deployment} {c c' : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (uh : UnitHolders c dep.progId dex mkt holders)
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (portfolios : ∀ k, PortfolioOf c' dep.progId dex k ↔ PortfolioOf c dep.progId dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c dep.progId dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (done_ : Ready c' dep.progId dex (dexAt c dex).vaultPda ∧ MarketOf c' dep.progId dex mkt ∧
      NoContracts (marketAt c' mkt) ∧ Young c' (marketAt c' mkt) ∧ ∀ p ∈ holders, Freed c' mkt p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := path 0 c' (Unsigned.done c')
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      Ready c' dep.progId dex x_0 →
        MarketOf c' dep.progId dex mkt →
          NoContracts (marketAt c' mkt) →
            Young c' (marketAt c' mkt) →
              (∀ (p : Pubkey), p ∈ holders → Freed c' mkt p) → Reopened c' mkt :=
    marketOpensAgain_reopened uh portfolios untouched
  simp_all only [Nat.add_zero, implies_true, forall_const, exists_and_left]
  obtain ⟨left, right⟩ := done_
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [])

theorem marketOpensAgain_after_winds {dep : Deployment} {c c' : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (winds : WindsDown c' mkt) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := path 0 c' (Unsigned.done c')
  simp_all only [Nat.add_zero, exists_and_left]
  (grind [])

theorem marketOpensAgain_after {dep : Deployment} {c c' : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    {calls : Nat}
    (uh : UnitHolders c dep.progId dex mkt holders)
    (small : calls ≤ 2 * holders.length)
    (path : ∀ m c'', Unsigned dep.progId c' m c'' → Unsigned dep.progId c (calls + m) c'')
    (portfolios : ∀ k, PortfolioOf c' dep.progId dex k ↔ PortfolioOf c dep.progId dex k)
    (untouched : ∀ q, q ∉ holders → PortfolioOf c dep.progId dex q → c'.acctOrEmpty q = c.acctOrEmpty q)
    (money : ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p)
    (end_ : (Ready c' dep.progId dex (dexAt c dex).vaultPda ∧ MarketOf c' dep.progId dex mkt ∧
      NoContracts (marketAt c' mkt) ∧ Young c' (marketAt c' mkt) ∧ ∀ p ∈ holders, Freed c' mkt p) ∨
      WindsDown c' mkt) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use := marketOpensAgain_after_winds (dex := dex) (mkt := mkt) small path money
  have h_use_1 := marketOpensAgain_after_done uh small path portfolios untouched money
  set_option tactic.hygienic false in cases h_case_1 : end_
  · subst h_case_1
    have fwd :
      ∃ (calls : Nat),
        ∃ (c' : Chain),
          calls ≤ 2 * holders.length ∧
            Unsigned dep.progId c calls c' ∧
              (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                ∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
      h_use_1 h
    simp_all only [exists_and_left, implies_true, and_self, forall_const]
  · subst h_case_1
    have fwd :
      ∃ (calls : Nat),
        ∃ (c' : Chain),
          calls ≤ 2 * holders.length ∧
            Unsigned dep.progId c calls c' ∧
              (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                ∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
      h_use h
    simp_all only [exists_and_left, forall_const, implies_true]

theorem marketOpensAgain_rel {dep : Deployment} {c : Chain} {dex mkt : Pubkey} {holders : List Pubkey}
    (there : DexOf c dep.progId dex) (is : MarketOf c dep.progId dex mkt)
    (none : NoContracts (marketAt c mkt)) (young : Young c (marketAt c mkt))
    (uh : UnitHolders c dep.progId dex mkt holders)
    (ready : Ready c dep.progId dex (dexAt c dex).vaultPda)
    (each : ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      x_0 ≤ 2 * holders.length →
        (∀ (m : Nat) (c'' : Chain),
            Unsigned dep.progId x_1 m c'' → Unsigned dep.progId c (x_0 + m) c'') →
          (∀ (k : Pubkey), PortfolioOf x_1 dep.progId dex k ↔ PortfolioOf c dep.progId dex k) →
            (∀ (q : Pubkey),
                ¬q ∈ holders →
                  PortfolioOf c dep.progId dex q → x_1.acctOrEmpty q = c.acctOrEmpty q) →
              (∀ (p : Pubkey),
                  p ∈ holders → Headline.money c p ≤ Headline.money x_1 p + lossNow c p) →
                (Ready x_1 dep.progId dex (dexAt c dex).vaultPda ∧
                      MarketOf x_1 dep.progId dex mkt ∧
                        NoContracts (marketAt x_1 mkt) ∧
                          Young x_1 (marketAt x_1 mkt) ∧
                            ∀ (p : Pubkey), p ∈ holders → Freed x_1 mkt p) ∨
                    WindsDown x_1 mkt →
                  ∃ (calls : Nat),
                    ∃ (c' : Chain),
                      calls ≤ 2 * holders.length ∧
                        Unsigned dep.progId c calls c' ∧
                          (Reopened c' mkt ∨ WindsDown c' mkt) ∧
                            ∀ (p : Pubkey),
                              p ∈ holders →
                                Headline.money c p ≤ Headline.money c' p + lossNow c p :=
    marketOpensAgain_after uh
  set_option tactic.hygienic false in
    cases h_case_10 :
      release_units holders uh.1 ready there (ready.sane.2.2.2 dex (.inl ⟨rfl, there⟩))
        (fun k isK => numbered ready.sane isK) is none young each
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  (grind [])

theorem marketOpensAgain_proved (dep : Deployment) (c : Chain) (dex mkt : Pubkey) (holders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : Headline.OnlyItSigns dep (dexAt c dex).vaultPda) (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (is : MarketOf c dep.progId dex mkt) (none : NoContracts (marketAt c mkt))
    (young : Young c (marketAt c mkt)) (uh : UnitHolders c dep.progId dex mkt holders)
    (others : ∀ p ∈ holders, OthersAreYoung c mkt p) :
    ∃ calls c', calls ≤ 2 * holders.length ∧ Unsigned dep.progId c calls c' ∧
      (Reopened c' mkt ∨ WindsDown c' mkt) ∧
      ∀ p ∈ holders, Headline.money c p ≤ Headline.money c' p + lossNow c p := by
  have statuses : Exit.Statuses := by
    intro dep
    intro c
    intro _
    intro dex
    intro k
    intro _
    have h_use :
      ∀ {x_0 : Deployment} {x_1 : Chain}, Reached program x_0 x_1 → Never.Statuses x_1 x_0.progId :=
      Never.reached_statuses marketOpSteps
    rename_i dep_1 c_1 dex_1 a a_1
    have fwd : Never.Statuses c_1 dep_1.progId := h_use reached
    have fwd_1 : Never.Statuses c dep.progId := h_use a
    simp_all only [ge_iff_le]
    apply @h_use
    · (omega)
    · exact a_1
  have ready : Ready c dep.progId dex (dexAt c dex).vaultPda :=
    by
    have h_use := Exit.reachedReady Never.opsStep reached there only few sizes
    simp_all only
  have each : ∀ p ∈ holders, PortfolioOf c dep.progId dex p ∧ Settles c p :=
    by
    intro p
    intro _
    have h_use := marketOpensAgain_settles statuses reached ready is none young uh others
    rename_i a
    have fwd : OthersAreYoung c mkt p := others p a
    have fwd_1 : PortfolioOf c dep.progId dex p ∧ Settles c p := h_use p a
    simp_all only [and_self]
  have h_use := marketOpensAgain_rel there is none young uh ready each
  simp_all only [exists_and_left]

theorem marketOpensAgain : MarketOpensAgain := by
  intro dep
  intro c
  intro dex
  intro mkt
  intro holders
  intro _
  intro _
  intro vault
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  have h_lem := @marketOpensAgain_proved
  rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * holders.length ∧
          Unsigned dep.progId c calls c' ∧
            (Reopened c' mkt ∨ WindsDown c' mkt) ∧
              ∀ (p : Pubkey),
                p ∈ holders → Headline.money c p ≤ Headline.money c' p + lossNow c p :=
    marketOpensAgain_proved dep c dex mkt holders a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9
  simp_all only [exists_and_left, vault]

end Percolator.Core.Proofs.DeadSideEnds
