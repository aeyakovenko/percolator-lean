import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.TradeWords
import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow

/-!
# A market without contracts opens again (1): a refresh or Op 12, and `ClearPosition` in outline

The sentence is `MarketOpensAgain` (`Audit/Exit.lean`). A position in such a market is worth no contract, so
`ClearPosition` may close it; once no side has units, `Fits` (sentence 17 of the trade page) lets positions be opened
again. It reuses `Holder` and `Move` (`ExitRelease.lean`), which do the same for a market that winds down.
The helper lemmas of these five files are not under the hygiene `#eval`; the sentence is audited with its page.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.DeadSideEnds
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Exact
open Percolator.Core.Audit.Exit (Unsigned OthersAreYoung lossNow NoContracts UnitHolders Reopened WindsDown
  MarketOpensAgain)
open Percolator.Core.Audit.PortfolioText (Call)
open Percolator.Core.Proofs.Exit

/-! ### The two ends -/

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

/-! ### A refresh or Op 12 -/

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
    (grind [NoContracts, marketAt, stays_or_winds_held, List.Perm.mem_iff
        ])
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
    (grind [NoContracts, marketAt, stays_or_winds_held, List.Perm.mem_iff
        ])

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

end Percolator.Core.Proofs.DeadSideEnds
