import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.ExactSums
import Percolator.Core.Proofs.PortfolioAgain
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.MarginBound

/-! # Refresh and mode 0: the DEX stays sane (sentence 6) -/
namespace Percolator.Core.Proofs.PortfolioSane
open Percolator.Core.Audit.Positions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.PortfolioText
open Percolator.Core.Audit (positionIn sideContracts sideFactor)
open Percolator.Core.Proofs.SaneStep (own held_le)
open Percolator.Core.Proofs.PortfolioBooked (same_of_map)
open Percolator.Core.Audit.PortfolioText.Call (sum)
open Percolator.Core.Proofs.PortfolioMoney Percolator.Core.Proofs.PortfolioThen Percolator.Core.Proofs.PortfolioAgain

variable {op : UInt8} {r : Call op}

/-! ### Which accounts are markets and portfolios -/

theorem market_account (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) :
    (r.after.acctOrEmpty l.market).owner = (r.c.acctOrEmpty l.market).owner ∧
    (r.after.acctOrEmpty l.market).data.size = (r.c.acctOrEmpty l.market).data.size ∧
    (r.after.acctOrEmpty l.market).lamports = (r.c.acctOrEmpty l.market).lamports := by
  obtain ⟨-, -, markets⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
  obtain ⟨-, data, size⟩ := markets a member
  obtain ⟨_, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
  have old : r.c.acctOrEmpty l.market = a.old := by rw [← is, isAt]; rfl
  have now : r.after.acctOrEmpty l.market = a.new := by rw [← is, isAt]; rfl
  rw [old, now]
  exact ⟨by rw [data], size, by rw [data]⟩

theorem market_marker (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) :
    byteArrayReadU32 (r.after.acctOrEmpty l.market).data 0 = byteArrayReadU32 (r.c.acctOrEmpty l.market).data 0 := by
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  obtain ⟨a, member, is⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map.mpr ⟨l, m, rfl⟩))
  obtain ⟨_, -, -, isAt⟩ := Percolator.Core.Proofs.PortfolioAttempt.mem_passed member
  have now : r.after.acctOrEmpty l.market = a.new := by rw [← is, isAt]; rfl
  rw [now, (markers which h).2 a member]
  exact ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).1.2.2.1.symm

/-- An account is the portfolio, the market of a position, or as before. -/
theorem kinds (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    k = r.portfolio.key ∨ (∃ l ∈ r.mine, l.market = k) ∨ r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
  obtain ⟨only, -, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  obtain ⟨-, -, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  by_cases isMine : k = r.portfolio.key
  · exact .inl isMine
  by_cases listed : k ∈ r.markets.map (·.key)
  · exact .inr (.inl (List.mem_map.mp (perm.mem_iff.mp listed)))
  · exact .inr (.inr (r.after_of_onlyChanges h.1 only (by
      rw [List.mem_cons]
      exact fun g => g.elim isMine listed)))

theorem market_iff (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    MarketOf r.after r.pid r.dex.key k ↔ MarketOf r.c r.pid r.dex.key k := by
  obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  have isP := is_portfolio which h
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have size : (r.after.acctOrEmpty r.portfolio.key).data.size = _ := mine_.2.2
    exact ⟨fun x => absurd ((size.trans isP.2.1).symm.trans x.2.1) (by decide),
      fun x => absurd (isP.2.1.symm.trans x.2.1) (by decide)⟩
  · obtain ⟨owner, size, -⟩ := market_account which h m
    unfold MarketOf
    rw [owner, size, market_marker which h m, only_sides which h m]
    exact Iff.rfl
  · unfold MarketOf marketAt
    rw [same]

theorem portfolio_iff (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey) :
    PortfolioOf r.after r.pid r.dex.key k ↔ PortfolioOf r.c r.pid r.dex.key k := by
  obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
  have isP := is_portfolio which h
  obtain ⟨L, A, t⟩ := table which h
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · have header : portfolioAt r.after r.portfolio.key = r.h' := rfl
    refine ⟨fun _ => isP, fun _ => ⟨(congrArg ChainAcct.owner mine_.2.1).trans isP.1, mine_.2.2.trans isP.2.1,
      (markers which h).1.trans isP.2.2.1, ?_⟩⟩
    · rw [header]
      exact (congrArg Rec.Portfolio.dex t.header).trans isP.2.2.2
  · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
    obtain ⟨-, size, -⟩ := market_account which h m
    exact ⟨fun x => absurd ((size.trans isM.2.1).symm.trans x.2.1) (by decide),
      fun x => absurd (isM.2.1.symm.trans x.2.1) (by decide)⟩
  · unfold PortfolioOf portfolioAt
    rw [same]

theorem other_portfolio (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {p : Pubkey}
    (isP : PortfolioOf r.c r.pid r.dex.key p) (ne : p ≠ r.portfolio.key) :
    r.after.acctOrEmpty p = r.c.acctOrEmpty p := by
  rcases kinds which h p with e | ⟨l, m, rfl⟩ | same
  · exact absurd e ne
  · have isM := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).1
    exact absurd (isM.2.1.symm.trans isP.2.1) (by decide)
  · exact same

theorem goes_close {l : Rec.Leg} (goes : r.Goes l) : r.isClose := goes.elim And.left fun spent => spent.1

theorem broke_open {l : Rec.Leg} (broke : r.Broke l) : l.side ≠ SIDE_FLAT := fun flat => by
  have none : r.result l = 0 := ite_eq_left flat
  unfold Call.Broke Call.missing Call.debt Call.loss at broke
  rw [none] at broke
  omega

/-- What Op 12 closes is open. -/
theorem goes_open {l : Rec.Leg} (goes : r.Goes l) : l.side ≠ SIDE_FLAT := by
  rcases goes with ⟨-, broke⟩ | spent
  · exact broke_open broke
  · exact spent.2.1.1

/-- A market keeps its number, and its status or it winds down. -/
theorem rules (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {k : Pubkey}
    (isM : MarketOf r.c r.pid r.dex.key k) :
    (marketAt r.after k).marketId = (marketAt r.c k).marketId ∧
    ((marketAt r.after k).status = (marketAt r.c k).status ∨ (marketAt r.after k).status = STATUS_WINDDOWN) := by
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · refine ⟨by rw [only_sides which h m]; rfl, ?_⟩
    by_cases goes : r.Goes l
    · exact (othersInTheMarket r (goes_close goes) h l m goes).2.2.1
    · exact .inl (by rw [onlyMoneyMoves which h m goes]; rfl)
  · unfold marketAt
    rw [same]
    exact ⟨rfl, .inl rfl⟩

/-! ### What the portfolio holds in one market -/

theorem filter_eq_one {xs : List Rec.Leg} {l : Rec.Leg} {p : Rec.Leg → Bool} (once : xs.Nodup) (member : l ∈ xs)
    (only : ∀ x ∈ xs, p x = true ↔ x = l) : xs.filter p = [l] := by
  refine List.perm_singleton.mp ?_
  refine Percolator.Core.Proofs.PortfolioAttempt.perm_of_subset (by simp) (fun x m => ?_) ?_
  · cases List.mem_singleton.mp m
    exact List.mem_filter.mpr ⟨member, (only _ member).mpr rfl⟩
  · have few : (xs.filter p).length ≤ 1 := by
      have n := once.filter p
      have all : ∀ x ∈ xs.filter p, x = l := fun x m =>
        (only x (List.mem_filter.mp m).1).mp (List.mem_filter.mp m).2
      match h : xs.filter p with
      | [] => exact Nat.zero_le _
      | [_] => exact Nat.le_refl _
      | a :: b :: rest =>
        rw [h] at n all
        have e : a = b := (all a (by simp)).trans (all b (by simp)).symm
        rw [e] at n
        simp at n
    have some := List.length_pos_of_mem (List.mem_filter.mpr ⟨member, (only _ member).mpr rfl⟩)
    exact Nat.le_antisymm few some

theorem once_of {xs : List Rec.Leg} (h : (xs.map (·.marketId)).Nodup) : xs.Nodup :=
  List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg _ e)) h

/-- A market of which only money moved. -/
abbrev withPool_ (m m' : Rec.Market) : Rec.Market :=
  { m with realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl,
           crossMarginBuffer := m'.crossMarginBuffer, crossMarginLent := m'.crossMarginLent }

/-- Two positions in the same market are the same. -/
theorem by_market (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {a b : Rec.Leg} (ha : a ∈ r.mine) (hb : b ∈ r.mine)
    (same : a.market = b.market) : a = b := by
  have each := (h.2.2.1 _ (is_portfolio which h)).2.2.2
  refine one_market h (is_portfolio which h) ha hb ?_
  rw [(each a ha).2.1, (each b hb).2.1, same]

/-- My positions in the market of `l`: only `l`. -/
theorem mine_here (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) :
    (positions r.c r.portfolio.key).filter (·.market = l.market) = [l] :=
  filter_eq_one (once_of (h.2.2.1 _ (is_portfolio which h)).2.2.1) m fun x mx => by
    rw [decide_eq_true_eq]
    exact ⟨fun e => by_market which h mx m e, fun e => by rw [e]⟩

/-- Every position afterwards is in another market. -/
theorem ids_after {L A : List Rec.Leg} (t : Table r L A) : (r.mine'.map (·.marketId)).Nodup := by
  refine ((t.now.map _).nodup_iff).mpr ?_
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_iff_getElem]
  intro i j hi hj lt ai aj same
  have now (k : Nat) (hk : k < A.length) (used : decide (A[k].active ≠ 0) = true) :
      A[k].marketId = (L[k]'(t.length ▸ hk)).marketId := by
    have hl : k < L.length := t.length ▸ hk
    have some : ¬ (r.Goes L[k] ∨ r.Done L[k]) := fun g => by
      rw [t.gone k hl hk g] at used
      exact absurd used (by decide)
    have ⟨a, b⟩ := not_or.mp some
    exact (t.stays k hl hk a b).id.1.symm
  have up := List.pairwise_iff_getElem.mp t.up i j (t.length ▸ hi) (t.length ▸ hj) lt
  rw [now i hi ai, now j hj aj] at same
  rw [same] at up
  exact absurd (UInt64.lt_iff_toNat_lt.mp up) (Nat.lt_irrefl _)

theorem stays_here (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Rec.Leg} (t : Table r L A)
    {l l' : Rec.Leg} (m : l ∈ r.mine) (m' : l' ∈ r.mine') (n : Now r l l') :
    (positions r.after r.portfolio.key).filter (·.market = l.market) = [l'] :=
  filter_eq_one (once_of (ids_after t)) m' fun x mx => by
    rw [decide_eq_true_eq]
    refine ⟨fun e => ?_, fun e => by rw [e, n.id.2.1]⟩
    obtain ⟨y, my, -, -, ny⟩ := t.back mx
    have same := by_market which h my m (ny.id.2.1.trans e)
    exact same_of_map (ids_after t) x mx l' m' (ny.id.1.symm.trans ((congrArg _ same).trans n.id.1))

theorem gone_here (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {L A : List Rec.Leg} (t : Table r L A)
    {l : Rec.Leg} (m : l ∈ r.mine) (gone : r.Goes l ∨ r.Done l) :
    (positions r.after r.portfolio.key).filter (·.market = l.market) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x mx => ?_
  rw [decide_eq_true_eq]
  intro e
  obtain ⟨y, my, a, b, ny⟩ := t.back mx
  rw [by_market which h my m (ny.id.2.1.trans e)] at a b
  exact gone.elim a b

theorem none_here {L A : List Rec.Leg} (t : Table r L A) {k : Pubkey} (no : ∀ l ∈ r.mine, l.market ≠ k) :
    (positions r.c r.portfolio.key).filter (·.market = k) = [] ∧
    (positions r.after r.portfolio.key).filter (·.market = k) = [] := by
  refine ⟨List.filter_eq_nil_iff.mpr fun x mx => ?_, List.filter_eq_nil_iff.mpr fun x mx => ?_⟩
  · rw [decide_eq_true_eq]
    exact no x mx
  · rw [decide_eq_true_eq]
    intro e
    obtain ⟨y, my, -, -, ny⟩ := t.back mx
    exact no y my (ny.id.2.1.trans e)

/-! ### What closing does to the two sides of a market -/

def holdersOf (m : Rec.Market) (x : UInt8) : UInt64 := if x = SIDE_LONG then m.holdersLong else m.holdersShort
def factorOf (m : Rec.Market) (x : UInt8) : UInt64 := if x = SIDE_LONG then m.factorLong else m.factorShort
def oiOf (m : Rec.Market) (x : UInt8) : UInt64 := if x = SIDE_LONG then m.oiLong else m.oiShort

/-- What closing `l` leaves of the side `x` of its market. -/
structure SideAfter (m m' : Rec.Market) (l : Rec.Leg) (x : UInt8) : Prop where
  holders : (holdersOf m' x).toNat = (holdersOf m x).toNat - (if l.side = x then 1 else 0)
  oi : (oiOf m' x).toNat ≤ (oiOf m x).toNat
  alone : (holdersOf m' x).toNat = 0 → (factorOf m' x).toNat = Audit.FACTOR_ONE
  falls : (holdersOf m' x).toNat ≠ 0 → (factorOf m' x).toNat ≤ (factorOf m x).toNat
  kept : m'.status = STATUS_ACTIVE → FactorKept (factorOf m x).toNat → FactorKept (factorOf m' x).toNat
  active : m'.status = STATUS_ACTIVE → m'.oiLong.toNat = m'.oiShort.toNat
  empty : (holdersOf m' SIDE_LONG).toNat = 0 ∧ (holdersOf m' SIDE_SHORT).toNat = 0 → (oiOf m' x).toNat = 0
  /-- What the side counts covers what the exact sizes on it shrink to. -/
  covers : (holdersOf m' x).toNat ≠ 0 → (factorOf m' x).toNat ≠ 0 →
    (l.side = x ∧ factorOf m' x = factorOf m x ∧
      (oiOf m' x).toNat = (oiOf m x).toNat - contracts l m) ∨
    (l.side ≠ x ∧ factorOf m' x = factorOf m x ∧ (oiOf m' x).toNat = (oiOf m x).toNat) ∨
    (l.side ≠ x ∧ m'.status = STATUS_ACTIVE ∧ (oiOf m x).toNat = (oiOf m l.side).toNat ∧
      (factorOf m' x).toNat * (oiOf m l.side).toNat ≤
        (factorOf m x).toNat * (oiOf m' x).toNat ∧
      (oiOf m' x).toNat = (oiOf m l.side).toNat - contracts l m)

theorem sides_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine)
    (goes : r.Goes l) (x : UInt8) (two : x = SIDE_LONG ∨ x = SIDE_SHORT) :
    SideAfter (r.m l) (marketAt r.after l.market) l x := by
  have isC := goes_close goes
  have isM := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).1
  have old : Limits (r.m l) := (h.2.2.2.1 _ isM).1
  obtain ⟨-, -, -, wholeL, wholeS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := old
  have sides := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.1
  have open_ := goes_open goes
  obtain ⟨-, -, status, -, -, rawL, rawS, facL, facS, act, wind⟩ := othersInTheMarket r isC h l m goes
  have apart : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
  have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
  have differ' : SIDE_LONG ≠ SIDE_SHORT := by decide
  have active_ : (marketAt r.after l.market).status = STATUS_ACTIVE → (r.m l).status = STATUS_ACTIVE := fun a =>
    (status.resolve_right fun w => apart (a.symm.trans w)).symm.trans a
  have ends : (marketAt r.after l.market).status = STATUS_ACTIVE ∨
      (marketAt r.after l.market).status = STATUS_WINDDOWN := by
    rcases status with s | s
    · rw [s]
      by_cases on : (r.m l).status = STATUS_ACTIVE
      · exact .inl on
      have age : (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) := by
        rcases goes with ⟨-, broke⟩ | spent
        · exact closedAtAYoungPrice r isC h l m broke
        · exact .inr ⟨spent.2.1.2.2.2.2.1, spent.2.1.2.2.2.2.2⟩
      exact .inr (age.resolve_right fun g => on g.1)
    · exact .inr s
  have both : (r.m l).status = STATUS_ACTIVE → (r.m l).oiLong.toNat = (r.m l).oiShort.toNat := fun on =>
    congrArg _ ((h.2.2.2.1 _ isM).1.1 on)
  generalize marketAt r.after l.market = m' at *
  unfold Call.m at *
  generalize marketAt r.c l.market = m0 at *

  have equal : m'.status = STATUS_ACTIVE → m'.oiLong.toNat = m'.oiShort.toNat := fun a =>
    (act a).1.trans (act a).2.symm
  have one : FactorKept Audit.FACTOR_ONE := .inr (by decide)
  have zero : FactorKept 0 := .inl rfl
  have floor (v : Nat) (no : ¬ v * Audit.Positions.FACTOR_FLOOR < Audit.FACTOR_ONE) : FactorKept v :=
    .inr (by rw [Nat.mul_comm]; exact Nat.le_of_not_lt no)
  rcases sides with s | s | s
  · exact absurd s open_
  all_goals rcases two with rfl | rfl
  all_goals simp only [s, differ, differ', ↓reduceIte, Nat.sub_zero] at rawL rawS facL facS act wind
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, equal, ?_, ?_⟩
  all_goals simp only [holdersOf, factorOf, oiOf, s, differ, differ', ↓reduceIte, Nat.sub_zero, ne_eq,
    not_true_eq_false, not_false_eq_true, false_and, true_and, false_or, or_false, reduceCtorEq]
  -- what stands on each side, for both sides of the position and both sides of the market
  case inr.inl.inl.refine_1 =>
    omega
  case inr.inl.inl.refine_2 =>
    rcases ends with a | w
    · have eq := both (active_ a)
      obtain ⟨aL, aS⟩ := act a
      split at aL <;> split at aS <;> omega
    · have w' := wind w
      split at w'
      · rw [w'.1]
        exact Nat.zero_le _
      · rw [w'.1]
        exact Nat.sub_le ..
  case inr.inl.inl.refine_3 =>
    intro z
    rw [rawL] at z
    rw [facL]
    exact ite_eq_left z
  case inr.inl.inl.refine_4 =>
    intro nz
    rw [rawL] at nz
    rw [facL, ite_eq_right nz]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  case inr.inl.inl.refine_5 =>
    intro a was
    rw [facL]
    split
    · exact one
    rw [ite_eq_right (not_not_intro a)]
    split
    · exact zero
    · exact was
  case inr.inl.inl.refine_6 =>
    rintro ⟨z1, z2⟩
    rw [rawL] at z1
    rw [rawS] at z2
    rcases ends with a | w
    · have := (act a).1
      rw [ite_eq_left (Or.inr ⟨z1, z2⟩)] at this
      exact this
    · have w' := wind w
      rw [ite_eq_left ⟨z1, z2⟩] at w'
      rw [w'.1]
      rfl
  case inr.inl.inl.refine_7 =>
    intro nz nf
    rw [rawL] at nz
    have some : ¬ ((m0.holdersLong.toNat - 1) = 0 ∧ (m0.holdersShort.toNat - 0) = 0) :=
      fun e => nz e.1
    simp only [Nat.sub_zero] at some nz
    rcases ends with a | w
    · obtain ⟨aL, aS⟩ := act a
      have out : ¬ (m0.factorShort.toNat * (m0.oiLong.toNat - contracts l m0) /
          m0.oiLong.toNat * Audit.Positions.FACTOR_FLOOR < Audit.FACTOR_ONE) := fun o => by
        apply nf
        rw [facL, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_left o]
      rw [ite_eq_right (not_or.mpr ⟨out, some⟩)] at aL
      exact ⟨UInt64.toNat_inj.mp (by rw [facL, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_right out]), aL⟩
    · have na : m'.status ≠ STATUS_ACTIVE := fun a => apart (a.symm.trans w)
      have w' := wind w
      rw [ite_eq_right some] at w'
      exact ⟨UInt64.toNat_inj.mp (by rw [facL, ite_eq_right nz, ite_eq_left na]), w'.1⟩
  case inr.inl.inr.refine_1 =>
    omega
  case inr.inl.inr.refine_2 =>
    rcases ends with a | w
    · have eq := both (active_ a)
      obtain ⟨aL, aS⟩ := act a
      split at aL <;> split at aS <;> omega
    · have w' := wind w
      split at w'
      · rw [w'.2]
        exact Nat.zero_le _
      · rw [w'.2]
        exact Nat.le_refl _
  case inr.inl.inr.refine_3 =>
    intro z
    rw [rawS] at z
    rw [facS]
    exact ite_eq_left z
  case inr.inl.inr.refine_4 =>
    intro nz
    rw [rawS] at nz
    rw [facS, ite_eq_right nz]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm (_ : Nat)]
          exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  case inr.inl.inr.refine_5 =>
    intro a was
    rw [facS]
    split
    · exact one
    rw [ite_eq_right (not_not_intro a)]
    split
    · exact zero
    · exact floor _ (by assumption)
  case inr.inl.inr.refine_6 =>
    rintro ⟨z1, z2⟩
    rw [rawL] at z1
    rw [rawS] at z2
    rcases ends with a | w
    · have := (act a).2
      rw [ite_eq_left (Or.inr ⟨z1, z2⟩)] at this
      exact this
    · have w' := wind w
      rw [ite_eq_left ⟨z1, z2⟩] at w'
      rw [w'.2]
      rfl
  case inr.inl.inr.refine_7 =>
    intro nz nf
    rw [rawS] at nz
    have some : ¬ ((m0.holdersLong.toNat - 1) = 0 ∧ (m0.holdersShort.toNat - 0) = 0) :=
      fun e => nz e.2
    simp only [Nat.sub_zero] at some nz
    rcases ends with a | w
    · obtain ⟨aL, aS⟩ := act a
      have out : ¬ (m0.factorShort.toNat * (m0.oiLong.toNat - contracts l m0) /
          m0.oiLong.toNat * Audit.Positions.FACTOR_FLOOR < Audit.FACTOR_ONE) := fun o => by
        apply nf
        rw [facS, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_left o]
      rw [ite_eq_right (not_or.mpr ⟨out, some⟩)] at aS
      refine .inr ⟨a, (both (active_ a)).symm, ?_, aS⟩
      rw [facS, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_right out, aS]
      exact Nat.div_mul_le_self ..
    · have na : m'.status ≠ STATUS_ACTIVE := fun a => apart (a.symm.trans w)
      have w' := wind w
      rw [ite_eq_right some] at w'
      exact .inl ⟨UInt64.toNat_inj.mp (by rw [facS, ite_eq_right nz, ite_eq_left na]), congrArg _ w'.2⟩
  case inr.inr.inl.refine_1 =>
    omega
  case inr.inr.inl.refine_2 =>
    rcases ends with a | w
    · have eq := both (active_ a)
      obtain ⟨aL, aS⟩ := act a
      split at aL <;> split at aS <;> omega
    · have w' := wind w
      split at w'
      · rw [w'.1]
        exact Nat.zero_le _
      · rw [w'.2]
        exact Nat.le_refl _
  case inr.inr.inl.refine_3 =>
    intro z
    rw [rawL] at z
    rw [facL]
    exact ite_eq_left z
  case inr.inr.inl.refine_4 =>
    intro nz
    rw [rawL] at nz
    rw [facL, ite_eq_right nz]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm (_ : Nat)]
          exact Nat.mul_le_mul_right _ (Nat.sub_le ..))
  case inr.inr.inl.refine_5 =>
    intro a was
    rw [facL]
    split
    · exact one
    rw [ite_eq_right (not_not_intro a)]
    split
    · exact zero
    · exact floor _ (by assumption)
  case inr.inr.inl.refine_6 =>
    rintro ⟨z1, z2⟩
    rw [rawL] at z1
    rw [rawS] at z2
    rcases ends with a | w
    · have := (act a).1
      rw [ite_eq_left (Or.inr ⟨z1, z2⟩)] at this
      exact this
    · have w' := wind w
      rw [ite_eq_left ⟨z1, z2⟩] at w'
      rw [w'.1]
      rfl
  case inr.inr.inl.refine_7 =>
    intro nz nf
    rw [rawL] at nz
    have some : ¬ ((m0.holdersLong.toNat - 0) = 0 ∧ (m0.holdersShort.toNat - 1) = 0) :=
      fun e => nz e.1
    simp only [Nat.sub_zero] at some nz
    rcases ends with a | w
    · obtain ⟨aL, aS⟩ := act a
      have out : ¬ (m0.factorLong.toNat * (m0.oiShort.toNat - contracts l m0) /
          m0.oiShort.toNat * Audit.Positions.FACTOR_FLOOR < Audit.FACTOR_ONE) := fun o => by
        apply nf
        rw [facL, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_left o]
      rw [ite_eq_right (not_or.mpr ⟨out, some⟩)] at aL
      refine .inr ⟨a, (both (active_ a)), ?_, aL⟩
      rw [facL, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_right out, aL]
      exact Nat.div_mul_le_self ..
    · have na : m'.status ≠ STATUS_ACTIVE := fun a => apart (a.symm.trans w)
      have w' := wind w
      rw [ite_eq_right some] at w'
      exact .inl ⟨UInt64.toNat_inj.mp (by rw [facL, ite_eq_right nz, ite_eq_left na]), congrArg _ w'.2⟩
  case inr.inr.inr.refine_1 =>
    omega
  case inr.inr.inr.refine_2 =>
    rcases ends with a | w
    · have eq := both (active_ a)
      obtain ⟨aL, aS⟩ := act a
      split at aL <;> split at aS <;> omega
    · have w' := wind w
      split at w'
      · rw [w'.2]
        exact Nat.zero_le _
      · rw [w'.1]
        exact Nat.sub_le ..
  case inr.inr.inr.refine_3 =>
    intro z
    rw [rawS] at z
    rw [facS]
    exact ite_eq_left z
  case inr.inr.inr.refine_4 =>
    intro nz
    rw [rawS] at nz
    rw [facS, ite_eq_right nz]
    split
    · exact Nat.le_refl _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  case inr.inr.inr.refine_5 =>
    intro a was
    rw [facS]
    split
    · exact one
    rw [ite_eq_right (not_not_intro a)]
    split
    · exact zero
    · exact was
  case inr.inr.inr.refine_6 =>
    rintro ⟨z1, z2⟩
    rw [rawL] at z1
    rw [rawS] at z2
    rcases ends with a | w
    · have := (act a).2
      rw [ite_eq_left (Or.inr ⟨z1, z2⟩)] at this
      exact this
    · have w' := wind w
      rw [ite_eq_left ⟨z1, z2⟩] at w'
      rw [w'.2]
      rfl
  case inr.inr.inr.refine_7 =>
    intro nz nf
    rw [rawS] at nz
    have some : ¬ ((m0.holdersLong.toNat - 0) = 0 ∧ (m0.holdersShort.toNat - 1) = 0) :=
      fun e => nz e.2
    simp only [Nat.sub_zero] at some nz
    rcases ends with a | w
    · obtain ⟨aL, aS⟩ := act a
      have out : ¬ (m0.factorLong.toNat * (m0.oiShort.toNat - contracts l m0) /
          m0.oiShort.toNat * Audit.Positions.FACTOR_FLOOR < Audit.FACTOR_ONE) := fun o => by
        apply nf
        rw [facS, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_left o]
      rw [ite_eq_right (not_or.mpr ⟨out, some⟩)] at aS
      exact ⟨UInt64.toNat_inj.mp (by rw [facS, ite_eq_right nz, ite_eq_right (not_not_intro a), ite_eq_right out]), aS⟩
    · have na : m'.status ≠ STATUS_ACTIVE := fun a => apart (a.symm.trans w)
      have w' := wind w
      rw [ite_eq_right some] at w'
      exact ⟨UInt64.toNat_inj.mp (by rw [facS, ite_eq_right nz, ite_eq_left na]), w'.1⟩

/-! ### The sums over all portfolios -/

theorem one_sum (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {k : Pubkey} {g : Rec.Leg → Nat} {T T' : Nat}
    (before : ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf r.c r.pid r.dex.key p) → heldIn r.c ps k g ≤ T)
    (change : own r.after r.portfolio.key k g + T ≤ own r.c r.portfolio.key k g + T') (ps : List Pubkey)
    (once : ps.Nodup) (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex.key p) : heldIn r.after ps k g ≤ T' :=
  held_le (is_portfolio which h) before (fun q ne isQ => by simp only [positions, other_portfolio which h isQ ne])
    change ps once fun p m => (portfolio_iff which h p).mp (all p m)

theorem exact_eq_of {side : UInt8} (two : side = SIDE_LONG ∨ side = SIDE_SHORT) (m : Rec.Market) (x : Rec.Leg) :
    exactOn side m x = if x.side = side then
      (x.qty.toNat * (factorOf m side).toNat : Rat) / (x.factor.toNat * Audit.PARTS : Nat) else 0 := by
  unfold exactOn Audit.sideFactor factorOf
  split
  · next s =>
    rcases two with rfl | rfl
    · simp only [s, beq_self_eq_true, ↓reduceIte]
    · simp only [s, show (SIDE_SHORT == SIDE_LONG) = false by decide, show SIDE_SHORT ≠ SIDE_LONG by decide,
        Bool.false_eq_true, ↓reduceIte]
  · rfl

theorem exact_same {side : UInt8} (two : side = SIDE_LONG ∨ side = SIDE_SHORT) {m m' : Rec.Market}
    (same : factorOf m' side = factorOf m side) : exactOn side m' = exactOn side m := by
  funext x
  rw [exact_eq_of two, exact_eq_of two, same]

/-- Exact sizes of a side shrink at least as `a` to `b`, if the factor does. -/
theorem exact_scaled {side : UInt8} (two : side = SIDE_LONG ∨ side = SIDE_SHORT) {m m' : Rec.Market} {a b : Nat}
    (le : (factorOf m' side).toNat * a ≤ (factorOf m side).toNat * b) (x : Rec.Leg) :
    exactOn side m' x * (a : Rat) ≤ exactOn side m x * (b : Rat) := by
  rw [exact_eq_of two, exact_eq_of two]
  split
  · have n : x.qty.toNat * (factorOf m' side).toNat * a ≤ x.qty.toNat * (factorOf m side).toNat * b := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ le
    have c := Rat.natCast_le_natCast.mpr n
    simp only [Rat.natCast_mul] at c
    have inv : (0 : Rat) ≤ ((x.factor.toNat * Audit.PARTS : Nat) : Rat)⁻¹ := by
      rcases Nat.eq_zero_or_pos (x.factor.toNat * Audit.PARTS) with zero | pos
      · rw [zero]
        decide +kernel
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
    have := Rat.mul_le_mul_of_nonneg_right c inv
    rw [Rat.div_def, Rat.div_def]
    grind
  · rw [Rat.zero_mul, Rat.zero_mul]
    exact Rat.le_refl

theorem sum_scaled {α : Type} (f g : α → Rat) (a b : Rat) (h : ∀ x, f x * a ≤ g x * b) (xs : List α) :
    (xs.map f).sum * a ≤ (xs.map g).sum * b := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.map_nil, List.sum_nil, Rat.zero_mul, Rat.zero_mul]
    exact Rat.le_refl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have := h x
    grind

theorem held_scaled (c : Chain) (ps : List Pubkey) (k : Pubkey) (f g : Rec.Leg → Rat) (a b : Rat)
    (h : ∀ x, f x * a ≤ g x * b) : ExactSums.held c ps k f * a ≤ ExactSums.held c ps k g * b := by
  unfold ExactSums.held ExactSums.own
  exact sum_scaled _ _ a b (fun _ => sum_scaled f g a b h _) ps

theorem mine_own (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine) (g : Rec.Leg → Nat) :
    own r.c r.portfolio.key l.market g = g l := by
  unfold own
  rw [mine_here which h m]
  rfl

/-- The exact sizes on each side stay within what the market counts. -/
theorem size_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex.key p) (k : Pubkey) (isM : MarketOf r.c r.pid r.dex.key k)
    (side : UInt8) (two : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (count : heldIn r.after ps k (holds side) ≤ (holdersOf (marketAt r.after k) side).toNat) :
    0 ≤ withoutHolder r.after ps k side := by
  obtain ⟨L, A, t⟩ := table which h
  have old : ∀ qs : List Pubkey, qs.Nodup → (∀ q ∈ qs, PortfolioOf r.c r.pid r.dex.key q) →
      ExactSums.held r.c qs k (exactOn side (marketAt r.c k)) ≤ ((oiOf (marketAt r.c k) side).toNat : Rat) := by
    intro qs a b
    have sums := h.2.1 qs a b k isM
    have := show 0 ≤ withoutHolder r.c qs k side by
      rcases two with rfl | rfl
      · exact sums.2.2.1
      · exact sums.2.2.2.1
    rw [ExactSums.withoutHolder_eq] at this
    change 0 ≤ ((oiOf (marketAt r.c k) side).toNat : Rat) - _ at this
    grind
  change 0 ≤ ((oiOf (marketAt r.after k) side).toNat : Rat) -
    ExactSums.held r.after ps k (exactOn side (marketAt r.after k))
  -- nothing of mine grows
  have shrink (d : Rat) (less : ExactSums.own r.after r.portfolio.key k (exactOn side (marketAt r.c k)) + d ≤
        ExactSums.own r.c r.portfolio.key k (exactOn side (marketAt r.c k))) :
      ExactSums.held r.after ps k (exactOn side (marketAt r.c k)) ≤
        ((oiOf (marketAt r.c k) side).toNat : Rat) - d :=
    ExactSums.held_le (P := PortfolioOf r.c r.pid r.dex.key) (is_portfolio which h) old
      (fun q ne isQ => by simp only [positions, other_portfolio which h isQ ne])
      (ExactSums.own_nonneg _ _ _ _ _) less ps once fun p m => (portfolio_iff which h p).mp (all p m)
  have nil (c : Chain) (f : Rec.Leg → Rat) (e : (positions c r.portfolio.key).filter (·.market = k) = []) :
      ExactSums.own c r.portfolio.key k f = 0 := by
    unfold ExactSums.own
    rw [e]
    rfl
  have one (c : Chain) (x : Rec.Leg) (f : Rec.Leg → Rat) (e : (positions c r.portfolio.key).filter (·.market =
      k) = [x]) :
      ExactSums.own c r.portfolio.key k f = f x := by
    unfold ExactSums.own
    rw [e]
    exact Rat.add_zero _
  by_cases mineIs : ∃ l ∈ r.mine, l.market = k
  · obtain ⟨l, m, rfl⟩ := mineIs
    have before := one r.c l (exactOn side (marketAt r.c l.market)) (mine_here which h m)
    by_cases goes : r.Goes l
    · have S := sides_after which h m goes side two
      have gone := nil r.after (exactOn side (marketAt r.c l.market)) (gone_here which h t m (.inl goes))
      have nothing (e : ExactSums.held r.after ps l.market (exactOn side (marketAt r.after l.market)) = 0) :
          0 ≤ ((oiOf (marketAt r.after l.market) side).toNat : Rat) -
            ExactSums.held r.after ps l.market (exactOn side (marketAt r.after l.market)) := by
        have : (0 : Rat) ≤ ((oiOf (marketAt r.after l.market) side).toNat : Rat) := Rat.natCast_nonneg
        grind
      by_cases alone : (holdersOf (marketAt r.after l.market) side).toNat = 0
      · rw [alone] at count
        exact nothing (ExactSums.held_none (Nat.le_zero.mp count))
      by_cases out : (factorOf (marketAt r.after l.market) side).toNat = 0
      · have zero : exactOn side (marketAt r.after l.market) = fun _ => 0 := by
          funext x
          rw [exact_eq_of two, out]
          split
          · rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
          · rfl
        refine nothing ?_
        rw [zero]
        have z (xs : List Rec.Leg) : (xs.map fun _ => (0 : Rat)).sum = 0 := by
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, ih]
            exact Rat.add_zero 0
        unfold ExactSums.held ExactSums.own
        induction ps with
        | nil => rfl
        | cons p ps _ =>
          clear once all count
          have zs : ∀ qs : List Pubkey, (qs.map fun q => (((positions r.after q).filter (·.market = l.market)).map
              fun _ => (0 : Rat)).sum).sum = 0 := by
            intro qs
            induction qs with
            | nil => rfl
            | cons q qs ih =>
              rw [List.map_cons, List.sum_cons, ih, z]
              exact Rat.add_zero 0
          exact zs _
      rcases S.covers alone out with ⟨own_, factor, oi⟩ | ⟨ne, factor, oi⟩ | ⟨ne, -, equal, cut, oi⟩
      · change factorOf (marketAt r.after l.market) side = factorOf (marketAt r.c l.market) side at factor
        change (oiOf (marketAt r.after l.market) side).toNat =
          (oiOf (marketAt r.c l.market) side).toNat - contracts l (marketAt r.c l.market) at oi
        rw [exact_same two factor]
        have written := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.2.2.1 (goes_open goes)
        have le : (contracts l (marketAt r.c l.market) : Rat) ≤ exactOn side (marketAt r.c l.market) l :=
          own_ ▸ ExactSums.contracts_le_exact (UInt64.lt_iff_toNat_lt.mp written.1)
        have held := shrink (exactOn side (marketAt r.c l.market) l) (by
          rw [gone, before, Rat.zero_add]
          exact Rat.le_refl)
        have cast : ((oiOf (marketAt r.c l.market) side).toNat : Rat) ≤
            (((oiOf (marketAt r.after l.market) side).toNat + contracts l (marketAt r.c l.market) : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (by omega)
        rw [Rat.natCast_add] at cast
        grind
      · change factorOf (marketAt r.after l.market) side = factorOf (marketAt r.c l.market) side at factor
        change (oiOf (marketAt r.after l.market) side).toNat = (oiOf (marketAt r.c l.market) side).toNat at oi
        rw [exact_same two factor, oi]
        have held := shrink 0 (by
          rw [gone, before, Rat.add_zero]
          exact ExactSums.exact_nonneg _ _ _)
        grind
      · change (oiOf (marketAt r.c l.market) side).toNat = (oiOf (marketAt r.c l.market) l.side).toNat at equal
        change (factorOf (marketAt r.after l.market) side).toNat * (oiOf (marketAt r.c l.market) l.side).toNat ≤
          (factorOf (marketAt r.c l.market) side).toNat * (oiOf (marketAt r.after l.market) side).toNat at cut
        change (oiOf (marketAt r.after l.market) side).toNat =
          (oiOf (marketAt r.c l.market) l.side).toNat - contracts l (marketAt r.c l.market) at oi
        have held := shrink 0 (by
          rw [gone, before, Rat.add_zero]
          exact ExactSums.exact_nonneg _ _ _)
        rw [← equal] at cut oi
        by_cases empty : (oiOf (marketAt r.c l.market) side).toNat = 0
        · have falls := S.falls alone
          have le := held_scaled r.after ps l.market (exactOn side (marketAt r.after l.market))
            (exactOn side (marketAt r.c l.market)) ((1 : Nat) : Rat) ((1 : Nat) : Rat) fun x =>
            exact_scaled two (by rw [Nat.mul_one, Nat.mul_one]; exact falls) x
          rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, Rat.mul_one] at le
          rw [empty] at held
          rw [oi, empty, Nat.zero_sub]
          rw [show ((0 : Nat) : Rat) = 0 from rfl] at held ⊢
          grind
        · have le := held_scaled r.after ps l.market (exactOn side (marketAt r.after l.market))
            (exactOn side (marketAt r.c l.market)) ((oiOf (marketAt r.c l.market) side).toNat : Rat)
            ((oiOf (marketAt r.after l.market) side).toNat : Rat) fun x => exact_scaled two cut x
          have pos : (0 : Rat) < ((oiOf (marketAt r.c l.market) side).toNat : Rat) :=
            Rat.natCast_pos.mpr (Nat.pos_of_ne_zero empty)
          have right := Rat.mul_le_mul_of_nonneg_right (show
              ExactSums.held r.after ps l.market (exactOn side (marketAt r.c l.market)) ≤
                ((oiOf (marketAt r.c l.market) side).toNat : Rat) by grind)
            (Rat.natCast_nonneg (a := (oiOf (marketAt r.after l.market) side).toNat))
          have both := Rat.le_trans le right
          rw [Rat.mul_comm ((oiOf (marketAt r.c l.market) side).toNat : Rat)] at both
          have := Rat.le_of_mul_le_mul_right both pos
          grind
    · have moved := onlyMoneyMoves which h m goes
      change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
      have factor : factorOf (marketAt r.after l.market) side = factorOf (marketAt r.c l.market) side := by
        unfold factorOf
        rw [moved]
      have oi : oiOf (marketAt r.after l.market) side = oiOf (marketAt r.c l.market) side := by
        unfold oiOf
        rw [moved]
      rw [exact_same two factor, oi]
      have held := shrink 0 (by
        rw [before, Rat.add_zero]
        by_cases done : r.Done l
        · rw [nil r.after _ (gone_here which h t m (.inr done))]
          exact ExactSums.exact_nonneg _ _ _
        · obtain ⟨l', m', n⟩ := t.forth m goes done
          rw [one r.after l' _ (stays_here which h t m m' n)]
          obtain ⟨-, -, s, q⟩ := n.id
          have f : l'.factor = l.factor := by rw [n.same]
          rw [exact_eq_of two, exact_eq_of two, ← s, ← q, f]
          exact Rat.le_refl)
      grind
  · have no : ∀ l ∈ r.mine, l.market ≠ k := fun l m e => mineIs ⟨l, m, e⟩
    have same : marketAt r.after k = marketAt r.c k := by
      rcases kinds which h k with rfl | some | same
      · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
      · exact absurd some mineIs
      · unfold marketAt
        rw [same]
    rw [same]
    have held := shrink 0 (by
      rw [nil r.after _ (none_here t no).2, nil r.c _ (none_here t no).1, Rat.add_zero]
      exact Rat.le_refl)
    grind

theorem sums_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (ps : List Pubkey) (once : ps.Nodup)
    (all : ∀ p ∈ ps, PortfolioOf r.after r.pid r.dex.key p) (k : Pubkey) (isM : MarketOf r.after r.pid r.dex.key k) :
    let m := marketAt r.after k
    heldIn r.after ps k (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
    heldIn r.after ps k (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
    0 ≤ withoutHolder r.after ps k SIDE_LONG ∧ 0 ≤ withoutHolder r.after ps k SIDE_SHORT ∧
    heldIn r.after ps k (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn r.after ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤ m.activeLegs.toNat := by
  have isM := (market_iff which h k).mp isM
  have old := fun ps a b => h.2.1 ps a b k isM
  obtain ⟨L, A, t⟩ := table which h
  dsimp only
  suffices change :
      own r.after r.portfolio.key k (holds SIDE_LONG) + (marketAt r.c k).holdersLong.toNat ≤
        own r.c r.portfolio.key k (holds SIDE_LONG) + (marketAt r.after k).holdersLong.toNat ∧
      own r.after r.portfolio.key k (holds SIDE_SHORT) + (marketAt r.c k).holdersShort.toNat ≤
        own r.c r.portfolio.key k (holds SIDE_SHORT) + (marketAt r.after k).holdersShort.toNat ∧
      own r.after r.portfolio.key k (·.posPnl.toNat) + (marketAt r.c k).totalPosPnl.toNat ≤
        own r.c r.portfolio.key k (·.posPnl.toNat) + (marketAt r.after k).totalPosPnl.toNat ∧
      own r.after r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) +
        (marketAt r.c k).activeLegs.toNat ≤
        own r.c r.portfolio.key k (fun l => if l.side = SIDE_FLAT then 0 else 1) +
          (marketAt r.after k).activeLegs.toNat by
    have long := one_sum which h (fun ps a b => (old ps a b).1) change.1 ps once all
    have short := one_sum which h (fun ps a b => (old ps a b).2.1) change.2.1 ps once all
    exact ⟨long, short, size_after which h ps once all k isM _ (.inl rfl) long,
      size_after which h ps once all k isM _ (.inr rfl) short,
      one_sum which h (fun ps a b => (old ps a b).2.2.2.2.1) change.2.2.1 ps once all,
      one_sum which h (fun ps a b => (old ps a b).2.2.2.2.2) change.2.2.2 ps once all⟩
  by_cases mineIs : ∃ l ∈ r.mine, l.market = k
  · obtain ⟨l, m, rfl⟩ := mineIs
    have owed := (marketMoney r which h l m).2.2.2.2.2
    change _ = (marketAt r.c l.market).totalPosPnl.toNat + _ at owed
    have sides := ((h.2.2.1 _ (is_portfolio which h)).2.2.2 l m).2.2.2.1
    have nil (g : Rec.Leg → Nat) (e : (positions r.after r.portfolio.key).filter (·.market = l.market) = []) :
        own r.after r.portfolio.key l.market g = 0 := by
      unfold own
      rw [e]
      rfl
    simp only [mine_own which h m]
    by_cases goes : r.Goes l
    · simp only [nil _ (gone_here which h t m (.inl goes))]
      have isC := goes_close goes
      obtain ⟨-, legs, -⟩ := othersInTheMarket r isC h l m goes
      change _ + 1 = (marketAt r.c l.market).activeLegs.toNat at legs
      have long := (sides_after which h m goes SIDE_LONG (.inl rfl)).holders
      have short := (sides_after which h m goes SIDE_SHORT (.inr rfl)).holders
      change (marketAt r.after l.market).holdersLong.toNat = (marketAt r.c l.market).holdersLong.toNat - _ at long
      change (marketAt r.after l.market).holdersShort.toNat = (marketAt r.c l.market).holdersShort.toNat - _ at short
      have open_ := goes_open goes
      have differ : SIDE_SHORT ≠ SIDE_LONG := by decide
      unfold holds
      rw [ite_eq_right open_]
      rcases sides with s | s | s
      · exact absurd s open_
      · simp only [s, ↓reduceIte] at long short ⊢
        simp only [differ.symm, ↓reduceIte] at short ⊢
        omega
      · simp only [s, differ, differ.symm, ↓reduceIte] at long short ⊢
        omega
    · have moved := onlyMoneyMoves which h m goes
      have a : (marketAt r.after l.market).holdersLong = (marketAt r.c l.market).holdersLong := by
        change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
        rw [moved]
      have b : (marketAt r.after l.market).holdersShort = (marketAt r.c l.market).holdersShort := by
        change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
        rw [moved]
      have c : (marketAt r.after l.market).activeLegs = (marketAt r.c l.market).activeLegs := by
        change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
        rw [moved]
      rw [a, b, c]
      by_cases done : r.Done l
      · simp only [nil _ (gone_here which h t m (.inr done))]
        have all := done.2
        omega
      · obtain ⟨l', m', n⟩ := t.forth m goes done
        have one (g : Rec.Leg → Nat) : own r.after r.portfolio.key l.market g = g l' := by
          unfold own
          rw [stays_here which h t m m' n]
          rfl
        simp only [one]
        obtain ⟨-, -, side, -⟩ := n.id
        have gain := n.unpaid
        unfold holds
        rw [← side]
        omega
  · have no : ∀ l ∈ r.mine, l.market ≠ k := fun l m e => mineIs ⟨l, m, e⟩
    have same : marketAt r.after k = marketAt r.c k := by
      rcases kinds which h k with rfl | some | same
      · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
      · exact absurd some mineIs
      · unfold marketAt
        rw [same]
    have nil (g : Rec.Leg → Nat) : own r.after r.portfolio.key k g = 0 := by
      unfold own
      rw [(none_here t no).2]
      rfl
    simp only [nil, same, Nat.zero_add]
    exact ⟨Nat.le_add_left .., Nat.le_add_left .., Nat.le_add_left .., Nat.le_add_left ..⟩

/-! ### The portfolios -/

theorem flat_zero {l l' : Rec.Leg} (n : Now r l l') (empty : l.qty = 0) :
    l'.lockedMm = 0 ∧ l'.cachedMm = 0 ∧ l'.cachedIm = 0 := by
  have none : mm l (r.m l) = 0 := flat_mm empty _
  refine ⟨UInt64.toNat_inj.mp (n.lock.trans ?_), UInt64.toNat_inj.mp (n.mm.trans none),
    UInt64.toNat_inj.mp (n.im.trans (flat_mm empty _))⟩
  unfold lockOf Call.lacks Call.kept
  rw [none, Nat.min_zero, Nat.zero_sub, Nat.zero_min]
  rfl

theorem portfolios_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (p : Pubkey)
    (hp : PortfolioOf r.after r.pid r.dex.key p) :
    SumsExact (r.after.acctOrEmpty p).data ∧
    (∀ j < 8, (positionIn (r.after.acctOrEmpty p).data j).active = 0 →
      positionIn (r.after.acctOrEmpty p).data j = noPosition) ∧ ((positions r.after p).map (·.marketId)).Nodup ∧
    ∀ x ∈ positions r.after p, MarketOf r.after r.pid r.dex.key x.market ∧
      x.marketId = (marketAt r.after x.market).marketId ∧ (x.side ≠ SIDE_FLAT ∨ 0 < x.posPnl) ∧
      (x.side = SIDE_FLAT ∨ x.side = SIDE_LONG ∨ x.side = SIDE_SHORT) ∧ (x.side = SIDE_FLAT ↔ x.qty = 0) ∧
      (x.side ≠ SIDE_FLAT → 0 < x.factor ∧ sideFactor x (marketAt r.after x.market) ≤ x.factor) ∧
      (x.side ≠ SIDE_FLAT → (marketAt r.after x.market).status ≠ STATUS_RESOLVED) ∧
      x.cachedMm.toNat ≤ 2 ^ 57 ∧ x.cachedIm.toNat ≤ 2 ^ 57 := by
  have hp := (portfolio_iff which h p).mp hp
  obtain ⟨totals, free, once, each⟩ := h.2.2.1 p hp
  have differ : STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
  have rule {k : Pubkey} (isM : MarketOf r.c r.pid r.dex.key k) (live : (marketAt r.c k).status ≠ STATUS_RESOLVED) :
      (marketAt r.after k).status ≠ STATUS_RESOLVED := by
    rcases (rules which h isM).2 with s | s
    · rw [s]
      exact live
    · rw [s]
      exact differ
  by_cases mine_ : p = r.portfolio.key
  · subst mine_
    obtain ⟨L, A, t⟩ := table which h
    refine ⟨⟨?_, ?_, ?_, fun j small => ?_⟩, t.empty, ids_after t, fun x mx => ?_⟩
    · rw [active_sum]
      exact t.sums.1
    · rw [active_sum]
      exact t.sums.2.1
    · rw [active_sum]
      exact t.sums.2.2
    · intro x which_
      by_cases none : x.active = 0
      · have : x = noPosition := t.empty j small none
        rw [this]
        exact ⟨rfl, rfl, rfl⟩
      · have flat := which_.resolve_left none
        have mx : x ∈ r.mine' := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr small, rfl⟩, by simpa using none⟩
        obtain ⟨l, m, -, -, n⟩ := t.back mx
        exact flat_zero n ((each l m).2.2.2.2.1.mp (n.id.2.2.1.trans flat))
    · obtain ⟨l, m, fine, some, n⟩ := t.back mx
      obtain ⟨id, market, side, raw⟩ := n.id
      obtain ⟨isM, name, -, sides, flat, written, live⟩ := each l m
      have factor : x.factor = l.factor := by rw [n.same]
      have falls : x.side ≠ SIDE_FLAT → 0 < x.factor ∧ sideFactor x (marketAt r.after x.market) ≤ x.factor := by
        have moved := onlyMoneyMoves which h m fine
        change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
        intro o
        have same : sideFactor x (marketAt r.after x.market) = sideFactor l (marketAt r.c l.market) := by
          rw [← market]
          unfold sideFactor
          rw [← side, moved]
        rw [same, factor]
        exact written (side ▸ o)
      rw [← market, ← id, ← side, ← raw, (rules which h isM).1]
      have small := MarginBound.recorded h.2
        (show PortfolioOf r.c r.pid r.dex.key r.portfolio.key from hp) m
      refine ⟨(market_iff which h _).mpr isM, name, ?_, sides, flat, by rw [market, side]; exact falls,
        fun o => rule isM (live.1 o),
        by rw [n.mm]; exact small.1, by rw [n.im]; exact small.2⟩
      by_cases f : l.side = SIDE_FLAT
      · refine .inr (UInt64.lt_iff_toNat_lt.mpr ?_)
        rw [n.unpaid]
        have ne : r.gain l ≠ r.paid l := fun e => some ⟨f, e⟩
        have le := paid_le_gain r l
        change 0 < _
        omega
      · exact .inl f
  · have same := other_portfolio which h hp mine_
    have pos_ : positions r.after p = positions r.c p := by unfold positions; rw [same]
    rw [same, pos_]
    refine ⟨totals, free, once, fun x mx => ?_⟩
    obtain ⟨isM, name, a, b, c, written, live⟩ := each x mx
    rw [(rules which h isM).1]
    refine ⟨(market_iff which h _).mpr isM, name, a, b, c, fun o => ?_, fun o => rule isM (live.1 o), live.2⟩
    obtain ⟨pos, le⟩ := written o
    refine ⟨pos, ?_⟩
    have two := b.resolve_left o
    have is (m : Rec.Market) : sideFactor x m = factorOf m x.side := by
      unfold sideFactor factorOf
      rcases two with s | s
      · rw [s]
        rfl
      · rw [s]
        rfl
    rw [is] at le ⊢
    refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans ?_ (UInt64.le_iff_toNat_le.mp le))
    have money (l : Rec.Leg) (m : l ∈ r.mine) (fine : ¬ r.Goes l) :
        factorOf (marketAt r.after l.market) x.side = factorOf (marketAt r.c l.market) x.side := by
      have moved := onlyMoneyMoves which h m fine
      change marketAt r.after l.market = withPool_ (marketAt r.c l.market) (marketAt r.after l.market) at moved
      unfold factorOf
      rw [moved]
    by_cases mineIs : ∃ l ∈ r.mine, l.market = x.market
    · obtain ⟨l, m, e⟩ := mineIs
      rw [← e]
      by_cases goes : r.Goes l
      · have isM' : MarketOf r.after r.pid r.dex.key x.market := (market_iff which h _).mpr isM
        have afterP : PortfolioOf r.after r.pid r.dex.key p := (portfolio_iff which h p).mpr hp
        have counts := sums_after which h [p] (by simp) (by simpa using afterP) x.market isM'
        have count : heldIn r.after [p] x.market (holds x.side) ≤ (holdersOf (marketAt r.after x.market)
            x.side).toNat := by
          rcases two with s | s
          · rw [s]
            exact counts.1
          · rw [s]
            exact counts.2.1
        have here : x ∈ (positions r.after p).filter (·.market = x.market) :=
          List.mem_filter.mpr ⟨by rw [pos_]; exact mx, by simp⟩
        have some : 1 ≤ heldIn r.after [p] x.market (holds x.side) := by
          rw [Percolator.Core.Proofs.SaneStep.heldIn_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero]
          have one : holds x.side x = 1 := ite_eq_left rfl
          rw [← one]
          exact Percolator.Core.Proofs.SaneStep.le_sum (holds x.side) here
        have falls := (sides_after which h m goes x.side two).falls (by rw [e]; omega)
        exact falls
      · rw [money l m goes]
        exact Nat.le_refl _
    · have no : marketAt r.after x.market = marketAt r.c x.market := by
        rcases kinds which h x.market with e | some | same
        · exact absurd (isM.2.1.symm.trans (e ▸ (is_portfolio which h).2.1)) (by decide)
        · exact absurd some mineIs
        · unfold marketAt
          rw [same]
      rw [no]
      exact Nat.le_refl _

/-! ### The limits of the program -/

theorem le_nat {a b : UInt64} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le

/-- Lent cross-margin buffer after a call: the pool is empty, or nothing is lent. -/
theorem lending_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) {l : Rec.Leg} (m : l ∈ r.mine)
    (old : Lending (r.m l)) : Lending (marketAt r.after l.market) := by
  obtain ⟨either, limit, ratio⟩ := old
  have only := only_sides which h m
  have bps : (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps := by rw [only]
  have num : (marketAt r.after l.market).resolvedNum = (r.m l).resolvedNum := by rw [only]
  have den : (marketAt r.after l.market).resolvedDen = (r.m l).resolvedDen := by rw [only]
  obtain ⟨pool, -, lent, -, -⟩ := marketMoney r which h l m
  have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
  have side : (r.m l).realizedPool.toNat = 0 ∨ (r.m l).crossMarginLent.toNat = 0 :=
    either.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
  refine ⟨?_, fun none_ => ?_, by rw [num, den]; exact ratio⟩
  · by_cases now : (marketAt r.after l.market).crossMarginLent = 0
    · exact .inr now
    · refine .inl (zero _ ?_)
      have some_ : (marketAt r.after l.market).crossMarginLent.toNat ≠ 0 := fun e => now (zero _ e)
      omega
  · rw [bps] at none_
    have was : (r.m l).crossMarginLent.toNat = 0 := by rw [limit none_]; rfl
    have paid : r.paid l ≤ (r.m l).realizedPool.toNat := by
      have nothing : funds (r.m l) = (r.m l).realizedPool.toNat := by
        unfold funds
        rw [none_]
        simp
      unfold Call.paid Positions.payable
      dsimp only
      split
      · exact Nat.zero_le _
      split <;> omega
    exact zero _ (by omega)

theorem limits_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey)
    (isM : MarketOf r.after r.pid r.dex.key k) : Limits (marketAt r.after k) := by
  have isM := (market_iff which h k).mp isM
  have old := (h.2.2.2.1 k isM).1
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (isM.2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · have hasPrice : (marketAt r.c l.market).markPrice ≠ 0 :=
      Percolator.Core.Proofs.SaneStep.priced h.2 (is_portfolio which h) m
    by_cases goes : r.Goes l
    · have isC := goes_close goes
      obtain ⟨only, -, status, -, -, -⟩ := othersInTheMarket r isC h l m goes
      have SL := sides_after which h m goes SIDE_LONG (.inl rfl)
      have SS := sides_after which h m goes SIDE_SHORT (.inr rfl)
      have lending := lending_after which h m
      have open_ := goes_open goes
      have age : (r.m l).status = STATUS_WINDDOWN ∨ ((r.m l).status = STATUS_ACTIVE ∧ Young r.c (r.m l)) := by
        rcases goes with ⟨-, broke⟩ | spent
        · exact closedAtAYoungPrice r isC h l m broke
        · exact .inr ⟨spent.2.1.2.2.2.2.1, spent.2.1.2.2.2.2.2⟩
      have apart : STATUS_ACTIVE ≠ STATUS_WINDDOWN := by decide
      unfold Call.m at age status only lending SL SS
      generalize marketAt r.after l.market = m' at *
      generalize marketAt r.c l.market = m0 at *
      obtain ⟨-, oiL, oiS, wholeL, wholeS, maxL, maxS, -, -, -, value, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -,
        kept, keys⟩ := old
      have ends : m'.status = STATUS_ACTIVE ∨ m'.status = STATUS_WINDDOWN := by
        rcases status with s | s
        · rw [s]
          exact age.symm.imp (·.1) id
        · exact .inr s
      have was : m'.status = STATUS_ACTIVE → m0.status = STATUS_ACTIVE := fun a =>
        (status.resolve_right fun w => apart (a.symm.trans w)).symm.trans a
      have none (x : UInt64) (e : x = 0) : x.toNat = 0 := by
        rw [e]
        rfl
      have zero (x : UInt64) (e : x.toNat = 0) : x = 0 := UInt64.toNat_inj.mp e
      have whole {x : UInt8} (S : SideAfter m0 m' l x) (w : (factorOf m0 x).toNat ≤ Audit.FACTOR_ONE) :
          (factorOf m' x).toNat ≤ Audit.FACTOR_ONE := by
        by_cases e : (holdersOf m' x).toNat = 0
        · rw [S.alone e]
          exact Nat.le_refl _
        · exact Nat.le_trans (S.falls e) w
      have fewL : m'.oiLong.toNat ≤ m0.oiLong.toNat := SL.oi
      have fewS : m'.oiShort.toNat ≤ m0.oiShort.toNat := SS.oi
      have resolved : STATUS_ACTIVE ≠ STATUS_RESOLVED ∧ STATUS_WINDDOWN ≠ STATUS_RESOLVED := by decide
      have live : m'.status ≠ STATUS_RESOLVED := fun done =>
        ends.elim (fun a => resolved.1 (a.symm.trans done)) (fun w => resolved.2 (w.symm.trans done))
      have rem : m'.remLong = m0.remLong ∧ m'.remShort = m0.remShort := by
        constructor <;> rw [only]
      have mark : m'.markPrice = m0.markPrice := by rw [only]
      have stillKept : m'.status = STATUS_ACTIVE →
          FactorKept m'.factorLong.toNat ∧ FactorKept m'.factorShort.toNat := fun on =>
        ⟨SL.kept on (kept (was on)).1, SS.kept on (kept (was on)).2⟩
      have c1 : m'.status = STATUS_ACTIVE → m'.oiLong = m'.oiShort := fun a => UInt64.toNat_inj.mp (SL.active a)
      have c4 : m'.factorLong.toNat ≤ Audit.FACTOR_ONE := whole SL wholeL
      have c5 : m'.factorShort.toNat ≤ Audit.FACTOR_ONE := whole SS wholeS
      have c8 : m'.holdersLong = 0 → m'.factorLong.toNat = Audit.FACTOR_ONE := fun e => SL.alone (none _ e)
      have c9 : m'.holdersShort = 0 → m'.factorShort.toNat = Audit.FACTOR_ONE := fun e => SS.alone (none _ e)
      have c10 : m'.holdersLong = 0 ∧ m'.holdersShort = 0 → m'.oiLong = 0 ∧ m'.oiShort = 0 := fun e =>
        ⟨zero _ (SL.empty ⟨none _ e.1, none _ e.2⟩), zero _ (SS.empty ⟨none _ e.1, none _ e.2⟩)⟩
      have c11 : max m'.oiLong.toNat m'.oiShort.toNat * m'.markPrice.toNat ≤
          MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat := by
        rw [mark]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) value
      rw [only] at stillKept lending c1 c4 c5 c8 c9 c10 c11 rem live ⊢
      exact ⟨c1, UInt64.le_iff_toNat_le.mpr (Nat.le_trans fewL (UInt64.le_iff_toNat_le.mp oiL)),
        UInt64.le_iff_toNat_le.mpr (Nat.le_trans fewS (UInt64.le_iff_toNat_le.mp oiS)), c4, c5,
        maxL, maxS, c8, c9, c10, c11, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        fun z => absurd z hasPrice, fun done => absurd done live, stillKept, keys.1, keys.2.1, lending keys.2.2⟩
    · have noLoan : (marketAt r.after l.market).status = STATUS_RESOLVED →
          (marketAt r.after l.market).crossMarginLent = 0 := by
        intro done
        have was : (marketAt r.c l.market).status = STATUS_RESOLVED := by
          rw [onlyMoneyMoves which h m goes] at done
          exact done
        have none_ : (marketAt r.c l.market).crossMarginLent = 0 :=
          (old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 was
        have unpaid : r.paid l = 0 := by
          have closed_ : STATUS_RESOLVED ≠ STATUS_ACTIVE := by decide
          unfold Call.paid Positions.payable Call.m
          exact ite_eq_left fun p => closed_ (was.symm.trans p)
        have money := (marketMoney r which h l m).2.2.1
        unfold Call.m at money
        rw [unpaid, none_] at money
        apply UInt64.toNat_inj.mp
        change _ = 0
        simp only [Nat.zero_sub, Nat.add_zero, show (0 : UInt64).toNat = 0 from rfl] at money
        omega
      have lending := lending_after which h m
      rw [onlyMoneyMoves which h m goes] at noLoan lending ⊢
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -, kept,
        keys⟩ := old
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        fun z => absurd z hasPrice,
        noLoan, kept, keys.1, keys.2.1, lending keys.2.2⟩
  · unfold marketAt at old ⊢
    rw [same]
    exact old

/-- No trade, so the premium is as old as before. -/
theorem started_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) (k : Pubkey)
    (isM : MarketOf r.after r.pid r.dex.key k) :
    (marketAt r.after k).premiumSlot.toNat ≤ r.after.slot.toNat := by
  refine Nat.le_trans ?_ (Percolator.DexSol.later r h.1)
  have was := (h.2.2.2.1 k ((market_iff which h k).mp isM)).2
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · exact absurd (((market_iff which h _).mp isM).2.1.symm.trans (is_portfolio which h).2.1) (by decide)
  · rw [only_sides which h m]
    exact was
  · unfold marketAt at was ⊢
    rw [same]
    exact was

/-! ### Sentence 6 -/

theorem sane_after (which : r.isRefresh ∨ r.isClose) (h : r.Happened) : Sane r.after r.pid r.dex.key := by
  refine ⟨sums_after which h, portfolios_after which h, fun k isM => ⟨limits_after which h k isM,
      started_after which h k isM⟩,
    fun k is => ?_⟩
  rcases is with ⟨eDex, isDex⟩ | is
  · have isP := is_portfolio which h
    rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
    · obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
      exact absurd (isDex.2.1.symm.trans (mine_.2.2.trans isP.2.1)) (by decide)
    · have isM := ((h.2.2.1 _ isP).2.2.2 l m).1
      exact absurd (isDex.2.1.symm.trans ((market_account which h m).2.1.trans isM.2.1)) (by decide)
    · exact dex_rich (h.2.2.2.2 k) eDex isDex same
  have is := is.imp (market_iff which h k).mp (portfolio_iff which h k).mp
  have old := h.2.2.2.2 k (.inr is)
  rcases kinds which h k with rfl | ⟨l, m, rfl⟩ | same
  · obtain ⟨-, mine_, -⟩ := PortfolioRan.onlyTheseAccounts r which h.1
    exact fun z => old ((congrArg ChainAcct.lamports mine_.2.1).symm.trans z)
  · rw [(market_account which h m).2.2]
    exact old
  · rw [same]
    exact old

theorem headerStays : HeaderStays := by
  intro op r which h
  obtain ⟨L, A, t⟩ := table which h
  obtain ⟨-, isP, perm, -⟩ := PortfolioRan.wholePortfolio r which h
  refine ⟨t.header, t.mark.1, t.mark.2, (portfolio_iff which h _).mpr isP,
      fun a member => (market_iff which h _).mpr ?_⟩
  obtain ⟨l, m, is⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem member))
  exact is ▸ ((h.2.2.1 _ isP).2.2.2 l m).1

end Percolator.Core.Proofs.PortfolioSane
