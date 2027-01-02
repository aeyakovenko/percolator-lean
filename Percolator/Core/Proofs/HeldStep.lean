import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.EndSane
import Percolator.Core.Proofs.LentStep
import Percolator.Core.Proofs.OwnerSane
import Percolator.Core.Proofs.PayIn
import Percolator.Core.Proofs.PotPayout
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.SaneStep

/-!
# In a market that was never cut every contract has a holder (`NothingWonWithoutABankruptcy`)

`Held` is kept by every operation. This file has the operations that leave every size and the market's counts of
contracts alone.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Lent

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- A portfolio keeps what it holds in market `k`, both ways. -/
structure Keeps (c c' : Chain) (pid dex k a : Pubkey) : Prop where
  there : PortfolioOf c pid dex a → held c a k ≠ [] → PortfolioOf c' pid dex a ∧ held c' a k = held c a k
  back : PortfolioOf c' pid dex a → held c' a k ≠ [] → PortfolioOf c pid dex a ∧ held c' a k = held c a k

/-- Market `k` was there before, with the same contracts on both sides. -/
def Counts (c c' : Chain) (pid dex k : Pubkey) : Prop := MarketOf c' pid dex k →
  MarketOf c pid dex k ∧ (marketAt c' k).oiLong = (marketAt c k).oiLong ∧
    (marketAt c' k).oiShort = (marketAt c k).oiShort

private theorem factors_one {m : Rec.Market} (uncut : Uncut m) :
    m.factorLong.toNat = Audit.FACTOR_ONE ∧ m.factorShort.toNat = Audit.FACTOR_ONE := uncut

/-- The sum over the portfolios of a list is the sum over those of them that `q` keeps, if the others add nothing. -/
private theorem sum_filter_of {α : Type} (q : α → Bool) (f g : α → Rat) :
    ∀ l : List α, (∀ a ∈ l, if q a then f a = g a else f a = 0) → (l.map f).sum = ((l.filter q).map g).sum
  | [], _ => rfl
  | a :: l, each => by
    have rest := sum_filter_of q f g l fun b m => each b (List.mem_cons_of_mem _ m)
    have here := each a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, rest]
    by_cases yes : q a
    · rw [ite_eq_left yes] at here
      rw [List.filter_cons_of_pos yes, List.map_cons, List.sum_cons, here]
    · rw [ite_eq_right yes] at here
      rw [List.filter_cons_of_neg yes, here, Rat.zero_add]

/-- Only the positions on a side count, not the flat ones. -/
theorem sum_held (c : Chain) (p k : Pubkey) (side : UInt8) (notFlat : SIDE_FLAT ≠ side) (m : Rec.Market) :
    (((positions c p).filter (·.market = k)).map (exactOn side m)).sum = ((held c p k).map (exactOn side m)).sum := by
  unfold held sided
  induction positions c p with
  | nil => rfl
  | cons l L ih =>
    by_cases flat : l.side = SIDE_FLAT
    · have nothing : exactOn side m l = 0 := by
        unfold exactOn
        exact ite_eq_right fun h => notFlat (flat.symm.trans h)
      rw [List.filter_cons_of_neg (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simp [flat])]
      by_cases here : l.market = k
      · rw [List.filter_cons_of_pos (by simpa using here), List.map_cons, List.sum_cons, nothing, Rat.zero_add, ih]
      · rw [List.filter_cons_of_neg (by simpa using here), ih]
    · rw [List.filter_cons_of_pos (p := fun x : Rec.Leg => decide (x.side ≠ SIDE_FLAT)) (by simpa using flat)]
      by_cases here : l.market = k
      · rw [List.filter_cons_of_pos (by simpa using here), List.filter_cons_of_pos (by simpa using here),
          List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using here), List.filter_cons_of_neg (by simpa using here), ih]

private theorem exact_factors {m m' : Rec.Market} (long : m'.factorLong = m.factorLong)
    (short : m'.factorShort = m.factorShort) (side : UInt8) (l : Rec.Leg) : exactOn side m' l = exactOn side m l := by
  unfold exactOn sideFactor
  rw [long, short]

attribute [local irreducible] exactOn

/-- Nothing that counts changes: every contract still has a holder. -/
theorem held_keeps {c c' : Chain} {pid dex k : Pubkey} (was : Held c pid dex k) (counts : Counts c c' pid dex k)
    (old : MarketOf c pid dex k → Uncut (marketAt c k)) (new : MarketOf c' pid dex k → Uncut (marketAt c' k))
    (each : ∀ a, Keeps c c' pid dex k a) : Held c' pid dex k := by
  intro is
  obtain ⟨before, long, short⟩ := counts is
  obtain ⟨one, sums⟩ := was before
  refine ⟨fun p pfl l inside here => ?_, fun ps once all complete => ?_⟩
  · have mine : l ∈ held c' p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
    obtain ⟨pflOld, same⟩ := (each p).back pfl (List.ne_nil_of_mem mine)
    rw [same] at mine
    obtain ⟨side, at_⟩ := List.mem_filter.mp mine
    exact one p pflOld l side (of_decide_eq_true at_)
  have qs := sums (ps.filter (PortfolioOf c pid dex ·)) (once.sublist List.filter_sublist)
    (fun p m => of_decide_eq_true (List.mem_filter.mp m).2) fun p pfl some => by
      obtain ⟨pflNew, same⟩ := (each p).there pfl some
      exact List.mem_filter.mpr ⟨complete p pflNew (by rw [same]; exact some), decide_eq_true pfl⟩
  have factors : (marketAt c' k).factorLong = (marketAt c k).factorLong ∧
      (marketAt c' k).factorShort = (marketAt c k).factorShort := by
    have a := factors_one (old before)
    have b := factors_one (new is)
    exact ⟨UInt64.toNat_inj.mp (b.1.trans a.1.symm), UInt64.toNat_inj.mp (b.2.trans a.2.symm)⟩
  have exact_ : ∀ side, exactOn side (marketAt c' k) = exactOn side (marketAt c k) := fun side => funext fun l =>
    exact_factors factors.1 factors.2 side l
  have total : ∀ side, SIDE_FLAT ≠ side → withoutHolder c' ps k side =
      withoutHolder c (ps.filter (PortfolioOf c pid dex ·)) k side := by
    intro side notFlat
    unfold withoutHolder
    simp only [long, short, exact_ side]
    refine congrArg _ (sum_filter_of _ _ _ ps fun p m => ?_)
    have pfl := all p m
    rw [sum_held c' p k side notFlat, sum_held c p k side notFlat]
    by_cases pflOld : PortfolioOf c pid dex p
    · rw [ite_eq_left (decide_eq_true pflOld)]
      by_cases none : held c' p k = []
      · by_cases none' : held c p k = []
        · rw [none, none']
        · rw [((each p).there pflOld none').2]
      · rw [((each p).back pfl none).2]
    · rw [ite_eq_right (by simpa using pflOld)]
      by_cases none : held c' p k = []
      · rw [none]
        rfl
      · exact absurd ((each p).back pfl none).1 pflOld
  rw [total SIDE_LONG (by decide), total SIDE_SHORT (by decide)]
  exact qs

/-! ## Accounts that keep what they hold -/

theorem held_of {c c' : Chain} {a k : Pubkey} (same : positions c' a = positions c a) : held c' a k = held c a k := by
  unfold held sided
  rw [same]

theorem Keeps.unchanged {c c' : Chain} {pid dex k a : Pubkey} (eq : c'.acctOrEmpty a = c.acctOrEmpty a) :
    Keeps c c' pid dex k a := by
  have pfl : PortfolioOf c' pid dex a ↔ PortfolioOf c pid dex a := by
    unfold PortfolioOf portfolioAt
    rw [eq]
  have same : held c' a k = held c a k := held_of (by unfold positions; rw [eq])
  exact ⟨fun is _ => ⟨pfl.mpr is, same⟩, fun is _ => ⟨pfl.mp is, same⟩⟩

theorem Keeps.notPortfolio {c c' : Chain} {pid dex k a : Pubkey}
    (before : (c.acctOrEmpty a).data.size ≠ Rec.Portfolio.accountSize.toNat)
    (after : (c'.acctOrEmpty a).data.size ≠ Rec.Portfolio.accountSize.toNat) : Keeps c c' pid dex k a :=
  ⟨fun is => absurd is.2.1 before, fun is => absurd is.2.1 after⟩

theorem Keeps.lamports {c c' : Chain} {pid dex k a : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty a = { c.acctOrEmpty a with lamports := n }) : Keeps c c' pid dex k a := by
  have data : (c'.acctOrEmpty a).data = (c.acctOrEmpty a).data := by rw [eq]
  have owner : (c'.acctOrEmpty a).owner = (c.acctOrEmpty a).owner := by rw [eq]
  have pfl : PortfolioOf c' pid dex a ↔ PortfolioOf c pid dex a := by
    unfold PortfolioOf portfolioAt
    rw [data, owner]
  have same : held c' a k = held c a k := held_of (by unfold positions; rw [data])
  exact ⟨fun is _ => ⟨pfl.mpr is, same⟩, fun is _ => ⟨pfl.mp is, same⟩⟩

/-- An account that the end of the transaction removes has no data. -/
private theorem emptied (old new : Chain) (k : Pubkey) :
    (removeEmptied old new).acctOrEmpty k = new.acctOrEmpty k ∨
      ((removeEmptied old new).acctOrEmpty k).data.size = 0 := by
  cases get : new.accts k with
  | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
  | some a =>
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (new.acctOrEmpty k) (old.acctOrEmpty k)
    · have removed : (removeEmptied old new).accts k = none := by
        simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
      refine .inr ?_
      simp only [Chain.acctOrEmpty, removed]
      rfl
    · have found : (removeEmptied old new).accts k = some a := by
        simp only [removeEmptied, get, gone, ↓reduceIte]
      exact .inl (by simp only [Chain.acctOrEmpty, found, get])

/-- A token account of a payment. -/
theorem Keeps.token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex k a : Pubkey} (before : (d.c.acctOrEmpty a).data.size = 165)
    (now : (d.committed.acctOrEmpty a).data.size = 165) : Keeps d.c d.after pid dex k a := by
  refine .notPortfolio (by rw [before]; decide) ?_
  have size : (d.after.acctOrEmpty a).data.size = 165 ∨ (d.after.acctOrEmpty a).data.size = 0 := by
    rw [d.after_eq ok]
    exact (emptied d.c d.committed a).imp_left fun eq => by rw [eq]; exact now
  rcases size with h | h <;> rw [h] <;> decide

/-! ## The market -/

theorem Counts.unchanged {c c' : Chain} {pid dex k : Pubkey} (eq : c'.acctOrEmpty k = c.acctOrEmpty k) :
    Counts c c' pid dex k := by
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [eq]
  intro is
  refine ⟨?_, by rw [market], by rw [market]⟩
  unfold MarketOf at is ⊢
  rwa [eq, market] at is

theorem Counts.gone {c c' : Chain} {pid dex k : Pubkey}
    (size : (c'.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat) : Counts c c' pid dex k :=
  fun is => absurd is.2.1 size

/-- A market that keeps its dex and its contracts. -/
theorem Counts.kept {c c' : Chain} {pid dex k : Pubkey}
    (owner : (c.acctOrEmpty k).owner = pid) (size : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty k).data 0 = Rec.Market.marker)
    (dex' : (marketAt c' k).dex = (marketAt c k).dex)
    (long : (marketAt c' k).oiLong = (marketAt c k).oiLong)
    (short : (marketAt c' k).oiShort = (marketAt c k).oiShort) : Counts c c' pid dex k :=
  fun is => ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, long, short⟩

theorem Counts.lamports {c c' : Chain} {pid dex k : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := n }) : Counts c c' pid dex k := by
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [eq]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [eq]
  have market : marketAt c' k = marketAt c k := by
    unfold marketAt
    rw [data]
  intro is
  refine ⟨?_, by rw [market], by rw [market]⟩
  unfold MarketOf at is ⊢
  rwa [data, owner, market] at is

/-- Only the accounts in `keys` change. -/
theorem of_keys {c c' : Chain} {pid dex k : Pubkey} (keys : List Pubkey)
    (rest : ∀ a ∉ keys, c'.acctOrEmpty a = c.acctOrEmpty a) (market : k ∈ keys → Counts c c' pid dex k)
    (each : ∀ a ∈ keys, Keeps c c' pid dex k a) :
    Counts c c' pid dex k ∧ ∀ a, Keeps c c' pid dex k a := by
  refine ⟨?_, fun a => ?_⟩
  · by_cases mine : k ∈ keys
    · exact market mine
    exact .unchanged (rest k mine)
  by_cases mine : a ∈ keys
  · exact each a mine
  exact .unchanged (rest a mine)

/-! ## The operations -/

/-- A call keeps the counts of market `k` and what every portfolio holds there. -/
def Still (c c' : Chain) (pid dex k : Pubkey) : Prop := Counts c c' pid dex k ∧ ∀ a, Keeps c c' pid dex k a

theorem Still.held {c c' : Chain} {pid dex k : Pubkey} (still : Still c c' pid dex k) (was : Held c pid dex k)
    (old : MarketOf c pid dex k → Uncut (marketAt c k)) (new : MarketOf c' pid dex k → Uncut (marketAt c' k)) :
    Held c' pid dex k := held_keeps was still.1 old new still.2

open Percolator.Core.Audit.PayIn in
theorem payIn_still {kind : Goal} (d : Audit.PayIn.Call kind) (ok : d.ok) (dex k : Pubkey) :
    Still d.c d.after d.pid dex k := by
  have allowed := Audit.PayIn.onlyIf.1 kind d ok
  obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := allowed
  obtain ⟨got, data, after, legs⟩ := Audit.PayIn.goalGetsIt kind d ok
  obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind d ok
  have moves := Audit.PayIn.tokensArrive kind d ok
  have out : ∀ a ∉ [d.goal.key, d.source.key, d.vault.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a not => d.after_of_onlyChanges ok only not
  have token : ∀ a, (d.c.acctOrEmpty a).data.size = 165 → (d.committed.acctOrEmpty a).data.size = 165 →
      Counts d.c d.after d.pid dex a := fun a _ now => .gone (by
    rw [d.after_eq ok]
    rcases emptied d.c d.committed a with eq | eq
    · rw [eq, now]
      decide
    · rw [eq]
      decide)
  have source := moves.sourceBytes.2.1.trans moves.source.2.1
  have vault := moves.destinationBytes.2.1.trans moves.destination.2.1
  refine of_keys [d.goal.key, d.source.key, d.vault.key] out (fun mine => ?_) fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        refine .gone ?_
        rw [show (d.after.acctOrEmpty d.goal.key).data.size = Rec.Portfolio.accountSize.toNat from after.1.2.2.1]
        decide
      | crossMarginBuffer =>
        have gained : Rec.Market.readBytes d.goal.new.data =
            Audit.PayIn.intoBuffer (rolled (Rec.Market.readBytes d.goal.old.data) (hourOf d.c)) d.amount := got
        obtain ⟨_, _, _, _, only_⟩ :=
          Audit.PayIn.into_only (Rec.Market.readBytes d.goal.old.data) (hourOf d.c) d.amount
        have same : marketAt d.after d.goal.key = _ := gained.trans only_
        exact .kept takes.1.2.1 takes.1.2.2.1 takes.1.2.2.2 (by rw [same]; rfl) (by rw [same]; rfl)
          (by rw [same]; rfl)
      | bankruptcyBuffer =>
        have gained : marketAt d.after d.goal.key = { marketAt d.c d.goal.key with
            bankruptcyBuffer := (marketAt d.c d.goal.key).bankruptcyBuffer + d.amount } := got
        exact .kept takes.1.2.1 takes.1.2.2.1 takes.1.2.2.2 (by rw [gained]) (by rw [gained]) (by rw [gained])
    · exact token _ moves.source.2.1 source
    · exact token _ moves.destination.2.1 vault
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · cases kind with
    | portfolio =>
      have same : positions d.after d.goal.key = positions d.c d.goal.key := by
        unfold positions
        exact congrArg _ (List.map_congr_left fun j within => legs rfl j (List.mem_range.mp within))
      have gained : Rec.Portfolio.readBytes d.goal.new.data = { Rec.Portfolio.readBytes d.goal.old.data with
          capital := (Rec.Portfolio.readBytes d.goal.old.data).capital + d.amount, bankrupt := 0 } := got
      have dex' : (portfolioAt d.after d.goal.key).dex = (portfolioAt d.c d.goal.key).dex := by
        change (Rec.Portfolio.readBytes d.goal.new.data).dex = (Rec.Portfolio.readBytes d.goal.old.data).dex
        rw [gained]
      have old := takes.1
      exact ⟨fun is _ => ⟨⟨after.1.2.1, after.1.2.2.1, after.1.2.2.2, dex'.trans is.2.2.2⟩, held_of same⟩,
        fun is _ => ⟨⟨old.2.1, old.2.2.1, old.2.2.2, dex' ▸ is.2.2.2⟩, held_of same⟩⟩
    | crossMarginBuffer =>
      exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.goal.key).data.size = _ from takes.1.2.2.1]; decide)
        (by rw [show (d.after.acctOrEmpty d.goal.key).data.size = _ from after.1.2.2.1]; decide)
    | bankruptcyBuffer =>
      exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.goal.key).data.size = _ from takes.1.2.2.1]; decide)
        (by rw [show (d.after.acctOrEmpty d.goal.key).data.size = _ from after.1.2.2.1]; decide)
  · exact .token ok moves.source.2.1 source
  · exact .token ok moves.destination.2.1 vault

open Percolator.Core.Audit.PotPayout in
theorem potPayout_still {pot : Pot} (d : Audit.PotPayout.Call pot) (ok : d.ok) (dex k : Pubkey) :
    Still d.c d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, isMkt, -⟩ := Audit.PotPayout.onlyIf.1 pot d ok
  obtain ⟨now, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot d ok
  obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot d ok
  have moves := Audit.PotPayout.tokensArrive pot d ok
  have moved : marketAt d.after d.mkt.key = pot.take d.market d.amount := now
  obtain ⟨_, _, _, _, _, _, only_⟩ := Audit.PotPayout.take_only d
  have first : (d.committed.acctOrEmpty d.dest.key).data.size = 165 :=
    moves.destinationBytes.2.1.trans moves.destination.2.1
  have second : (d.committed.acctOrEmpty d.vault.key).data.size = 165 :=
    moves.sourceBytes.2.1.trans moves.source.2.1
  have token : ∀ a, (d.committed.acctOrEmpty a).data.size = 165 → Counts d.c d.after d.pid dex a :=
    fun a now => .gone (by
      rw [d.after_eq ok]
      rcases emptied d.c d.committed a with eq | eq
      · rw [eq, now]
        decide
      · rw [eq]
        decide)
  refine of_keys [d.mkt.key, d.dest.key, d.vault.key] (fun a not => d.after_of_onlyChanges ok only not)
    (fun mine => ?_) fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · refine .kept isMkt.2.1 isMkt.2.2.1 isMkt.2.2.2 ?_ ?_ ?_ <;> rw [moved.trans only_] <;> rfl
    · exact token _ first
    · exact token _ second
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.mkt.key).data.size = _ from isMkt.2.2.1]; decide)
      (by rw [show (d.after.acctOrEmpty d.mkt.key).data.size = _ from after.2.2.1]; decide)
  · exact .token ok moves.destination.2.1 first
  · exact .token ok moves.source.2.1 second

open Percolator.Core.Audit.Cranks in
theorem newPfl_still (d : NewPfl) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, unused⟩ := (init_works d).mp ok
  obtain ⟨-, empty, record, -, only⟩ := init_effect d ok
  refine of_keys [d.pfl.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_) fun a m => ?_
  · obtain rfl := List.mem_singleton.mp mine
    refine .gone ?_
    rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from record.2.2.1]
    decide
  obtain rfl := List.mem_singleton.mp m
  refine ⟨fun is => absurd (is.2.2.1.symm.trans unused) (by decide), fun _ some => absurd ?_ some⟩
  have none : positions d.after d.pfl.key = [] := by
    unfold positions
    refine List.filter_eq_nil_iff.mpr fun l has => ?_
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    have zero : positionIn (d.after.acctOrEmpty d.pfl.key).data j = noPosition := empty j (List.mem_range.mp within)
    rw [zero]
    decide
  unfold held sided
  rw [none]
  rfl

open Percolator.Core.Audit.Cranks in
theorem windDown_still (d : WindDown) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have old := ((windDown_works d).mp ok).2.2.2.1
  obtain ⟨now, -, is, only⟩ := windDown_effect d ok
  refine of_keys [d.mkt.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_) fun a m => ?_
  · obtain rfl := List.mem_singleton.mp mine
    have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
    refine .kept old.2.1 old.2.2.1 old.2.2.2 ?_ ?_ ?_ <;> rw [eq, now] <;> rfl
  obtain rfl := List.mem_singleton.mp m
  exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.mkt.key).data.size = _ from old.2.2.1]; decide)
    (by rw [show (d.after.acctOrEmpty d.mkt.key).data.size = _ from is.2.2.1]; decide)

open Percolator.Core.Audit.OwnerOps in
theorem matcher_still (d : Matcher) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have old := (matcher_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨now, places, -, is, only⟩ := matcher_effect d ok
  refine of_keys [d.pfl.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_) fun a m => ?_
  · obtain rfl := List.mem_singleton.mp mine
    refine .gone ?_
    rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from is.2.2.1]
    decide
  obtain rfl := List.mem_singleton.mp m
  have same : positions d.after d.pfl.key = positions d.c d.pfl.key := by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j within => places j (List.mem_range.mp within))
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [now]
  exact ⟨fun h _ => ⟨⟨is.2.1, is.2.2.1, is.2.2.2, dex'.trans h.2.2.2⟩, held_of same⟩,
    fun h _ => ⟨⟨old.2.1, old.2.2.1, old.2.2.2, dex' ▸ h.2.2.2⟩, held_of same⟩⟩

open Percolator.Core.Audit.Cranks in
theorem price_still (d : Price) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have old : Audit.MarketAt d.mkt.old d.pid := (price_checks d ok).2.2.2.2.2.1
  obtain ⟨_, -, written, -, is, only⟩ := price_written d ok
  refine of_keys [d.mkt.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_) fun a m => ?_
  · obtain rfl := List.mem_singleton.mp mine
    have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
    refine .kept old.2.1 old.2.2.1 old.2.2.2 ?_ ?_ ?_ <;> rw [eq, written] <;> rfl
  obtain rfl := List.mem_singleton.mp m
  exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.mkt.key).data.size = _ from old.2.2.1]; decide)
    (by rw [show (d.after.acctOrEmpty d.mkt.key).data.size = _ from is.2.2.1]; decide)

open Percolator.Core.Audit.Resolve in
theorem resolve_still (d : ResolveCall) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have old := (resolve_onlyIf d ok).2.2.2.1
  obtain ⟨now, -, is, only⟩ := resolve_effect d ok
  refine of_keys [d.mkt.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_) fun a m => ?_
  · obtain rfl := List.mem_singleton.mp mine
    have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
    refine .kept old.2.1 old.2.2.1 old.2.2.2 ?_ ?_ ?_ <;> rw [eq, now] <;>
      unfold settled handOn ResolveCall.resolved <;> split <;> (try split) <;> rfl
  obtain rfl := List.mem_singleton.mp m
  exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.mkt.key).data.size = _ from old.2.2.1]; decide)
    (by rw [show (d.after.acctOrEmpty d.mkt.key).data.size = _ from is.2.2.1]; decide)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_still (d : ClosePfl) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, free, -⟩ := portfolio_onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := portfolio_closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  have nothing : held d.c d.pfl.key k = [] := by
    have none : positions d.c d.pfl.key = [] := by
      unfold positions
      refine List.filter_eq_nil_iff.mpr fun l has => ?_
      obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
      have zero : (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 := free j (List.mem_range.mp within)
      simpa using zero
    unfold held sided
    rw [none]
    rfl
  refine of_keys [d.pfl.key, d.owner.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_)
    fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact .gone fun h => absurd (size.symm.trans h) (by decide)
    · exact .lamports paid
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨fun _ some => absurd nothing some, fun is => absurd (size.symm.trans is.2.1) (by decide)⟩
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem closeEmptied_still (d : CloseEmptiedText.Call) (ok : d.ok) (dex k : Pubkey) :
    Still d.c d.after d.pid dex k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, free, -⟩ := CloseEmptiedText.onlyIf d ok
  obtain ⟨closed, paid, -, only⟩ := CloseEmptiedText.closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  have nothing : held d.c d.pfl.key k = [] := by
    have none : positions d.c d.pfl.key = [] := by
      unfold positions
      refine List.filter_eq_nil_iff.mpr fun l has => ?_
      obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
      have zero : (positionIn (d.c.acctOrEmpty d.pfl.key).data j).active = 0 := free j (List.mem_range.mp within)
      simpa using zero
    unfold held sided
    rw [none]
    rfl
  refine of_keys [d.pfl.key, d.taker.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_)
    fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact .gone fun h => absurd (size.symm.trans h) (by decide)
    · exact .lamports paid
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨fun _ some => absurd nothing some, fun is => absurd (size.symm.trans is.2.1) (by decide)⟩
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_still (d : CloseMkt) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have old := (market_onlyIf d ok).2.2.2.2.2.1
  obtain ⟨closed, paid, -, only⟩ := market_closed d ok
  have size := (gone d ok _ closed.2.1 closed.2.2).1
  refine of_keys [d.mkt.key, d.dest.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_)
    fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact .gone fun h => absurd (size.symm.trans h) (by decide)
    · exact .lamports paid
  rcases List.mem_cons.mp m with rfl | m
  · refine .notPortfolio ?_ fun h => absurd (size.symm.trans h) (by decide)
    rw [show (d.c.acctOrEmpty d.mkt.key).data.size = Rec.Market.size.toNat from old.2.2.1]
    decide
  obtain rfl := List.mem_singleton.mp m
  exact .lamports paid

private theorem filters_same (f g : Nat → Rec.Leg) (k : Pubkey) : ∀ xs : List Nat,
    (∀ j ∈ xs, f j = g j ∨ ((f j).active = 0 ∧ (g j).side = SIDE_FLAT)) →
    (((xs.map f).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).filter (·.market = k) =
    (((xs.map g).filter (·.active ≠ 0)).filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)
  | [], _ => rfl
  | j :: xs, each => by
    have rest := filters_same f g k xs fun i m => each i (List.mem_cons_of_mem _ m)
    simp only [List.filter_filter, List.map_cons] at rest ⊢
    rcases each j List.mem_cons_self with same | ⟨free, flat⟩
    · rw [List.filter_cons, List.filter_cons, same, rest]
    · rw [List.filter_cons_of_neg (by simp [free]), List.filter_cons_of_neg (by simp [flat]), rest]

/-- Places that are the same, or hold nothing of any market either way, give the same positions in market `k`. -/
theorem held_places {c c' : Chain} {a k : Pubkey}
    (places : ∀ j < 8, positionIn (c'.acctOrEmpty a).data j = positionIn (c.acctOrEmpty a).data j ∨
      ((positionIn (c'.acctOrEmpty a).data j).active = 0 ∧ (positionIn (c.acctOrEmpty a).data j).side = SIDE_FLAT)) :
    held c' a k = held c a k := by
  unfold held sided positions
  exact filters_same _ _ k _ fun j m => places j (List.mem_range.mp m)

open Percolator.Core.Audit.Resolve in
theorem claim_still (d : ClaimCall) (ok : d.ok) (dex k : Pubkey) : Still d.c d.after d.pid dex k := by
  have allowed := claim_onlyIf d ok
  obtain ⟨-, -, -, -, -, oldM, oldP, -, -, -, -, -, flat, -⟩ := allowed
  obtain ⟨pflNow, mktNow, taken, others, -, -, mktRec, pflRec, only⟩ := claim_effect d ok
  refine of_keys [d.mkt.key, d.pfl.key] (fun a out => d.after_of_onlyChanges ok only out) (fun mine => ?_)
    fun a m => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · have eq : marketAt d.after d.mkt.key = d.mkt.after := rfl
      refine .kept oldM.2.1 oldM.2.2.1 oldM.2.2.2 ?_ ?_ ?_ <;> rw [eq, mktNow] <;>
        unfold settled handOn ClaimCall.paid <;> split <;> (try split) <;> rfl
    · refine .gone ?_
      rw [show (d.after.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat from pflRec.2.2.1]
      decide
  rcases List.mem_cons.mp m with rfl | m
  · exact .notPortfolio (by rw [show (d.c.acctOrEmpty d.mkt.key).data.size = _ from oldM.2.2.1]; decide)
      (by rw [show (d.after.acctOrEmpty d.mkt.key).data.size = _ from mktRec.2.2.1]; decide)
  obtain rfl := List.mem_singleton.mp m
  have dex' : (portfolioAt d.after d.pfl.key).dex = (portfolioAt d.c d.pfl.key).dex := by
    change d.pfl.after.dex = d.pfl.before.dex
    rw [pflNow]
  have same : held d.after d.pfl.key k = held d.c d.pfl.key k := by
    refine held_places fun j within => ?_
    by_cases mine : j = d.index
    · subst mine
      have now : positionIn (d.after.acctOrEmpty d.pfl.key).data d.index = noPosition := taken
      have before : positionIn (d.c.acctOrEmpty d.pfl.key).data d.index = d.leg := rfl
      exact .inr ⟨by rw [now]; decide, by rw [before]; exact flat⟩
    · exact .inl (others j within mine)
  exact ⟨fun h _ => ⟨⟨pflRec.2.1, pflRec.2.2.1, pflRec.2.2.2, dex'.trans h.2.2.2⟩, same⟩,
    fun h _ => ⟨⟨oldP.2.1, oldP.2.2.1, oldP.2.2.2, dex' ▸ h.2.2.2⟩, same⟩⟩

/-- A market in which nobody holds anything and which counts no contract. -/
theorem held_empty {c : Chain} {pid dex k : Pubkey} (nothing : ∀ p, PortfolioOf c pid dex p → held c p k = [])
    (long : (marketAt c k).oiLong = 0) (short : (marketAt c k).oiShort = 0) : Held c pid dex k := by
  refine fun _ => ⟨fun p pfl l inside here => ?_, fun ps _ all _ => ?_⟩
  · have mine : l ∈ held c p k := List.mem_filter.mpr ⟨inside, decide_eq_true here⟩
    rw [nothing p pfl] at mine
    exact absurd mine List.not_mem_nil
  have none : ∀ side, SIDE_FLAT ≠ side → withoutHolder c ps k side = 0 := by
    intro side notFlat
    unfold withoutHolder
    dsimp only
    have zero : (ps.map fun p => (((positions c p).filter (·.market = k)).map
        (exactOn side (marketAt c k))).sum).sum = 0 := by
      have each : ∀ xs : List Pubkey, (∀ p ∈ xs, PortfolioOf c pid dex p) →
          (xs.map fun p => (((positions c p).filter (·.market = k)).map (exactOn side (marketAt c k))).sum).sum = 0 := by
        intro xs
        induction xs with
        | nil => exact fun _ => rfl
        | cons p xs ih =>
          intro pfl
          rw [List.map_cons, List.sum_cons, ih fun q m => pfl q (List.mem_cons_of_mem _ m),
            sum_held c p k side notFlat, nothing p (pfl p List.mem_cons_self), List.map_nil, List.sum_nil,
            Rat.add_zero]
      exact each ps all
    rw [zero, long, short, ite_self]
    decide +kernel
  exact ⟨none SIDE_LONG (by decide), none SIDE_SHORT (by decide)⟩

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_held (d : Audit.CreateMarket.Call) (ok : d.ok) (dex k : Pubkey) (sane : Sane d.c d.pid dex)
    (was : Held d.c d.pid dex k) (old : MarketOf d.c d.pid dex k → Uncut (marketAt d.c k))
    (new : MarketOf d.after d.pid dex k → Uncut (marketAt d.after k)) : Held d.after d.pid dex k := by
  have allowed := (Proofs.CreateMarket.works d).mp ok
  obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := allowed
  obtain ⟨-, record, now⟩ := Proofs.CreateMarket.exactlyAsAsked d ok
  obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges d ok
  have rest : ∀ a ∉ [d.dex.key, d.market.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a not => d.after_of_onlyChanges ok only not
  have dexSize : (d.after.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat := dexData.2.2.trans isDex.2.2.1
  have after : (d.after.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat := record.2.2.1
  have keeps : ∀ a, Keeps d.c d.after d.pid dex k a := by
    intro a
    by_cases mine : a ∈ [d.dex.key, d.market.key]
    rotate_left
    · exact .unchanged (rest a mine)
    refine .notPortfolio ?_ ?_ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mine <;> rcases mine with rfl | rfl
    · rw [show (d.c.acctOrEmpty d.dex.key).data.size = Rec.Dex.size.toNat from isDex.2.2.1]
      decide
    · rw [show (d.c.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat from unused.2.2.1]
      decide
    · rw [dexSize]
      decide
    · rw [after]
      decide
  by_cases fresh : k = d.market.key
  rotate_left
  · refine held_keeps was ?_ old new keeps
    by_cases mine : k = d.dex.key
    · subst mine
      exact .gone (by rw [dexSize]; decide)
    exact .unchanged (rest k (by simp [mine, fresh]))
  subst fresh
  have zero : (Rec.Market.readBytes ByteArray.empty).oiLong = 0 ∧
      (Rec.Market.readBytes ByteArray.empty).oiShort = 0 := by decide
  have none : d.market.after.oiLong = 0 ∧ d.market.after.oiShort = 0 := by
    rw [now]
    exact zero
  refine held_empty (fun p pfl => ?_) none.1 none.2
  have before : PortfolioOf d.c d.pid dex p ∧ held d.after p d.market.key = held d.c p d.market.key := by
    by_cases nothing : held d.after p d.market.key = []
    · have pflOld : PortfolioOf d.c d.pid dex p := by
        by_cases mine : p ∈ [d.dex.key, d.market.key]
        · refine absurd pfl.2.1 ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
          rcases mine with rfl | rfl
          · rw [dexSize]
            decide
          · rw [after]
            decide
        have eq := rest p mine
        unfold PortfolioOf portfolioAt at pfl ⊢
        rwa [eq] at pfl
      refine ⟨pflOld, ?_⟩
      by_cases gone : held d.c p d.market.key = []
      · rw [nothing, gone]
      · exact ((keeps p).there pflOld gone).2
    · exact (keeps p).back pfl nothing
  rw [before.2]
  refine List.filter_eq_nil_iff.mpr fun l has => ?_
  have known := ((sane.2.1 p before.1).2.2.2 l (List.mem_filter.mp has).1).1
  intro eq
  rw [of_decide_eq_true eq] at known
  have blank : (0 : UInt32) = Rec.Market.marker := unused.2.2.2.symm.trans known.2.2.1
  exact absurd blank (by decide)

/-! ### A price update wins nothing where every contract has a holder -/

open Percolator.Core.Audit.Cranks

/-- A side that is not cut moves by exactly what a contract wins. -/
private theorem index_moved {k rem step : Nat} {s : Int} (under : rem < Audit.FACTOR_ONE) :
    (((Audit.FACTOR_ONE * k + rem : Nat) : Int) + s * ((Audit.FACTOR_ONE * step : Nat) : Int)) / (Audit.FACTOR_ONE : Nat) =
      k + s * step := by
  have pos : ((Audit.FACTOR_ONE : Nat) : Int) ≠ 0 := by decide
  have regroup : ((Audit.FACTOR_ONE * k + rem : Nat) : Int) + s * ((Audit.FACTOR_ONE * step : Nat) : Int) =
      (rem : Int) + (k + s * step) * (Audit.FACTOR_ONE : Nat) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.mul_comm (k : Int),
      Int.mul_assoc s, Int.mul_comm (step : Int)]
    omega
  rw [regroup, Int.add_mul_ediv_right _ _ pos, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr under),
    Int.zero_add]

private theorem price_indices (d : Price) (lim : Positions.Limits d.mkt.before) (ok : d.ok)
    (uncut : Uncut d.mkt.before) :
    (d.mkt.after.kLong.toNat : Int) = d.mkt.before.kLong.toNat + d.gain ∧
    (d.mkt.after.kShort.toNat : Int) = d.mkt.before.kShort.toNat - d.gain := by
  have allowed := (price_works d lim).mp ok
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, -, long0, short0, longFits, shortFits⟩ := allowed
  have effect := (price_effect d lim ok).1
  have underL : d.mkt.before.remLong.toNat < Audit.FACTOR_ONE := lim.2.2.2.2.2.1
  have underS : d.mkt.before.remShort.toNat < Audit.FACTOR_ONE := lim.2.2.2.2.2.2.1
  have step : (d.step : Int) = d.gain.natAbs := rfl
  have word : ∀ x : Int, 0 ≤ x → Fits x.toNat → ((UInt64.ofNat x.toNat).toNat : Int) = x := by
    intro x nonneg fits
    rw [UInt64.toNat_ofNat_of_lt' fits, Int.toNat_of_nonneg nonneg]
  constructor
  · rw [effect]
    change ((UInt64.ofNat d.kLong.toNat).toNat : Int) = _
    rw [word _ long0 longFits]
    unfold Price.kLong Price.long Price.exact
    dsimp only
    rw [uncut.1, index_moved underL]
    by_cases up : 0 ≤ d.gain
    · rw [decide_eq_true up]
      simp only [↓reduceIte]
      omega
    · rw [decide_eq_false up]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [effect]
    change ((UInt64.ofNat d.kShort.toNat).toNat : Int) = _
    rw [word _ short0 shortFits]
    unfold Price.kShort Price.short Price.exact
    dsimp only
    rw [uncut.2, index_moved underS]
    by_cases down : d.gain < 0
    · rw [decide_eq_true down]
      simp only [↓reduceIte]
      omega
    · rw [decide_eq_false down]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

private theorem sum_sub {α : Type} (f g : α → Rat) : ∀ l : List α,
    (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum
  | [] => by simp [Rat.sub_self]
  | a :: l => by
    have rest := sum_sub f g l
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem sum_scaled {α : Type} (f g h : α → Rat) (x : Rat) : ∀ l : List α,
    (∀ a ∈ l, h a = (f a - g a) * x) → (l.map h).sum = ((l.map f).sum - (l.map g).sum) * x
  | [], _ => by simp [Rat.sub_self, Rat.zero_mul]
  | a :: l, each => by
    have rest := sum_scaled f g h x l fun b m => each b (List.mem_cons_of_mem _ m)
    have here := each a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, rest, here]
    grind

private theorem leg_moved (q f p s d g : Rat) (hf : f ≠ 0) (hp : p ≠ 0) (hs : s ≠ 0) :
    q * f / f * (d + g) / (s * p) - q * f / f * d / (s * p) = q * f / (f * p) * (g / s) := by grind

/-- What the portfolios of `ps` won together in a price update of a market that was never cut: nothing. -/
theorem price_won_nothing (d : Price) (ok : d.ok) (dex k : Pubkey) (sane : Sane d.c d.pid dex)
    (held_ : Held d.c d.pid dex k) (uncut : MarketOf d.c d.pid dex k → Uncut (marketAt d.c k)) (ps : List Pubkey)
    (once : ps.Nodup) (covers : ∀ p, PortfolioOf d.c d.pid dex p → (∃ l ∈ positions d.c p, l.market = k) → p ∈ ps)
    (market : MarketOf d.after d.pid dex k) :
    (ps.map (unrounded d.after d.pid dex k)).sum - (ps.map (unrounded d.c d.pid dex k)).sum = 0 := by
  have old : Audit.MarketAt d.mkt.old d.pid := (price_checks d ok).2.2.2.2.2.1
  have live : d.mkt.before.status = STATUS_ACTIVE := (price_checks d ok).2.2.2.2.2.2.1
  obtain ⟨_, -, written, -, is, only⟩ := price_written d ok
  have rest : ∀ a ∉ [d.mkt.key], d.after.acctOrEmpty a = d.c.acctOrEmpty a :=
    fun a out => d.after_of_onlyChanges ok only out
  have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
  have before : ¬ PortfolioOf d.c d.pid dex d.mkt.key := fun h => apart (old.2.2.1.symm.trans h.2.1)
  have later : ¬ PortfolioOf d.after d.pid dex d.mkt.key := fun h => apart (is.2.2.1.symm.trans h.2.1)
  have pfl : ∀ p, (PortfolioOf d.after d.pid dex p ↔ PortfolioOf d.c d.pid dex p) ∧
      (PortfolioOf d.c d.pid dex p → positions d.after p = positions d.c p) := by
    intro p
    by_cases mine : p = d.mkt.key
    · subst mine
      exact ⟨⟨fun h => absurd h later, fun h => absurd h before⟩, fun h => absurd h before⟩
    have eq := rest p (by simpa using mine)
    unfold PortfolioOf portfolioAt positions
    rw [eq]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  have none : ∀ c p, ¬ PortfolioOf c d.pid dex p → unrounded c d.pid dex k p = 0 := fun c p no => ite_eq_left no
  by_cases here : k = d.mkt.key
  rotate_left
  · have same : marketAt d.after k = marketAt d.c k := by
      unfold marketAt
      rw [rest k (by simpa using here)]
    have values : ∀ p, unrounded d.after d.pid dex k p = unrounded d.c d.pid dex k p := by
      intro p
      by_cases mine : PortfolioOf d.c d.pid dex p
      · unfold unrounded
        rw [ite_eq_right (not_not_intro mine), ite_eq_right (not_not_intro ((pfl p).1.mpr mine)), (pfl p).2 mine, same]
      · rw [none _ _ mine, none _ _ fun h => mine ((pfl p).1.mp h)]
    rw [funext values, Rat.sub_self]
  subst here
  have was : MarketOf d.c d.pid dex d.mkt.key := by
    refine ⟨old.2.1, old.2.2.1, old.2.2.2, ?_⟩
    have dex' := market.2.2.2
    rw [show marketAt d.after d.mkt.key = d.mkt.after from rfl, written] at dex'
    exact dex'
  have lim : Positions.Limits d.mkt.before := (sane.limits _ was)
  have flat : Uncut d.mkt.before := uncut was
  have moved := price_indices d lim ok flat
  have only_ : ∀ c, (∀ p, PortfolioOf c d.pid dex p ↔ PortfolioOf d.c d.pid dex p) →
      (ps.map (unrounded c d.pid dex d.mkt.key)).sum =
      ((ps.filter (PortfolioOf d.c d.pid dex ·)).map (unrounded c d.pid dex d.mkt.key)).sum := by
    intro c same
    refine sum_filter_of _ _ _ ps fun p _ => ?_
    by_cases mine : PortfolioOf d.c d.pid dex p
    · rw [ite_eq_left (by simpa using mine)]
    · rw [ite_eq_right (by simpa using mine)]
      exact none _ _ fun h => mine ((same p).mp h)
  rw [only_ d.after fun p => (pfl p).1, only_ d.c fun _ => Iff.rfl, sum_sub]
  have theirs : ∀ p ∈ ps.filter (PortfolioOf d.c d.pid dex ·), PortfolioOf d.c d.pid dex p :=
    fun p m => of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨long, short⟩ := (held_ was).2 _ (once.sublist List.filter_sublist) theirs fun p is_ nonempty => by
    obtain ⟨l, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨inside, at_⟩ := List.mem_filter.mp member
    exact List.mem_filter.mpr ⟨covers p is_ ⟨l, (List.mem_filter.mp inside).1, of_decide_eq_true at_⟩,
      decide_eq_true is_⟩
  have total := sum_scaled
    (fun p => (((positions d.c p).filter (·.market = d.mkt.key)).map (exactOn SIDE_LONG d.mkt.before)).sum)
    (fun p => (((positions d.c p).filter (·.market = d.mkt.key)).map (exactOn SIDE_SHORT d.mkt.before)).sum)
    (fun p => unrounded d.after d.pid dex d.mkt.key p - unrounded d.c d.pid dex d.mkt.key p)
    ((d.gain : Rat) / (POS_SCALE.toNat * K_SCALE.toNat)) (ps.filter (PortfolioOf d.c d.pid dex ·)) fun p member => by
    have mine := theirs p member
    unfold unrounded
    rw [ite_eq_right (not_not_intro mine), ite_eq_right (not_not_intro ((pfl p).1.mpr mine)), (pfl p).2 mine, sum_sub]
    refine sum_scaled _ _ _ _ _ fun l inside => ?_
    obtain ⟨own, at_⟩ := List.mem_filter.mp inside
    have at_ : l.market = d.mkt.key := of_decide_eq_true at_
    have facts := (sane.2.1 p mine).2.2.2 l own
    have scale : (0 : Rat) < (POS_SCALE.toNat : Rat) * (K_SCALE.toNat : Rat) := by
      have : (0 : Int) < (POS_SCALE.toNat : Int) * K_SCALE.toNat := by decide +kernel
      have := Rat.intCast_lt_intCast.mpr this
      simpa only [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_zero] using this
    have parts : (Audit.PARTS : Rat) ≠ 0 := by decide +kernel
    have one : (Audit.FACTOR_ONE : Rat) ≠ 0 := by decide +kernel
    change _ = (exactOn SIDE_LONG d.mkt.before l - exactOn SIDE_SHORT d.mkt.before l) * _
    rw [show marketAt d.after d.mkt.key = d.mkt.after from rfl,
      show marketAt d.c d.mkt.key = d.mkt.before from rfl]
    have sides : SIDE_LONG ≠ SIDE_SHORT ∧ SIDE_FLAT ≠ SIDE_LONG ∧ SIDE_FLAT ≠ SIDE_SHORT := by decide
    have written_ : l.side ≠ SIDE_FLAT → l.factor.toNat = Audit.FACTOR_ONE := fun some =>
      ((held_ was).1 p mine l (List.mem_filter.mpr ⟨own, decide_eq_true some⟩) at_).1
    rcases facts.2.2.2.1 with side | side | side
    · have zero : l.qty = 0 := facts.2.2.2.2.1.mp side
      have no : l.side ≠ SIDE_LONG ∧ l.side ≠ SIDE_SHORT := by
        rw [side]
        exact ⟨sides.2.1, sides.2.2⟩
      unfold exactOn
      rw [ite_eq_right no.1, ite_eq_right no.2]
      simp [zero, Rat.div_def, Rat.zero_mul, Rat.sub_self]
    · have some : l.side ≠ SIDE_FLAT := by
        rw [side]
        exact sides.2.1.symm
      have factor : sideFactor l d.mkt.before = d.mkt.before.factorLong := by simp [sideFactor, side]
      have long : index d.mkt.after l.side = d.mkt.after.kLong ∧ index d.mkt.before l.side = d.mkt.before.kLong := by
        simp [index, side]
      unfold exactOn
      rw [ite_eq_left side, ite_eq_right (show l.side ≠ SIDE_SHORT by rw [side]; exact sides.1), factor,
        flat.1, written_ some, long.1, long.2]
      have step : (((d.mkt.after.kLong.toNat : Int) - l.entryK.toNat : Int) : Rat) =
          (((d.mkt.before.kLong.toNat : Int) - l.entryK.toNat : Int) : Rat) + (d.gain : Rat) := by
        rw [← Rat.intCast_add]
        exact congrArg _ (by omega)
      rw [step, Rat.natCast_mul]
      have := leg_moved (l.qty.toNat : Rat) (Audit.FACTOR_ONE : Rat) (Audit.PARTS : Rat)
        ((POS_SCALE.toNat : Rat) * K_SCALE.toNat)
        ((((d.mkt.before.kLong.toNat : Int) - l.entryK.toNat : Int) : Rat)) (d.gain : Rat) one parts
        (Rat.ne_of_gt scale)
      rw [this]
      grind
    · have some : l.side ≠ SIDE_FLAT := by
        rw [side]
        exact sides.2.2.symm
      have factor : sideFactor l d.mkt.before = d.mkt.before.factorShort := by
        simp [sideFactor, side, sides.1.symm]
      have short : index d.mkt.after l.side = d.mkt.after.kShort ∧ index d.mkt.before l.side = d.mkt.before.kShort := by
        simp [index, side, sides.1.symm]
      unfold exactOn
      rw [ite_eq_right (show l.side ≠ SIDE_LONG by rw [side]; exact sides.1.symm), ite_eq_left side, factor,
        flat.2, written_ some, short.1, short.2]
      have step : (((d.mkt.after.kShort.toNat : Int) - l.entryK.toNat : Int) : Rat) =
          (((d.mkt.before.kShort.toNat : Int) - l.entryK.toNat : Int) : Rat) + (-(d.gain : Rat)) := by
        rw [← Rat.intCast_neg, ← Rat.intCast_add]
        exact congrArg _ (by omega)
      rw [step, Rat.natCast_mul]
      have := leg_moved (l.qty.toNat : Rat) (Audit.FACTOR_ONE : Rat) (Audit.PARTS : Rat)
        ((POS_SCALE.toNat : Rat) * K_SCALE.toNat)
        ((((d.mkt.before.kShort.toNat : Int) - l.entryK.toNat : Int) : Rat)) (-(d.gain : Rat)) one parts
        (Rat.ne_of_gt scale)
      rw [this]
      grind
  rw [total]
  have both : d.mkt.before.oiLong = d.mkt.before.oiShort := lim.1 live
  have longs : ((ps.filter (PortfolioOf d.c d.pid dex ·)).map fun p =>
      (((positions d.c p).filter (·.market = d.mkt.key)).map (exactOn SIDE_LONG d.mkt.before)).sum).sum =
      (d.mkt.before.oiLong.toNat : Rat) := by
    have := long
    unfold withoutHolder at this
    dsimp only at this
    rw [ite_eq_left rfl] at this
    exact (by intro a b h; grind : ∀ a b : Rat, a - b = 0 → b = a) _ _ this
  have shorts : ((ps.filter (PortfolioOf d.c d.pid dex ·)).map fun p =>
      (((positions d.c p).filter (·.market = d.mkt.key)).map (exactOn SIDE_SHORT d.mkt.before)).sum).sum =
      (d.mkt.before.oiShort.toNat : Rat) := by
    have := short
    unfold withoutHolder at this
    dsimp only at this
    rw [ite_eq_right (show SIDE_SHORT ≠ SIDE_LONG by decide)] at this
    exact (by intro a b h; grind : ∀ a b : Rat, a - b = 0 → b = a) _ _ this
  rw [longs, shorts, both, Rat.sub_self, Rat.zero_mul]

end Percolator.Core.Proofs.Lent
