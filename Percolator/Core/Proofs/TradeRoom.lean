import Percolator.Core.Proofs.BeforeWorks
import Percolator.Core.Proofs.PassWorks
import Percolator.Core.Proofs.TradeBridge

/-!
# Eight places are enough, as the program counts them

`room_of`: `Audit.EightPlaces` counts the markets that a portfolio holds or trades; the program takes a free place for
each traded market that has no record yet.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeRoom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (EightPlaces)
open Percolator.Core.Proofs.TradeFolds (idAt)
open Percolator.Core.Proofs.PassWorks

theorem used_positions (c : Chain) (p : Pubkey) : usedIn (c.acctOrEmpty p).data = (positions c p).length := by
  unfold usedIn positions
  generalize List.range 8 = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons]
    by_cases free : (positionIn (c.acctOrEmpty p).data j).active = 0
    · rw [ite_eq_left free, List.filter_cons_of_neg (by simpa using free), Nat.zero_add]
    · rw [ite_eq_right free, List.filter_cons_of_pos (by simpa using free), List.length_cons, Nat.add_comm]

/-- **There is a place for every traded market.** `l`: the passed markets that are traded. -/
theorem room_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    {l : List TrailEntry} (once : (l.map (·.key)).Nodup)
    (ids : ∀ e ∈ l, idAt e = (marketAt c e.key).marketId) (eight : EightPlaces c p (l.map (·.key))) :
    usedIn (c.acctOrEmpty p).data + (l.map fun e => takes (c.acctOrEmpty p).data (idAt e)).sum ≤ 8 := by
  classical
  obtain ⟨-, -, nodup, each⟩ := sane.2.1 p isP
  let new := l.filter fun e => decide (¬ Holds (c.acctOrEmpty p).data (idAt e))
  have count : (l.map fun e => takes (c.acctOrEmpty p).data (idAt e)).sum = new.length := by
    simp only [new]
    clear once ids eight
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      unfold takes
      by_cases held : Holds (c.acctOrEmpty p).data (idAt e)
      · rw [ite_eq_left held, List.filter_cons_of_neg (by simpa using held), Nat.zero_add]
      · rw [ite_eq_right held, List.filter_cons_of_pos (by simpa using held), List.length_cons, Nat.add_comm]
  have apart : ((positions c p).map (·.market)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at nodup ⊢
    exact List.Pairwise.imp_of_mem (fun ha hb ne same => ne (by rw [(each _ ha).2.1, (each _ hb).2.1, same])) nodup
  have all : ((positions c p).map (·.market) ++ new.map (·.key)).Nodup := by
    refine List.nodup_append.mpr ⟨apart, once.sublist (List.filter_sublist.map _), fun k hk k' hk' same => ?_⟩
    subst same
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    obtain ⟨e, he, same⟩ := List.mem_map.mp hk'
    obtain ⟨mem, no⟩ := List.mem_filter.mp he
    obtain ⟨j, lt, is, used⟩ := TradeBridge.mem_positions.mp hr
    refine of_decide_eq_true no ⟨j, lt, by rw [is]; exact used, ?_⟩
    rw [is, (each r hr).2.1, ids e mem, same]
  have inside := TradeCalls.length_le_of_inside (m := ((positions c p).map (·.market) ++ l.map (·.key)).eraseDups) all
    fun k hk => by
      refine List.mem_eraseDups.mpr (List.mem_append.mpr ((List.mem_append.mp hk).imp_right fun h => ?_))
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (List.mem_filter.mp he).1
  rw [List.length_append, List.length_map, List.length_map] at inside
  rw [used_positions, count]
  exact Nat.le_trans inside eight

end Percolator.Core.Proofs.TradeRoom

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.TradeRoom."
