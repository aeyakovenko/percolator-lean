import Percolator.Core.Proofs.MillionthTrade
import Percolator.Core.Proofs.OtherDexes
import Percolator.Core.Proofs.TakeoverSane
import Percolator.Core.Proofs.TakeoverSeen

/-!
# A takeover costs a position at most a millionth of a contract

Only the taker, who signs, gets more contracts.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Millionth

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Proofs.TakeoverDone

/-- The position of `p` in a market that holds one is the record that `positionAt` reads. -/
theorem position_at {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    {l : Rec.Leg} (here : l ∈ positions c p) : positionAt c p l.market = l := by
  have listed : l ∈ Percolator.Core.Audit.TradeText.legsIn c p l.market :=
    List.mem_filter.mpr ⟨here, decide_eq_true rfl⟩
  unfold positionAt
  cases eq : Percolator.Core.Audit.TradeText.legsIn c p l.market with
  | nil =>
    rw [eq] at listed
    exact absurd listed List.not_mem_nil
  | cons first rest =>
    have head : first ∈ Percolator.Core.Audit.TradeText.legsIn c p l.market := eq ▸ List.mem_cons_self
    obtain ⟨m1, m2⟩ := List.mem_filter.mp head
    exact one_leg sane is here m1 (of_decide_eq_true m2)

theorem takeover_rewritten {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex p : Pubkey}
    (saneP : Sane h.before h.pid dex) (is : PortfolioOf h.before h.pid dex p)
    {l l' : Rec.Leg} (here : l ∈ sided h.before p) (there : l' ∈ sided h.after p) (market : l'.market = l.market)
    (side : l'.side = l.side) :
    (l'.qty = l.qty ∧ l'.factor = l.factor) ∨ (l'.factor = sideFactor l (marketAt h.before l.market) ∧
      ∃ n : Int, (n ≤ 0 ∨ p = h.taker) ∧ (l'.qty.toNat : Int) =
        (l.qty.toNat * (sideFactor l (marketAt h.before l.market)).toNat / l.factor.toNat : Nat)
          + n * (Audit.PARTS : Int)) := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  have live : l.side ≠ SIDE_FLAT := of_decide_eq_true live
  obtain ⟨mem', live'⟩ := List.mem_filter.mp there
  have live' : l'.side ≠ SIDE_FLAT := of_decide_eq_true live'
  have untouched : l' ∈ positions h.before p → (l'.qty = l.qty ∧ l'.factor = l.factor) := fun was => by
    rw [one_leg saneP is mem was market]
    exact ⟨rfl, rfl⟩
  by_cases one : p = h.loser ∨ p = h.taker
  rotate_left
  · have notMarket : p ≠ h.market := fun e =>
      (by decide : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat)
        (is.2.1.symm.trans (e ▸ done.records.2.2.2.1))
    have same := TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notMarket
    refine .inl (untouched ?_)
    unfold positions at mem' ⊢
    rwa [same] at mem'
  obtain ⟨-, -, others, -, -, was⟩ := party done one
  have home : dex = h.dex := Proofs.OtherDexes.one_dex (.inr is) (.inr was)
  rw [home] at saneP is
  have inLegs : l' ∈ Percolator.Core.Audit.TradeText.legsIn h.after p l'.market :=
    List.mem_filter.mpr ⟨mem', decide_eq_true rfl⟩
  by_cases traded : l.market = h.market
  rotate_left
  · rw [market, others _ traded] at inLegs
    exact .inl (untouched (List.mem_filter.mp inLegs).1)
  rw [market, traded] at inLegs
  obtain ⟨_, _, _, _, op⟩ := opened done sane
  obtain ⟨-, -, -, s, s', took, added, see, -⟩ := seen done sane op
  have isAfter : ∀ {id : UInt64} {y : Impl.TradeFill.Position}, Proofs.TradeDone.Stored h.after p h.market id y →
      positionAt h.after p h.market = l' := by
    intro id y stored
    unfold Proofs.TradeDone.Stored at stored
    split at stored
    · rw [stored] at inLegs
      exact absurd inLegs List.not_mem_nil
    obtain ⟨r, r_is, -⟩ := stored
    rw [r_is, List.mem_singleton] at inLegs
    unfold positionAt
    rw [r_is, inLegs]
    rfl
  have isBefore : positionAt h.before p h.market = l := traded ▸ position_at saneP is mem
  have positive : 0 < l.factor.toNat :=
    UInt64.lt_iff_toNat_lt.mp (((saneP.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 live).1
  have isM := done.records.2.2
  have same_factor : ∀ q : Rec.Leg, q.side = l.side → sideFactor q h.m' = sideFactor l h.m := fun q e => by
    have := factors_stay done sane isM q
    change sideFactor q h.m' = sideFactor q h.m at this
    rw [this]
    unfold sideFactor
    rw [e]
  have atM : marketAt h.before l.market = h.m := by rw [traded]; rfl
  have parts : ∀ f q : UInt64, Proofs.TradeSides.partsNat f q l.factor = q.toNat * f.toNat / l.factor.toNat :=
    fun f q => by
      unfold Proofs.TradeSides.partsNat
      rw [Nat.max_eq_left (by omega)]
  rw [atM]
  refine .inr ?_
  rcases one with loser | taker
  · have x : h.x = l := by unfold Hit.x; rw [← loser]; exact isBefore
    have x' : h.x' = l' := by
      unfold Hit.x'
      rw [← loser]
      exact isAfter (loser ▸ op.loser.here)
    have some : h.x'.qty ≠ 0 := fun e => live' (x' ▸ see.tidyX.empty.mpr e)
    have less : h.qty < h.held := by
      have := see.left
      have ne : h.qty ≠ h.held := fun e => some (see.flat.mpr e)
      omega
    have value := see.parts less
    obtain ⟨-, factor⟩ := see.newX.resolve_left some
    rw [x', x] at value
    rw [x'] at factor
    refine ⟨factor.symm.trans (same_factor l' side), -(h.qty : Int), .inl (by omega), ?_⟩
    rw [Int.neg_mul, ← value, Int.natCast_add, Int.natCast_mul]
    omega
  · have y : h.y = l := by unfold Hit.y; rw [← taker]; exact isBefore
    have y' : h.y' = l' := by
      unfold Hit.y'
      rw [← taker]
      exact isAfter (taker ▸ op.taker.here)
    have sideX : h.x.side = l.side := by
      rcases see.before with e | e
      · rw [y] at e
        exact absurd e live
      · rw [← e, y]
    have factorX : sideFactor h.x h.m = sideFactor l h.m := by
      unfold sideFactor
      rw [sideX]
    have value := see.moved.added
    rw [← see.rawY, y, see.factorIs, factorX, y', parts, see.isQty,
      show Percolator.PARTS.toNat = Audit.PARTS from rfl] at value
    have factor := see.newY.2
    rw [y'] at factor
    refine ⟨factor.symm.trans (same_factor l' side), (h.qty : Int), .inr taker, ?_⟩
    rw [value, Int.natCast_add, Int.natCast_mul]

/-- **A takeover.** -/
theorem takeover_costs {h : Hit} (done : Done h) (sane : Sane h.before h.pid h.dex) {dex p : Pubkey}
    (saneP : Sane h.before h.pid dex) (is : PortfolioOf h.before h.pid dex p)
    {l l' : Rec.Leg} (here : l ∈ sided h.before p) (there : l' ∈ sided h.after p) (market : l'.market = l.market)
    (side : l'.side = l.side)
    (factor : sideFactor l' (marketAt h.after l'.market) = sideFactor l (marketAt h.before l.market)) :
    fraction h.before l - 1 / (Audit.PARTS : Rat) ≤ fraction h.after l' := by
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  have positive := ((saneP.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 (of_decide_eq_true live)
  refine fraction_rewritten (UInt64.lt_iff_toNat_lt.mp positive.1) factor ?_
  rcases takeover_rewritten done sane saneP is here there market side with kept | ⟨f, n, -, value⟩
  · exact .inl kept
  · exact .inr ⟨f, n, value⟩

end Percolator.Core.Proofs.Millionth

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Millionth.takeover_costs"
