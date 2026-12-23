import Percolator.Core.Proofs.WithdrawSane

/-! # The payments keep `Sane`: ops 6, 8, 24 and 21

A payment changes one money field of one record, and two token accounts. `Sane` speaks of no money field. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- What a payment may do to the account at `k`, as far as `Sane` can tell. -/
structure MoneyOnly (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop where
  owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner
  lamports : (c'.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports
  size : (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size
  marker : byteArrayReadU32 (c'.acctOrEmpty k).data 0 = byteArrayReadU32 (c.acctOrEmpty k).data 0
  market : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat → ∃ insurance buffer reward,
    marketAt c' k = { marketAt c k with insurance, buffer, rewardAccrued := reward }
  portfolio : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat →
    (∃ capital, portfolioAt c' k = { portfolioAt c k with capital }) ∧
    ∀ j < 8, positionIn (c'.acctOrEmpty k).data j = positionIn (c.acctOrEmpty k).data j

theorem money_same {pid : Pubkey} {c c' : Chain} {k : Pubkey} (e : c'.acctOrEmpty k = c.acctOrEmpty k) :
    MoneyOnly pid c c' k where
  owner := by rw [e]
  lamports := by rw [e]
  size := by rw [e]
  marker := by rw [e]
  market _ := ⟨_, _, _, show marketAt c' k = marketAt c k by unfold marketAt; rw [e]⟩
  portfolio _ := ⟨⟨_, show portfolioAt c' k = portfolioAt c k by unfold portfolioAt; rw [e]⟩, fun _ _ => by rw [e]⟩

/-- A token account on both sides holds no record. -/
theorem sane_money {c c' : Chain} {pid dex : Pubkey} (sane : Sane c pid dex)
    (each : ∀ k, MoneyOnly pid c c' k ∨ (c.acctOrEmpty k).data.size = 165 ∧ (c'.acctOrEmpty k).data.size = 165) :
    Sane c' pid dex := by
  have sizes : Rec.Market.size.toNat ≠ 165 ∧ Rec.Portfolio.accountSize.toNat ≠ 165 := by decide
  have market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k := fun k => by
    rcases each k with m | t
    · have same : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat → (marketAt c' k).dex = (marketAt c k).dex := by
        intro h
        obtain ⟨_, _, _, e⟩ := m.market h
        rw [e]
      unfold MarketOf
      rw [m.owner, m.size, m.marker]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, (same h.2.1).symm.trans h.2.2.2⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, (same h.2.1).trans h.2.2.2⟩⟩
    · exact ⟨fun h => absurd (h.2.1.symm.trans t.2) sizes.1, fun h => absurd (h.2.1.symm.trans t.1) sizes.1⟩
  have portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := fun k => by
    rcases each k with m | t
    · have same : (c.acctOrEmpty k).data.size = Rec.Portfolio.accountSize.toNat →
          (portfolioAt c' k).dex = (portfolioAt c k).dex := by
        intro h
        obtain ⟨_, e⟩ := (m.portfolio h).1
        rw [e]
      unfold PortfolioOf
      rw [m.owner, m.size, m.marker]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, (same h.2.1).symm.trans h.2.2.2⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, (same h.2.1).trans h.2.2.2⟩⟩
    · exact ⟨fun h => absurd (h.2.1.symm.trans t.2) sizes.2, fun h => absurd (h.2.1.symm.trans t.1) sizes.2⟩
  have record : ∀ k, MarketOf c pid dex k → ∃ insurance buffer reward,
      marketAt c' k = { marketAt c k with insurance, buffer, rewardAccrued := reward } := fun k h => by
    rcases each k with m | t
    · exact m.market h.2.1
    · exact absurd (h.2.1.symm.trans t.1) sizes.1
  have kept : ∀ p, PortfolioOf c pid dex p → MoneyOnly pid c c' p := fun p h =>
    (each p).resolve_right fun t => absurd (h.2.1.symm.trans t.1) sizes.2
  have held : ∀ p, PortfolioOf c pid dex p → positions c' p = positions c p := fun p h => by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j hj => ((kept p h).portfolio h.2.1).2 j (List.mem_range.mp hj))
  obtain ⟨sums, shapes, limits, live⟩ := sane
  refine ⟨fun ps once all k isM => ?_, fun p isP => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have old := fun p hp => (portfolio p).mp (all p hp)
    have isM := (market k).mp isM
    have same (f : Rec.Leg → Nat) : heldIn c' ps k f = heldIn c ps k f := by
      unfold heldIn
      exact congrArg _ (List.map_congr_left fun p hp => by rw [held p (old p hp)])
    obtain ⟨_, _, _, e⟩ := record k isM
    simp only [same, e]
    exact sums ps once old k isM
  · have isP := (portfolio p).mp isP
    obtain ⟨exact_, free, once, legs⟩ := shapes p isP
    have now := (kept p isP).portfolio isP.2.1
    obtain ⟨_, header⟩ := now.1
    refine ⟨Withdraw.totals_capital header now.2 exact_, fun j hj => ?_, ?_, fun l hl => ?_⟩
    · rw [now.2 j hj]
      exact free j hj
    · rw [held p isP]
      exact once
    · rw [held p isP] at hl
      have this := legs l hl
      obtain ⟨_, _, _, e⟩ := record _ this.1
      rw [market, e]
      exact this
  · have isM := (market k).mp isM
    obtain ⟨_, _, _, e⟩ := record k isM
    rw [e]
    exact limits k isM
  · have is := is.imp (market k).mp (portfolio k).mp
    have m : MoneyOnly pid c c' k := by
      refine (each k).resolve_right fun t => ?_
      rcases is with h | h
      · exact absurd (h.2.1.symm.trans t.1) sizes.1
      · exact absurd (h.2.1.symm.trans t.1) sizes.2
    rw [m.lamports]
    exact live k is

end Percolator.Core.Proofs.Never
