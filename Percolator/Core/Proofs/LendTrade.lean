import Percolator.Core.Proofs.LendRows
import Percolator.Core.Proofs.InsurersStep

/-!
# A trade and a takeover lend within the limit and leave every price

What `LendStep` asks of Ops 11, 23 and 15 (`Within`), from `TradeDone.Done` and `TakeoverDone.Done`. The row of the
table takes it with `of_within`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LendTrade

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never
open Percolator.Core.Proofs.Lend
open Percolator.Core.Proofs.TradeDone (bookOf marketWith)

/-- The market has the numbers of `b` afterwards, and `b` lends within the limit. -/
private theorem of_book {c c' : Chain} {k : Pubkey} {b : Impl.TradeFill.Book}
    (now : marketNow c' k = marketWith (marketNow c k) b)
    (within : TradeEffects.Lent (marketNow c k).maxFrontBps.toUInt64.toNat (bookOf (marketNow c k)).pool b.pool) :
    Within c c' k := by
  refine ⟨fun grew => ?_, fun _ => now ▸ ⟨rfl, rfl, rfl, rfl⟩⟩
  have total := within.total
  have most := within.most
  unfold lent at grew
  unfold lent limitOf
  rw [now] at grew ⊢
  change (marketNow c k).insFronted.toNat < b.pool.lent.toNat at grew
  change b.pool.lent.toNat ≤ min (b.pool.insurance.toNat + b.pool.lent.toNat) Positions.most *
    (marketNow c k).maxFrontBps.toNat / BPS_DEN.toNat
  change b.pool.lent.toNat ≤ max (marketNow c k).insFronted.toNat
    (min ((bookOf (marketNow c k)).pool.insurance.toNat + (bookOf (marketNow c k)).pool.lent.toNat) Positions.most *
      (marketNow c k).maxFrontBps.toNat / BPS_DEN.toNat) at most
  rw [← total] at most
  exact Nat.not_lt.mp fun above => absurd (Nat.max_lt.mpr ⟨grew, above⟩) (Nat.not_lt.mpr most)

/-- **Ops 11 and 23.** -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : TradeDone.Done d matcher) {dex k : Pubkey}
    (is : MarketOf d.before d.pid dex k) : Within d.before d.after k := by
  rcases TradeDone.traded_or_kept done (.inl is.2.1) (.inl is.1) with traded | same
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := TradeDone.filled done mem
    exact of_book fd.market (TradeEffects.fill_lent fd.run)
  · exact .account same

/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) {dex k : Pubkey}
    (is : MarketOf h.before h.pid dex k) : Within h.before h.after k := by
  obtain ⟨_, _, _, _, _, _, _, -, -, run, -, market, -, -, rest⟩ := done.calculation
  refine of_keys _ rest fun mine => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
  rcases mine with rfl | here | here
  · exact of_book market (Insurers.takeover_lent run)
  · exact absurd here (not_size is done.records.1.2.1 sizes.2.1)
  · exact absurd here (not_size is done.records.2.1.2.1 sizes.2.1)

end Percolator.Core.Proofs.LendTrade

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.LendTrade."
