import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.OwnerSane
import Percolator.Core.Proofs.SaneAfter
import Percolator.Core.Proofs.Program

/-! # Ops 4, 5, 14, 19, 22 and 26 are steps of a DEX's history, and keep it sane -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.OwnerStep

open LeanSVM LeanSVM.Verify Percolator Percolator.Core LeanSVM.Verify.CheckedDispatch
open Percolator.Core.Audit (MarketOf PortfolioOf DexOf)
open Percolator.Core.Audit.Positions (Sane)
open Percolator.Core.Audit.Never Percolator.Core.Audit.Cranks Percolator.Core.Audit.OwnerOps
open Percolator.Core.Proofs.Never

/-- What Op 4 keeps. -/
theorem price_kept (d : Price) (ok : d.ok) : Kept d.pid d.mkt.before.dex d.sg d.c d.after := by
  intro k
  obtain ⟨-, -, -, -, -, was, active, -⟩ := (price_works d).mp ok
  obtain ⟨now, -, is, only⟩ := price_effect d ok
  by_cases mine : k = d.mkt.key
  · subst mine
    have rules : OnlyMarketCounters d.mkt.before d.mkt.after := by
      unfold OnlyMarketCounters
      rw [now]
    have kept : d.mkt.after.insurance = d.mkt.before.insurance ∧ d.mkt.after.insFronted = d.mkt.before.insFronted ∧
        d.mkt.after.status ≠ STATUS_RESOLVED := by
      rw [now]
      refine ⟨rfl, rfl, ?_⟩
      change d.mkt.before.status ≠ STATUS_RESOLVED
      rw [active]
      decide
    refine .market was is rfl rules fun _ _ => ?_
    have more := Nat.le_of_eq (congrArg UInt64.toNat kept.1.symm)
    exact ⟨fun _ => Nat.add_le_add more (Nat.le_of_eq (congrArg UInt64.toNat kept.2.1.symm)),
      fun resolved _ => absurd resolved kept.2.2⟩
  · exact .same (d.after_of_onlyChanges ok only (by simpa using mine))

theorem price_opStep : SaneOpStep IxOp.updateOracle := by
  refine saneOpStep_of_handler (routes (by simp [rows] : (IxOp.updateOracle, Impl.NewPrice.priceEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
  have count := (exactly_ok d.fits same ran).1
  let call : Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := ((price_works call).mp done).2.2.2.2.2.1
  obtain ⟨-, -, is, only⟩ := price_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine sane_step_of_call call done (price_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => price_sane call done dex (sane dex)
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem newPfl_opStep : SaneOpStep IxOp.initPortfolio := by
  refine saneOpStep_of_handler (routes (by simp [rows] : (IxOp.initPortfolio, Impl.NewPortfolio.initEntry) ∈ rows)) ?_
  intro dep d ok _ _ _ sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
  have count := (exactly_ok d.fits same ran).1
  let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have dex := ((init_works call).mp done).2.2.2.2.2.2.1
  obtain ⟨-, -, record, -, only⟩ := init_effect call done
  have named : LiveDex call.c call.pid call.dex.key := ⟨⟨dex.2.1, dex.2.2.1, dex.2.2.2⟩, dex.1⟩
  refine sane_step_of_call call done (newPfl_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => init_sane call done dex (sane dex)
  obtain rfl := List.mem_singleton.mp member
  exact .inl record.1

theorem windDown_opStep : SaneOpStep IxOp.startWindDown := by
  refine saneOpStep_of_handler
    (routes (by simp [rows] : (IxOp.startWindDown, Impl.StartWindDown.windDownEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
  have count := (exactly_ok d.fits same ran).1
  let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := ((windDown_works call).mp done).2.2.2.1
  obtain ⟨-, -, is, only⟩ := windDown_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine sane_step_of_call call done (windDown_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => windDown_sane call done dex (sane dex)
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem matcher_opStep : SaneOpStep IxOp.setPortfolioMatcher := by
  refine saneOpStep_of_handler
    (routes (by simp [rows] : (IxOp.setPortfolioMatcher, Impl.SetMatcher.setMatcherEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
  have count := (exactly_ok d.fits same ran).1
  let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (matcher_onlyIf call done).2.2.2.2.2.1
  obtain ⟨-, -, -, is, only⟩ := matcher_effect call done
  have named := numbered.portfolios call.pfl.before.dex call.pfl.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
  refine sane_step_of_call call done (matcher_kept call done) (noRemains_of call done only fun k member => ?_) named
    fun dex => OwnerSane.matcher_sane call done dex (sane dex)
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem closePortfolio_opStep : SaneOpStep IxOp.closeAccount := by
  refine saneOpStep_of_handler
    (routes (by simp [rows] : (IxOp.closeAccount, Impl.ClosePortfolio.closePortfolioEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
  have count := (exactly_ok d.fits same ran).1
  let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (portfolio_onlyIf call done).2.2.2.2.2.2.1
  have named := numbered.portfolios call.pfl.before.dex call.pfl.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
  exact sane_step_of_call call done (closePortfolio_kept call done) (closePortfolio_noRemains call done) named
    fun dex => OwnerSane.portfolio_sane call done dex (sane dex)

/-- Closing a market needs `Sane` before it: a resolved market has lent nothing. -/
theorem closeMarket_opStep : SaneOpStep IxOp.closeMarket := by
  refine saneOpStep_of_handler
    (routes (by simp [rows] : (IxOp.closeMarket, Impl.CloseMarket.closeMarketEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered sane
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
  have count := (exactly_ok d.fits same ran).1
  let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have allowed := market_onlyIf call done
  have was := allowed.2.2.2.2.2.1
  have is : MarketOf call.c call.pid call.mkt.before.dex call.mkt.key := ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
  have limits := (sane call.mkt.before.dex).2.2.1 _ is
  have lent : call.mkt.before.insFronted = 0 := limits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 allowed.2.2.2.2.2.2.1
  have named := (numbered.markets _ _ is).1
  exact sane_step_of_call call done (closeMarket_kept call done lent) (closeMarket_noRemains call done) named
    fun dex => OwnerSane.market_sane call done dex (sane dex)

end Percolator.Core.Proofs.OwnerStep
