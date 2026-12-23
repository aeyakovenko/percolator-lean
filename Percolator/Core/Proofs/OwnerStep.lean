import Percolator.Core.Proofs.NeverStep
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.OwnerSane
import Percolator.Core.Proofs.WithdrawSane
import Percolator.Core.Proofs.ResolveStep
import Percolator.Core.Proofs.Program

/-! # Ops 4, 5, 14, 19, 22 and 26 are steps of a DEX's history -/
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

theorem price_opStep : OpStep IxOp.updateOracle := by
  refine opStep_of_handler (routes (by simp [rows] : (IxOp.updateOracle, Impl.NewPrice.priceEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
  have count := (exactly_ok d.fits same ran).1
  let call : Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := ((price_works call).mp done).2.2.2.2.2.1
  obtain ⟨-, -, is, only⟩ := price_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine step_of_call call done (price_kept call done) (noRemains_of call done only fun k member => ?_) named
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem newPfl_opStep : OpStep IxOp.initPortfolio := by
  refine opStep_of_handler (routes (by simp [rows] : (IxOp.initPortfolio, Impl.NewPortfolio.initEntry) ∈ rows)) ?_
  intro dep d ok _ _ _
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
  have count := (exactly_ok d.fits same ran).1
  let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have dex := ((init_works call).mp done).2.2.2.2.2.2.1
  obtain ⟨-, -, record, -, only⟩ := init_effect call done
  have named : LiveDex call.c call.pid call.dex.key := ⟨⟨dex.2.1, dex.2.2.1, dex.2.2.2⟩, dex.1⟩
  refine step_of_call call done (newPfl_kept call done) (noRemains_of call done only fun k member => ?_) named
  obtain rfl := List.mem_singleton.mp member
  exact .inl record.1

theorem windDown_opStep : OpStep IxOp.startWindDown := by
  refine opStep_of_handler (routes (by simp [rows] : (IxOp.startWindDown, Impl.StartWindDown.windDownEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
  have count := (exactly_ok d.fits same ran).1
  let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := ((windDown_works call).mp done).2.2.2.1
  obtain ⟨-, -, is, only⟩ := windDown_effect call done
  have named := (numbered.markets call.mkt.before.dex call.mkt.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩).1
  refine step_of_call call done (windDown_kept call done) (noRemains_of call done only fun k member => ?_) named
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem matcher_opStep : OpStep IxOp.setPortfolioMatcher := by
  refine opStep_of_handler
    (routes (by simp [rows] : (IxOp.setPortfolioMatcher, Impl.SetMatcher.setMatcherEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
  have count := (exactly_ok d.fits same ran).1
  let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (matcher_onlyIf call done).2.2.2.2.2.1
  obtain ⟨-, -, -, is, only⟩ := matcher_effect call done
  have named := numbered.portfolios call.pfl.before.dex call.pfl.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
  refine step_of_call call done (matcher_kept call done) (noRemains_of call done only fun k member => ?_) named
  obtain rfl := List.mem_singleton.mp member
  exact .inl is.1

theorem closePortfolio_opStep : OpStep IxOp.closeAccount := by
  refine opStep_of_handler
    (routes (by simp [rows] : (IxOp.closeAccount, Impl.ClosePortfolio.closePortfolioEntry) ∈ rows)) ?_
  intro dep d ok _ _ numbered
  obtain ⟨st, post, same, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
  have count := (exactly_ok d.fits same ran).1
  let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have was := (portfolio_onlyIf call done).2.2.2.2.2.2.1
  have named := numbered.portfolios call.pfl.before.dex call.pfl.key ⟨was.2.1, was.2.2.1, was.2.2.2, rfl⟩
  exact step_of_call call done (closePortfolio_kept call done) (closePortfolio_noRemains call done) named

/-- What the end of the transaction removes held no record: `Sane` after the instruction stays. -/
theorem sane_removed {c c' : Chain} {pid dex : Pubkey} (clean : NoRemains c c')
    (sane : Sane (removeEmptied c c') pid dex) : Sane c' pid dex := by
  have each : ∀ k, c'.acctOrEmpty k = (removeEmptied c c').acctOrEmpty k ∨
      ((removeEmptied c c').acctOrEmpty k).data.size = 0 ∧ (c'.acctOrEmpty k).data.size = 0 := by
    intro k
    cases get : c'.accts k with
    | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
    | some a =>
      by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty k) (c.acctOrEmpty k)
      · have removed : (removeEmptied c c').accts k = none := by
          simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
        refine .inr ⟨by simp only [Chain.acctOrEmpty, removed]; rfl, ?_⟩
        have now : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        exact (clean k (by rw [now]; exact gone.1)).elim (fun same => absurd same gone.2) id
      · have found : (removeEmptied c c').accts k = some a := by
          simp only [removeEmptied, get, gone, ↓reduceIte]
        exact .inl (by simp only [Chain.acctOrEmpty, found, get])
  refine Proofs.Withdraw.sane_records sane fun k is => (each k).elim id fun ⟨old, new⟩ => ?_
  have none : ∀ n : Nat, n = 0 → n ≠ Rec.Market.size.toNat ∧ n ≠ Rec.Portfolio.accountSize.toNat :=
    fun _ h => by subst h; decide
  rcases is with h | h | h | h
  · exact absurd h.2.1 (none _ old).1
  · exact absurd h.2.1 (none _ old).2
  · exact absurd h.2.1 (none _ new).1
  · exact absurd h.2.1 (none _ new).2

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
  refine ⟨step_of_call call done (closeMarket_kept call done lent) (closeMarket_noRemains call done) named,
    fun dex => ?_⟩
  refine sane_removed (closeMarket_noRemains call done) ?_
  change Sane (removeEmptied call.c call.committed) call.pid dex
  rw [← call.after_eq done]
  exact OwnerSane.market_sane call done dex (sane dex)

/-! ### The same with `Sane` carried along -/

theorem sane_committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (ok : d.ok) (clean : NoRemains d.c d.committed) (sane : ∀ dex, Sane d.after d.pid dex) :
    ∀ dex, Sane d.committed d.pid dex := fun x => sane_removed clean (d.after_eq ok ▸ sane x)

theorem price_saneOpStep : SaneOpStep IxOp.updateOracle :=
  saneOpStep_of price_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.updateOracle, Impl.NewPrice.priceEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
        have count := (exactly_ok d.fits mem ran).1
        let call : Price := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨-, -, is, only⟩ := price_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          obtain rfl := List.mem_singleton.mp member
          exact .inl is.1
        rw [← pid]
        refine sane_committed call done (clean) fun dex => ?_
        exact price_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

theorem newPfl_saneOpStep : SaneOpStep IxOp.initPortfolio :=
  saneOpStep_of newPfl_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.initPortfolio, Impl.NewPortfolio.initEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
        have count := (exactly_ok d.fits mem ran).1
        let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨-, -, record, -, only⟩ := init_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          obtain rfl := List.mem_singleton.mp member
          exact .inl record.1
        rw [← pid]
        refine sane_committed call done (clean) fun dex => ?_
        exact init_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

theorem windDown_saneOpStep : SaneOpStep IxOp.startWindDown :=
  saneOpStep_of windDown_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.startWindDown, Impl.StartWindDown.windDownEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
        have count := (exactly_ok d.fits mem ran).1
        let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨-, -, is, only⟩ := windDown_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          obtain rfl := List.mem_singleton.mp member
          exact .inl is.1
        rw [← pid]
        refine sane_committed call done (clean) fun dex => ?_
        exact windDown_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

theorem matcher_saneOpStep : SaneOpStep IxOp.setPortfolioMatcher :=
  saneOpStep_of matcher_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.setPortfolioMatcher, Impl.SetMatcher.setMatcherEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
        have count := (exactly_ok d.fits mem ran).1
        let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨-, -, -, is, only⟩ := matcher_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          obtain rfl := List.mem_singleton.mp member
          exact .inl is.1
        rw [← pid]
        refine sane_committed call done (clean) fun dex => ?_
        exact OwnerSane.matcher_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

theorem closePortfolio_saneOpStep : SaneOpStep IxOp.closeAccount :=
  saneOpStep_of closePortfolio_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.closeAccount, Impl.ClosePortfolio.closePortfolioEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
        have count := (exactly_ok d.fits mem ran).1
        let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        rw [← pid]
        refine sane_committed call done (closePortfolio_noRemains call done) fun dex => ?_
        exact OwnerSane.portfolio_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

open Percolator.Core.Audit.Resolve in
theorem resolve_saneOpStep : SaneOpStep IxOp.resolveMarket :=
  saneOpStep_of Resolve.resolve_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.resolveMarket, Impl.Resolve.resolveEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Audit.Resolve.routes_resolve ok
        have count : d.metas.length = 1 := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨_, _, is, only⟩ := Audit.Resolve.resolve_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          obtain rfl := List.mem_singleton.mp member
          exact .inl is.1
        rw [← pid]
        refine sane_committed call done clean fun dex => ?_
        exact EndSane.resolve_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

open Percolator.Core.Audit.Resolve in
theorem claim_saneOpStep : SaneOpStep IxOp.claimResolved :=
  saneOpStep_of Resolve.claim_opStep fun dep _ _ _ _ _ _ reached _ sane byte step =>
    of_handler (routes (by simp [rows] : (IxOp.claimResolved, Impl.Claim.claimEntry) ∈ rows))
      (Q := fun _ b => ∀ dex, Sane b dep.progId dex)
      reached byte step fun d ok pid same => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Audit.Resolve.routes_claim ok
        have count : d.metas.length = 2 := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
        have done : call.ok := ok
        obtain ⟨-, -, -, -, -, -, mktIs, pflIs, only⟩ := Audit.Resolve.claim_effect call done
        have clean : NoRemains call.c call.committed := noRemains_of call done only fun k member => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact .inl mktIs.1
          · exact .inl pflIs.1
        rw [← pid]
        refine sane_committed call done clean fun dex => ?_
        exact EndSane.claim_sane call done dex (by
          change Sane d.c d.pid dex
          rw [pid, same]
          exact sane dex)

end Percolator.Core.Proofs.OwnerStep
