import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.CoveredStays
import Percolator.Core.Proofs.MarketRows
import Percolator.Core.Proofs.GrowthRows

/-!
# Headline 1a: what is covered is not taken, for every row of the table

Without my signature, a row leaves my positions as they are, or (refresh, mode 0, clearing, claim) keeps each one that
is live: in an active market and worth contracts. A new row makes `coveredSteps` fail until it has its own.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Covered

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (booked sided NoGainWaits marginNow worthNow money result)
open Percolator.Core.Proofs.Never

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

/-! ### Rows that change no portfolio -/

theorem initDex_covered : CoveredStep IxOp.initDex :=
  ⟨_, row IxOp.initDex Impl.initDexEntry, fun d ok dex p _ is _ _ _ => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    have done : call.ok := ok
    rcases Proofs.InitDex.untouched call done p with same | ⟨before, -⟩
    · exact .account same
    · exact absurd is.2.1 before.not_record.2⟩

open Percolator.Core.Audit.CreateMarket in
theorem createMarket_covered : CoveredStep IxOp.createMarket :=
  ⟨_, row IxOp.createMarket Impl.CreateMarket.createEntry, fun d ok dex p _ is _ _ _ => by
    let call : Audit.CreateMarket.Call := { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    have done : call.ok := ok
    have allowed := (Proofs.CreateMarket.works call).mp done
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call done
    refine of_keys [call.dex.key, call.market.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    obtain ⟨-, -, -, -, -, -, isDex, -, blank, -⟩ := allowed
    rcases m with here | here
    · exact absurd here (not_size is isDex.2.2.1 sizes.2.2)
    · refine absurd here (not_blank is fun marker => ?_)
      exact absurd (marker.symm.trans blank.2.2.2) (by decide)⟩

open Percolator.Core.Audit.Cranks in
theorem price_covered : CoveredStep IxOp.updateOracle :=
  ⟨_, row IxOp.updateOracle Impl.NewPrice.priceEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := ((price_works call).mp done).2.2.2.2.2.1
    obtain ⟨-, -, -, only⟩ := price_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Cranks in
theorem windDown_covered : CoveredStep IxOp.startWindDown :=
  ⟨_, row IxOp.startWindDown Impl.StartWindDown.windDownEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := ((windDown_works call).mp done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := windDown_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

open Percolator.Core.Audit.Resolve in
theorem resolve_covered : CoveredStep IxOp.resolveMarket :=
  ⟨_, row IxOp.resolveMarket Impl.Resolve.resolveEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (resolve_onlyIf call done).2.2.2.1
    obtain ⟨-, -, -, only⟩ := resolve_effect call done
    refine of_keys [call.mkt.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    exact absurd (List.mem_singleton.mp m) (not_size is market.2.2.1 sizes.2.1)⟩

/-! ### Payments -/

theorem deposit_covered (kind : Audit.PayIn.Goal)
    (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) : CoveredStep kind.op :=
  ⟨_, routed, fun d ok dex p _ is _ _ _ => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨-, -, -, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    obtain ⟨-, -, -, moves⟩ := Audit.PayIn.tokensArrive kind call done
    refine of_keys [call.goal.key, call.source.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · cases kind with
      | portfolio =>
        rw [here]
        exact .places fun j within => legs rfl j within
      | insurance => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
      | buffer => exact absurd here (not_size is takes.1.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)⟩

open Percolator.Core.Audit.Withdraw in
theorem withdraw_covered : CoveredStep IxOp.withdrawCollateral :=
  ⟨_, row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry, fun d ok dex p _ is _ _ _ => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have q := Proofs.Withdraw.did done
    obtain ⟨-, -, legs⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    refine of_keys [call.pfl.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done q.only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · rw [here]
      exact .places fun j within => legs j within
    · exact absurd here (not_size is q.paid.destination.2.1 sizes.1)
    · exact absurd here (not_size is q.paid.source.2.1 sizes.1)⟩

open Percolator.Core.Audit.PotPayout in
theorem potPayout_covered (pot : Audit.PotPayout.Pot)
    (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) : CoveredStep pot.op :=
  ⟨_, routed, fun d ok dex p _ is _ _ _ => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    have market := (Audit.PotPayout.onlyIf.1 pot call done).2.2.2.2.2.2.2.1
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := (Audit.PotPayout.tokensArrive pot call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)⟩

open Percolator.Core.Audit.ClaimReward in
theorem claimReward_covered : CoveredStep IxOp.claimReward :=
  ⟨_, row IxOp.claimReward Impl.ClaimReward.claimEntry, fun d ok dex p _ is _ _ _ => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    have done : call.ok := ok
    have market := (Audit.ClaimReward.onlyIf.1 call done).2.2.2.2.2.2.2.1
    obtain ⟨only, -⟩ := Audit.ClaimReward.nothingElseChanges call done
    have moves := (Audit.ClaimReward.tokensArrive call done).2.2
    refine of_keys [call.mkt.key, call.dest.key, call.vault.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with here | here | here
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · exact absurd here (not_size is moves.destination.2.1 sizes.1)
    · exact absurd here (not_size is moves.source.2.1 sizes.1)⟩

/-! ### A new portfolio, a matcher and the two closes -/

open Percolator.Core.Audit.Cranks in
theorem newPfl_covered : CoveredStep IxOp.initPortfolio :=
  ⟨_, row IxOp.initPortfolio Impl.NewPortfolio.initEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have blank : byteArrayReadU32 call.pfl.old.data 0 = 0 :=
      ((init_works call).mp done).2.2.2.2.2.2.2.2.2.2
    obtain ⟨-, -, -, -, only⟩ := init_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    refine absurd (List.mem_singleton.mp m) (not_blank is ?_)
    exact fun marker => absurd (marker.symm.trans blank) (by decide)⟩

open Percolator.Core.Audit.OwnerOps in
theorem matcher_covered : CoveredStep IxOp.setPortfolioMatcher :=
  ⟨_, row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, places, -, -, only⟩ := matcher_effect call done
    refine of_keys [call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rw [List.mem_singleton.mp m]
    exact .places fun j within => places j within⟩

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio_covered : CoveredStep IxOp.closeAccount :=
  ⟨_, row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry, fun d ok dex p _ is ⟨unsigned, _⟩ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have allowed := portfolio_onlyIf call done
    obtain ⟨-, paid, -, only⟩ := portfolio_closed call done
    refine of_keys [call.pfl.key, call.owner.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · obtain ⟨-, -, -, -, -, signed, -, owns, -⟩ := allowed
      refine absurd ?_ unsigned
      rw [here]
      change call.pfl.before.owner ∈ call.sg
      rw [owns]
      exact signed
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)⟩

open Percolator.Core.Audit.OwnerOps in
theorem closeMarket_covered : CoveredStep IxOp.closeMarket :=
  ⟨_, row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market := (market_onlyIf call done).2.2.2.2.2.1
    obtain ⟨-, paid, -, only⟩ := market_closed call done
    refine of_keys [call.mkt.key, call.dest.key]
      (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with here | m
    · exact absurd here (not_size is market.2.2.1 sizes.2.1)
    · rw [List.mem_singleton.mp m]
      exact .data (congrArg (·.data) paid)⟩

theorem refresh_covered : CoveredStep IxOp.refreshLeg :=
  ⟨_, row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry, fun d ok dex p sane is _ free covered => by
    obtain ⟨r, fine, c, pid, after, -⟩ := Never.refresh_call d ok
    rw [← c, ← pid] at sane is
    rw [← c] at free covered
    rw [← c, ← after]
    exact portfolio_stays r (.inl rfl) fine sane is free covered⟩

theorem liquidate_covered : CoveredStep IxOp.liquidate :=
  ⟨_, row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry, fun d ok dex p sane is _ free covered => by
    obtain ⟨r, close, fine, c, pid, after, -⟩ := Never.closeBroken_call d ok
    rw [← c, ← pid] at sane is
    rw [← c] at free covered
    rw [← c, ← after]
    exact portfolio_stays r (.inr close) fine sane is free covered⟩

/-! ### Clearing a dead position, and a claim -/

theorem clear_covered : CoveredStep IxOp.clearDeadLeg :=
  ⟨_, row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry, fun d ok dex p sane is _ _ _ => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, ⟨other, isMkt⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    obtain ⟨mkt', pfl', x, j, new, shape', -, -, -, -, -, -, -, wrote⟩ := Proofs.ClearPosition.did d.fits ran
    obtain ⟨rfl, rfl⟩ : mkt = mkt' ∧ pfl = pfl' := by
      have eq := shape.symm.trans shape'
      simp only [List.cons.injEq, and_true] at eq
      exact eq
    have only : d.OnlyChanges [mkt.key, pfl.key] := d.onlyChanges wrote
      (fun q member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
        rcases member with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl) (fun _ member => (List.not_mem_nil member).elim)
    refine of_keys [mkt.key, pfl.key] (fun k out => d.after_of_onlyChanges ok only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact absurd first (not_size is isMkt.2.1 sizes.2.1)
    have here := List.mem_singleton.mp m
    subst here
    rw [shape] at ran allowed
    have bounds : AgaveTxBounds d.c [mkt, pfl] d.sg d.ix := shape ▸ d.fits
    let r : Audit.ClearPosition.Clear :=
      ⟨d.c, d.pid, dex, d.sg, d.ix, mkt, pfl, bounds, d.opcode.2, allowed, sane, is⟩
    have same : ∀ k, d.committed.acctOrEmpty k = r.after.acctOrEmpty k := Never.clear_same r ran
    obtain ⟨⟨gone, dead, free, -⟩, -, -, portfolio, -⟩ := Proofs.ClearPosition.closesOnePosition r
    intro l listed active live
    obtain ⟨member, -⟩ := List.mem_filter.mp listed
    have other_ : l.marketId ≠ gone.marketId := by
      intro id
      obtain ⟨-, -, held, at_, -, -, state⟩ := dead
      have nodup := (sane.2.1 _ is).2.2.1
      obtain rfl : l = gone := one_of nodup member held id
      have market : marketAt d.c l.market = r.m := by
        rw [at_]
        rfl
      rw [market] at active live
      rcases state with down | ⟨-, none_⟩
      · exact absurd (active.symm.trans down) (by decide)
      · exact live none_
    have after : l ∈ positions r.after pfl.key := (free.2.2 l).mpr (.inl ⟨member, other_⟩)
    have committed : l ∈ positions d.committed pfl.key := by
      unfold positions at after ⊢
      rw [same]
      exact after
    have eq : d.after.acctOrEmpty pfl.key = d.committed.acctOrEmpty pfl.key := by
      refine d.after_acct ok (.inl ?_)
      rw [same]
      have kept := (Proofs.ClearPosition.closesOnePosition r).2.2.2.2.1 pfl.key
        (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [show (r.after.acctOrEmpty pfl.key).lamports = (d.c.acctOrEmpty pfl.key).lamports from kept]
      exact sane.2.2.2 pfl.key (.inr is)
    refine ⟨l, ?_, rfl, rfl, rfl⟩
    unfold positions at committed ⊢
    rw [eq]
    exact committed⟩

open Percolator.Core.Audit.Resolve in
theorem claim_covered : CoveredStep IxOp.claimResolved :=
  ⟨_, row IxOp.claimResolved Impl.Claim.claimEntry, fun d ok dex p _ is _ _ _ => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, market, -, -, resolved, -, -, at_, -⟩ := claim_onlyIf call done
    obtain ⟨-, -, -, others, -, -, -, -, only⟩ := claim_effect call done
    refine of_keys [call.mkt.key, call.pfl.key] (fun k out => call.after_of_onlyChanges done only out) fun m => ?_
    rcases List.mem_cons.mp m with first | m
    · exact absurd first (not_size is market.2.2.1 sizes.2.1)
    rw [List.mem_singleton.mp m]
    intro l listed active _
    obtain ⟨member, -⟩ := List.mem_filter.mp listed
    unfold positions at member ⊢
    obtain ⟨has, used⟩ := List.mem_filter.mp member
    obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
    refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, within, ?_⟩, used⟩, rfl, rfl, rfl⟩
    refine others j (List.mem_range.mp within) fun claimed => ?_
    have here : (positionIn (d.c.acctOrEmpty call.pfl.key).data j).market = call.mkt.key := by
      rw [claimed]
      exact at_
    rw [here] at active
    exact absurd (active.symm.trans resolved) (by decide)⟩

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem coveredSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, CoveredStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact initDex_covered
    | exact createMarket_covered
    | exact price_covered
    | exact newPfl_covered
    | exact deposit_covered .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw_covered
    | exact deposit_covered .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout_covered .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh_covered
    | exact ⟨_, TradeSignedAttempts.routed, TradeSignedAttempts.laterRows.covered⟩
    | exact liquidate_covered
    | exact clear_covered
    | exact windDown_covered
    | exact ⟨_, TakeoverAttempts.routed, TakeoverAttempts.laterRows.covered⟩
    | exact resolve_covered
    | exact claim_covered
    | exact closePortfolio_covered
    | exact claimReward_covered
    | exact matcher_covered
    | exact ⟨_, TradeWithMatcherAttempts.routed, TradeWithMatcherAttempts.laterRows.covered⟩
    | exact deposit_covered .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout_covered .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket_covered

/-- **Headline 1a**, for the table as it is. -/
theorem nobodyTakesWhatIsCovered : Audit.Headline.NobodyTakesWhatIsCovered := by
  intro dep dex p c c' metas sg call is unsigned alone free covered
  obtain ⟨entry, sane, data, calls, step⟩ := call
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  obtain ⟨long, listed⟩ := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  obtain ⟨run, routed, each⟩ := coveredSteps _ listed
  cases step with
  | ours policy signed _ unlinked done recorded =>
    rename_i cpi linked returns post _
    let d : Attempt run (byteArrayRead data 0) 0 :=
      ⟨c, dep.progId, sg, data, metas, cpi, linked, returns, Nat.zero_le _, bounds, ⟨long, rfl⟩, policy, unlinked⟩
    have ok : d.ok := ⟨post, (routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done)⟩
    have after : d.committed = commitIx c metas sg post := by
      unfold Attempt.committed
      rw [(routed _ _ _ _ _ d.start d.fits rfl long rfl).symm.trans (entry ▸ done)]
    have stays := each d ok dex p sane is ⟨unsigned, alone⟩ free covered
    intro l listed_ active live
    obtain ⟨l', now, same⟩ := stays l listed_ active live
    -- the transaction removes no account that still holds a position
    have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p := by
      rcases InitDex.emptied d.c d.committed p with e | empty
      · rw [d.after_eq ok]
        exact e
      · rw [← d.after_eq ok] at empty
        rw [positions_empty empty] at now
        exact absurd now List.not_mem_nil
    refine ⟨l', ?_, same⟩
    rw [← after]
    unfold positions at now ⊢
    rw [← eq]
    exact now

end Percolator.Core.Proofs.Covered
