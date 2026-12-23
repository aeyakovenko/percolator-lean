import Percolator.Core.Proofs.TakeoverRow
import Percolator.Core.Proofs.TradeSignedRow
import Percolator.Core.Proofs.TradeWithMatcherRow
import Percolator.Core.Proofs.InsurersStep
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.OwnerStep
import Percolator.Core.Proofs.CreateMarketStep
import Percolator.Core.Proofs.HistorySentences

/-! # `InsurersOpStep` for every row of the table, and 4e of the headline page -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Insurers

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never Percolator.Core.Audit.Positions
open Percolator.Core.Proofs.Never

/-- The row of the table for `IxOp.op`. -/
local macro "row " op:ident e:term : term =>
  `(Percolator.Core.routes (by simp [Percolator.Core.rows] : ($op, $e) ∈ Percolator.Core.rows))

private theorem no_market {c : Chain} {pid dex k : Pubkey} {P : Prop} (is : MarketOf c pid dex k) {n : Nat}
    (size : (c.acctOrEmpty k).data.size = n) (other : n ≠ Rec.Market.size.toNat) : P :=
  absurd (size.symm.trans is.2.1) other

/-! ### Rows whose `Kept` needs nothing but a successful call -/

open Percolator.Core.Audit.Cranks in
theorem price : InsurersOpStep IxOp.updateOracle :=
  of_handler (row IxOp.updateOracle Impl.NewPrice.priceEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (OwnerStep.price_kept call ok) sane is)

open Percolator.Core.Audit.Cranks in
theorem windDown : InsurersOpStep IxOp.startWindDown :=
  of_handler (row IxOp.startWindDown Impl.StartWindDown.windDownEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (windDown_kept call ok) sane is)

open Percolator.Core.Audit.Cranks in
theorem newPfl : InsurersOpStep IxOp.initPortfolio :=
  of_handler (row IxOp.initPortfolio Impl.NewPortfolio.initEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (newPfl_kept call ok) sane is)

open Percolator.Core.Audit.Resolve in
theorem resolve : InsurersOpStep IxOp.resolveMarket :=
  of_handler (row IxOp.resolveMarket Impl.Resolve.resolveEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (resolve_kept call ok) sane is)

open Percolator.Core.Audit.Resolve in
theorem claim : InsurersOpStep IxOp.claimResolved :=
  of_handler (row IxOp.claimResolved Impl.Claim.claimEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (claim_kept call ok) sane is)

open Percolator.Core.Audit.OwnerOps in
theorem matcher : InsurersOpStep IxOp.setPortfolioMatcher :=
  of_handler (row IxOp.setPortfolioMatcher Impl.SetMatcher.setMatcherEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (matcher_kept call ok) sane is)

open Percolator.Core.Audit.OwnerOps in
theorem closePortfolio : InsurersOpStep IxOp.closeAccount :=
  of_handler (row IxOp.closeAccount Impl.ClosePortfolio.closePortfolioEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    exact .committed ok (.of_kept (closePortfolio_kept call ok) sane is)

theorem deposit (kind : Audit.PayIn.Goal) (routed : Attempt.Routes Percolator.Core.program kind.op kind.entry) :
    InsurersOpStep kind.op :=
  of_handler routed fun d ok dex k sane is => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    exact .of_kept (payIn_kept call ok) sane is

theorem potPayout (pot : Audit.PotPayout.Pot) (routed : Attempt.Routes Percolator.Core.program pot.op pot.entry) :
    InsurersOpStep pot.op :=
  of_handler routed fun d ok dex k sane is => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    exact .of_kept (potPayout_kept call ok) sane is

theorem claimReward : InsurersOpStep IxOp.claimReward :=
  of_handler (row IxOp.claimReward Impl.ClaimReward.claimEntry) fun d ok dex k sane is => by
    let call : Audit.ClaimReward.Call := { d with enough := Nat.le_of_eq (Audit.ClaimReward.exactCount d ok).symm }
    exact .of_kept (claimReward_kept call ok) sane is

/-! ### Rows that touch no market -/

theorem initDex : InsurersOpStep IxOp.initDex :=
  of_handler (row IxOp.initDex Impl.initDexEntry) fun d ok dex k sane is => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok k with same | ⟨before, -⟩
    · exact .committed ok (.data (congrArg (·.data) same))
    · exact absurd is.2.1 before.not_record.1

open Percolator.Core.Audit.CreateMarket in
theorem createMarket : InsurersOpStep IxOp.createMarket :=
  of_handler (row IxOp.createMarket Impl.CreateMarket.createEntry) fun d ok dex k sane is => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, unused, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨only, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    refine .of_keys [call.dex.key, call.market.key] only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact no_market is isDex.2.2.1 (by decide)
    · exact absurd (unused.2.2.2.symm.trans is.2.2.1) (by decide)

theorem withdraw : InsurersOpStep IxOp.withdrawCollateral :=
  of_handler (row IxOp.withdrawCollateral Impl.Withdraw.withdrawEntry) fun d ok dex k sane is => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have p := Proofs.Withdraw.did (d := call) ok
    refine .of_keys [call.pfl.key, call.dest.key, call.vault.key] p.only fun m => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact no_market is p.isPortfolio.2.2.1 (by decide)
    · exact no_market is p.paid.destination.2.1 (by decide)
    · exact no_market is p.paid.source.2.1 (by decide)

/-! ### Rows that need a sane DEX: it is the market's own -/

open Percolator.Core.Audit.OwnerOps in
/-- A resolved market has lent nothing, and it closes only with an empty insurance. -/
theorem closeMarket : InsurersOpStep IxOp.closeMarket :=
  of_handler (row IxOp.closeMarket Impl.CloseMarket.closeMarketEntry) fun d ok dex k sane is => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have allowed := market_onlyIf call ok
    obtain ⟨-, paid, -, only⟩ := market_closed call ok
    refine .committed ok ?_
    by_cases here : k = call.mkt.key
    · subst here
      have lent : call.mkt.before.insFronted = 0 :=
        (sane.2.2.1 _ is).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 allowed.2.2.2.2.2.2.1
      exact .of_kept (closeMarket_kept call ok lent) sane is
    by_cases dest : k = call.dest.key
    · subst dest
      exact .data (congrArg (·.data) paid)
    · exact .data (congrArg (·.data) (call.after_of_onlyChanges ok only (by simp [here, dest])))

/-- The refresh and mode 0 only lend insurance. -/
theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    {dex k : Pubkey} (sane : Sane r.c r.pid dex) (is : MarketOf r.c r.pid dex k) : Stays r.sg r.c r.committed k := by
  obtain ⟨only, -, -⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  have facts : PortfolioOf r.c r.pid r.dex.key r.portfolio.key ∧
      ∀ a ∈ r.markets, (marketAt r.c a.key).dex = r.dex.key := by
    rcases which with h | h
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.refresh.wellFormed r
        (Proofs.PortfolioRan.refresh_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
    · cases h
      obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts Impl.PortfolioProgram.closeBroken.wellFormed r
        (Proofs.PortfolioRan.close_ran ok)
      exact ⟨f.pfl, fun a m => (f.market a m).1.2.2.2⟩
  refine .of_keys (d := r) (r.portfolio.key :: r.markets.map (·.key)) only fun m => ?_
  rcases List.mem_cons.mp m with first | listed
  · rw [first] at is
    exact no_market is facts.1.2.1 (by decide)
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp listed
  obtain rfl : r.dex.key = dex := (facts.2 a inside).symm.trans is.2.2.2
  have happ : r.Happened := ⟨ok, sane⟩
  exact .committed ok (.of_kept (portfolio_kept r which happ fun x member =>
    sane.2.2.2 x (portfolio_records r which happ x member).1) sane is)

theorem refresh : InsurersOpStep IxOp.refreshLeg :=
  of_handler (row IxOp.refreshLeg Impl.PortfolioProgram.refresh.entry) fun d ok dex k sane is => by
    obtain ⟨r, fine, c, pid, -, sg, committed⟩ := PortfolioCalls.refresh d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← sg, ← committed]
    exact portfolio r (.inl rfl) fine sane is

theorem liquidate : InsurersOpStep IxOp.liquidate :=
  of_handler (row IxOp.liquidate Impl.PortfolioProgram.closeBroken.entry) fun d ok dex k sane is => by
    obtain ⟨r, fine, c, pid, -, sg, committed, close⟩ := PortfolioCalls.close d ok
    rw [← c, ← pid] at sane is
    rw [← c, ← sg, ← committed]
    exact portfolio r (.inr close) fine sane is

/-! ### Clearing a dead position -/

/-- It writes the sides of the market and the count of positions, not its money. -/
theorem clear : InsurersOpStep IxOp.clearDeadLeg :=
  of_handler (row IxOp.clearDeadLeg Impl.ClearPosition.clearEntry) fun d ok dex k sane is => by
    have ran := d.ran ok
    have allowed := Proofs.ClearPosition.ok_of_ran d.fits ran
    obtain ⟨mkt, pfl, shape, -, ⟨_, isPfl⟩, -⟩ :=
      (Proofs.ClearPosition.refusedChangesNothing d.c d.pid d.metas d.sg d.ix d.fits).2 allowed
    obtain ⟨mkt', pfl', x, j, new, ms, -, -, -, -, -, -, -, wrote⟩ := Proofs.ClearPosition.did d.fits ran
    obtain ⟨rfl, rfl⟩ : mkt = mkt' ∧ pfl = pfl' := by simpa using shape.symm.trans ms
    refine .of_keys [mkt.key, pfl.key] (fun q out => wrote.others q out (by simp)) fun m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · have long : (d.c.acctOrEmpty mkt.key).data.size = 424 := is.2.1
      cases get : d.c.accts mkt.key with
      | none =>
        simp only [Chain.acctOrEmpty, get] at long
        exact absurd (show (0 : Nat) = 424 from long) (by decide)
      | some a =>
        have before : d.c.acctOrEmpty mkt.key = a := by simp only [Chain.acctOrEmpty, get]
        have written := wrote.written _ List.mem_cons_self (by simp) a get
        rw [TypedRecord.afterWrites_eq] at written
        have after : (d.committed.acctOrEmpty mkt.key).data =
            DslLifecycle.applyWordsBytes a.data (Proofs.ClearPosition.marketPuts new).words := by
          simp only [Chain.acctOrEmpty, written]
        rw [before] at long
        have now : marketAt d.committed mkt.key = { marketAt d.c mkt.key with
            oiLong := new.oiLong, oiShort := new.oiShort, rawBasisLong := new.rawLong,
            rawBasisShort := new.rawShort, activeLegs := new.activeLegs } := by
          unfold marketAt
          rw [after, before, Proofs.ClearPosition.marketPuts, Rec.Market.readBytes_set _ _ (by omega)]
          rfl
        unfold Stays
        rw [now]
        exact insurance_more (Nat.le_refl _) rfl
    · rw [List.mem_singleton.mp m] at is
      exact no_market is isPfl.2.1 (by decide)

/-! ### Every row -/

/-- A new row of the table makes this fail until it has its own. -/
theorem insurersOpStep_all : ∀ op ∈ Percolator.Core.rows.map Prod.fst, InsurersOpStep op := by
  intro op listed
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact initDex
    | exact createMarket
    | exact price
    | exact newPfl
    | exact deposit .portfolio (row IxOp.depositCollateral Impl.Deposit.collateralEntry)
    | exact withdraw
    | exact deposit .insurance (row IxOp.depositInsurance Impl.Deposit.insuranceEntry)
    | exact potPayout .insurance (row IxOp.withdrawInsurance Impl.PotPayout.insuranceEntry)
    | exact refresh
    | exact TradeSignedAttempts.laterRows.insurers
    | exact liquidate
    | exact clear
    | exact windDown
    | exact TakeoverAttempts.laterRows.insurers
    | exact resolve
    | exact claim
    | exact closePortfolio
    | exact claimReward
    | exact matcher
    | exact TradeWithMatcherAttempts.laterRows.insurers
    | exact deposit .buffer (row IxOp.depositBuffer Impl.Deposit.bufferEntry)
    | exact potPayout .buffer (row IxOp.withdrawBuffer Impl.PotPayout.bufferEntry)
    | exact closeMarket

/-- **4e of the headline page**, for the table as it is. -/
theorem insuranceFallsOnlyByItsKey_holds : Audit.Headline.InsuranceFallsOnlyByItsKey :=
  insuranceFallsOnlyByItsKey insurersOpStep_all

/-! ### Over a history -/

theorem opsInsurance : OpsInsurance := by
  intro dep c c' metas sg data calls reached numbered one d k was still _
  have statuses := reached_statuses MarketEach.marketOpSteps reached
  refine ⟨insuranceFallsOnlyByItsKey_holds dep d k c c' metas sg
    ⟨reached.1, (reached_sane opsStep reached).2 d, data, calls, one⟩ was, fun resolved => ?_⟩
  rcases (marketsLast_entry MarketEach.marketOpSteps reached statuses one).stays d k was with
    ⟨-, -, up, most⟩ | ⟨-, gone⟩
  · have before : (marketNow c k).status = STATUS_RESOLVED := resolved
    rw [before] at up
    exact UInt8.le_antisymm most up
  · exact absurd (gone.symm.trans still.2.1) (by decide)

/-- `insuranceStays_over_history`, for the table as it is. -/
theorem insuranceStays_ever {dep : Deployment} {dex k : Pubkey} {c c' : Chain} {es : List TxEntry}
    (reached : Reached Percolator.Core.program dep c) (is : MarketOf c dep.progId dex k)
    (path : HistoryPath (EntryStep dep) c es c')
    (unsigned : (marketAt c k).insuranceAuth ≠ Pubkey.zero →
      ∀ metas sg data calls, TxEntry.ours metas sg data calls ∈ es → (marketAt c k).insuranceAuth ∉ sg)
    (still : MarketOf c' dep.progId dex k) (same : (marketNow c' k).marketId = (marketNow c k).marketId) :
    ((marketAt c' k).status ≠ STATUS_RESOLVED →
      Headline.insurers (marketAt c k) ≤ Headline.insurers (marketAt c' k)) ∧
    ((marketAt c k).status = STATUS_RESOLVED → (marketAt c k).insuranceAuth ≠ Pubkey.zero →
      (marketAt c k).insurance.toNat ≤ (marketAt c' k).insurance.toNat) :=
  insuranceStays_over_history opsStep opsInsurance reached is path unsigned still same

end Percolator.Core.Proofs.Insurers

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Insurers."
