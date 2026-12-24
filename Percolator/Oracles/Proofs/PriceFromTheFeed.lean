import Percolator.Insurance.Audit.ShareValue
import Percolator.Oracles.Audit.AdapterHistory
import Percolator.Oracles.Proofs.AdapterCrankPromises
import Percolator.Oracles.Proofs.AdapterHistory
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.Price
import Percolator.Core.Proofs.HistoryOps
import Percolator.Insurance.Proofs.ShareCore

/-! # A market with the oracle adapter gets its price from the feed only

Issue #447. The two goals, with four steps to close (marked `sorry`); step 4 is proved. Allowed axioms: propext,
Classical.choice, Quot.sound. No native_decide, no bv_decide.

That the premises of the goals hold together is shown in `PriceFromTheFeedExample`, and a Crank on that chain in
`PriceFromTheFeedExampleCrank`, and
`PriceFromTheFeedExamplePrice` shows it as a Step in which the price moves. -/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.PriceFromTheFeed
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.AdapterHistory Percolator.Oracles.Audit.AdapterCrank
open Percolator.Insurance.Audit.ShareValue (Step CoreRun CoreRuns)
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.VerifiedHandler
open Percolator.Oracle Percolator.OracleAdapter

/-- The market `mkt` of the real Core gets its price from the adapter `a`: they name each other, and the market's price
key is the address that only the adapter signs for. -/
structure Fed (ada core : Deployment) (c : Chain) (dex mkt a : Pubkey) : Prop where
  programs : Reached Percolator.Oracle.Adapter.dispatch ada c ∧ Reached Percolator.Core.program core c ∧
    ada.progId ≠ core.progId
  market : MarketOf c core.progId dex mkt
  adapter : IsAdapter c ada.progId a
  names : (adapterAt c a).percProg = core.progId ∧ (adapterAt c a).market = mkt ∧ (adapterAt c a).dex = dex ∧
    (adapterAt c a).marketId = (marketAt c mkt).marketId
  key : IsProgramAddress (AdapterInit.seeds a) (adapterAt c a).pdaBump ada.progId (marketAt c mkt).oracleAuth
  alone : OnlyItSigns ada (marketAt c mkt).oracleAuth
  /-- ASSUMED: no other adapter signs for the same address (that would be a SHA-256 collision). -/
  own : ∀ b bump, IsProgramAddress (AdapterInit.seeds b) bump ada.progId (marketAt c mkt).oracleAuth → b = a

def ThePriceIsTheFeeds : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  let m := marketAt c mkt; let m' := marketAt c' mkt
  (m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort) ∨
  ∃ (d : Crank) (u : Percolator.Oracle.Update), Ran d ada c e c' ∧ d.adapter.key = a ∧ d.market.key = mkt ∧
    d.facts.decides = .ok u ∧ m'.markPrice = u.mark ∧ m'.lastOracleSlot = c.slot

def ItStaysFed : Prop := ∀ (ada core : Deployment) (c c' : Chain) (dex mkt a : Pubkey) (e : TxEntry) runs,
  Fed ada core c dex mkt a → Step ada core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId → Fed ada core c' dex mkt a

def SamePrice (m m' : Percolator.Rec.Market) : Prop :=
  m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort

/-! ### Step 1: what Core's instructions can do to the price

Hint: induction over `CoreRuns`. Per instruction: `Core.Proofs.RowTables.pricesMoveOnlyInAPriceUpdate` and
`aMarketStaysUntilItHasEnded` (with `everyRecordNamesARealDex` for the DEX); `Price.price_effect` with
`routes_price` says that the slot written is the chain's slot, which no `EntryStep` changes. A market that ended
cannot come back with the same number (`NumbersAreNew`). Every chain on the way is `Reached`
(`Insurance.Proofs.ShareCore.reached_then`). A `.other` run changes no record of Core. -/
theorem core_runs_price {core : Deployment} {c c' : Chain} {runs : List CoreRun} {dex mkt : Pubkey}
    (reached : Reached Percolator.Core.program core c) (path : CoreRuns core c runs c')
    (was : MarketOf c core.progId dex mkt) (is : MarketOf c' core.progId dex mkt)
    (same : (marketAt c' mkt).marketId = (marketAt c mkt).marketId) :
    Reached Percolator.Core.program core c' ∧ (marketAt c' mkt).oracleAuth = (marketAt c mkt).oracleAuth ∧
    (SamePrice (marketAt c mkt) (marketAt c' mkt) ∨
      (marketAt c' mkt).lastOracleSlot = c.slot ∧ ∃ r ∈ runs, (marketAt c mkt).oracleAuth ∈ r.signers) := by
  sorry

/-! ### Step 2: the adapter's side stays

Hint: `Proofs.AdapterHistory.one_entry` and `settingsStay` for one entry; `Reached` grows by it. In the `core` case of
`Step` the adapter's view is the path `forUs`. -/
theorem adapter_stays {ada core : Deployment} {c c' : Chain} {e : TxEntry} {runs : List CoreRun} {a : Pubkey}
    (reached : Reached Percolator.Oracle.Adapter.dispatch ada c) (here : IsAdapter c ada.progId a)
    (step : Step ada core c e runs c') :
    Reached Percolator.Oracle.Adapter.dispatch ada c' ∧ IsAdapter c' ada.progId a ∧
      AdapterHistory.settings (adapterAt c' a) = AdapterHistory.settings (adapterAt c a) := by
  sorry

/-! ### Step 3: whoever signs with the market's key is the crank of this adapter

Hint: `everyCallIsDescribed` and `AdapterCrankPromises.did`: only a Crank makes a call (Init and Record make none),
its call has the accounts `[market, authority (signer)]`, so the authority is `oracleAuth`. It did not sign the
transaction (`ExtendedSignerOk` against `alone`), so `SignsAsItself`, and `own` gives `a`; `names` and `Allowed` give
the market and Core. Build the `Crank` from `EntryStepWhere.ranLinked`, so that it keeps the deployed `cpi`. The entrypoints are
`fed.programs.1.1` and `fed.programs.2.1.1`. -/
theorem only_its_crank {ada core : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} {dex mkt a : Pubkey} (fed : Fed ada core c dex mkt a)
    (run : EntryStepWhere ada (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c')
    (signs : ∃ call ∈ calls, ∃ writable, call.hasAccount (marketAt c mkt).oracleAuth writable true) :
    ∃ d : Crank, Ran d ada c (.ours metas sg data calls) c' ∧ d.adapter.key = a ∧ d.market.key = mkt ∧
      d.core.key = core.progId ∧ Deployed d.core.key Percolator.Core.program d.cpi d.linked := by
  sorry

/-! ### Step 4: the crank's call ran Core

The crank reads the unix time and signs with seeds that it names: `Handler.untimed_linked` turns its run into one of
`entry`, and `Handler.accepted_all` says what a linked callee did. -/
/-- The crank's call was made, to the program that the adapter names, and it wrote nothing before it. -/
theorem crank_accepted (d : Crank) (ok : d.ok) (linked : pubkeyToBytes d.core.key ∈ d.linked) :
    ∃ u, d.facts.decides = .ok u ∧ (d.market.key, true, false) ∈ d.asked ∧
      AcceptedAll d.cpi d.core.key (request u) d.asked d.pid [] d.c d.committed := by
  obtain ⟨unique, adapter, market, writable, same, u, decided⟩ := (AdapterCrankPromises.did d ok).choose_spec.choose_spec.2.1
  obtain ⟨st, read⟩ := AdapterCrankPromises.read_ok d same
  obtain ⟨-, plan, -⟩ := AdapterCrankPromises.read_iff d read
  have program : (trailingInputs d.c d.metas d.sg d.ix d.pid (prefixIndex 4 d.enough) 4).key
      AdapterCrankPromises.updateCall.progSlot = d.core.key := rfl
  have timed : RanLinked d.linked d.cpi (Handler.entryTimed (fun now => adapterCrankHandler now.unixTime)
      Handler.getClockNow PErr.aliasedAccounts) d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨post, run⟩ := ok
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [run]
    have calls : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [run]
    rw [d.at_start AdapterCrankPromises.routedCrank] at run
    exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, run,
      committed, calls.symm⟩
  have run := Handler.untimed_linked (fun now => adapterCrankHandler now.unixTime) d.fits timed
  have all := Handler.accepted_all (fun _ => adapterCrankHandler d.c.unixTimestamp) (AdapterCrankPromises.safe _)
    (AdapterCrankPromises.bounded _) (spec := AdapterCrankPromises.updateCall) AdapterCrankPromises.sized
    (when_ := fun _ _ _ => true) (fun a slot new p => AdapterCrankPromises.after_eq d.c.unixTimestamp slot a slot new p)
    rfl d.fits run d.enough read (plan.trans decided) rfl (by rw [program]; exact linked)
  dsimp only at all
  rw [program] at all
  exact ⟨u, decided, List.mem_cons_self, all⟩

theorem crank_runs_core (d : Crank) (ok : d.ok) (deployed : Deployed d.core.key Percolator.Core.program d.cpi d.linked) :
    ∃ u c₀ after, d.facts.decides = .ok u ∧ SameContents d.asked c₀ d.c ∧
      CalleeRan d.core.key Percolator.Core.program (request u) d.asked c₀ after ∧
      ((after.acctOrEmpty d.market.key).data.size = (d.c.acctOrEmpty d.market.key).data.size →
      (d.c.acctOrEmpty d.market.key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat →
        CpiAccountSnapshot.of (d.committed.acctOrEmpty d.market.key) =
          CpiAccountSnapshot.of (after.acctOrEmpty d.market.key)) := by
  obtain ⟨u, decided, listed, all⟩ := crank_accepted d ok deployed.1
  obtain ⟨c₁, c₀, after, wrote, held, called, holds⟩ := all.ran deployed
  have untouched : ∀ k, c₁.acctOrEmpty k = d.c.acctOrEmpty k := fun k => wrote.others k (fun h => nomatch h)
  refine ⟨u, c₀, after, decided, fun a member => ?_, called, fun size small => ?_⟩
  · exact (held a member).trans (by rw [untouched])
  · exact holds d.market.key false listed (by rw [untouched]; exact size) (by rw [untouched]; exact small)

/-! ### Step 5: what Core does with that call

The clock of `c₀` is not the clock of the caller: `Deployed` does not say so. So nothing about the slot here (step 1 gives it).
Hint: as `Insurance.Proofs.DepositArrives.coreTakes`, build a `Core.Audit.Cranks.Price` from `CalleeRan`, then
`Price.price_works` and `price_effect`. -/
theorem core_takes_price {core mkt authority : Pubkey} {u : Percolator.Oracle.Update} {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program (request u) [(mkt, true, false), (authority, false, true)] c c') :
    (marketAt c' mkt).markPrice = u.mark ∧ (c'.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := by
  sorry

/-! ### The steps give the goals (proved) -/

/-- Core's view of any step. -/
theorem core_view {ada core : Deployment} {c c' : Chain} {e : TxEntry} {runs : List CoreRun}
    (step : Step ada core c e runs c') : CoreRuns core c runs c' := by
  cases step with
  | insurance _ forCore _ => exact forCore
  | core run _ _ _ => exact .core run (.nil _)
  | third _ forCore => exact .other forCore (.nil _)

theorem thePriceIsTheFeeds : ThePriceIsTheFeeds := by
  intro ada core c c' dex mkt a e runs fed step is same
  obtain ⟨-, -, price⟩ := core_runs_price fed.programs.2.1 (core_view step) fed.market is same
  rcases price with unchanged | ⟨slot, r, member, signer⟩
  · exact .inl unchanged
  cases step with
  | core _ unsigned _ _ =>
    simp only [List.mem_singleton] at member
    subst member
    exact absurd fed.alone.2.1 (unsigned _ signer)
  | third _ _ => exact absurd member List.not_mem_nil
  | insurance run _ signed =>
    refine .inr ?_
    obtain ⟨d, ran, isA, isM, isCore, deployed⟩ :=
      only_its_crank fed run (signed r member _ signer fed.alone.2.1)
    obtain ⟨u, c₀, after, decided, held, called, written⟩ := crank_runs_core d ran.1 deployed
    obtain ⟨mark, size⟩ := core_takes_price called
    have listed : (d.market.key, true, false) ∈ d.asked := by
      unfold AdapterCrank.Crank.asked
      exact List.mem_cons_self
    have start := held _ listed
    have data : (c₀.acctOrEmpty d.market.key).data = (d.c.acctOrEmpty d.market.key).data := by
      have := congrArg (fun s => s.data) start
      simp only [CpiAccountSnapshot.of] at this
      exact ByteArray.ext (Array.toList_inj.mp this)
    have end_ := written (size.trans (congrArg ByteArray.size data))
      (by rw [ran.2.2.1, isM, fed.market.2.1]; decide)
    have after_data : (d.committed.acctOrEmpty d.market.key).data = (after.acctOrEmpty d.market.key).data := by
      have := congrArg (fun s => s.data) end_
      simp only [CpiAccountSnapshot.of] at this
      exact ByteArray.ext (Array.toList_inj.mp this)
    have new : marketAt after d.market.key = marketAt c' mkt := by
      unfold marketAt
      rw [← after_data, ran.2.2.2.1, isM]
    rw [new] at mark
    exact ⟨d, u, ran, isA, isM, decided, mark, slot⟩

theorem itStaysFed : ItStaysFed := by
  intro ada core c c' dex mkt a e runs fed step is same
  obtain ⟨reachedCore, auth, -⟩ := core_runs_price fed.programs.2.1 (core_view step) fed.market is same
  obtain ⟨reachedAda, here, settings⟩ := adapter_stays fed.programs.1 fed.adapter step
  have field {α : Type} (f : Percolator.Oracle.Rec.Adapter → α)
      (kept : ∀ x, f (AdapterHistory.settings x) = f x) : f (adapterAt c' a) = f (adapterAt c a) := by
    rw [← kept (adapterAt c' a), settings, kept]
  have p := field (·.percProg) (fun _ => rfl)
  have m := field (·.market) (fun _ => rfl)
  have x := field (·.dex) (fun _ => rfl)
  have i := field (·.marketId) (fun _ => rfl)
  have b := field (·.pdaBump) (fun _ => rfl)
  refine ⟨⟨reachedAda, reachedCore, fed.programs.2.2⟩, is, here, ?_, ?_, ?_, ?_⟩
  · rw [p, m, x, i, same]
    exact fed.names
  · rw [b, auth]
    exact fed.key
  · rw [auth]
    exact fed.alone
  · rw [auth]
    exact fed.own

#print axioms crank_runs_core
#print axioms thePriceIsTheFeeds
#print axioms itStaysFed

end Percolator.Oracles.Proofs.PriceFromTheFeed
