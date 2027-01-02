import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Audit.Never
import Percolator.Core.Proofs.BankruptcyBufferRows
import Percolator.Core.Proofs.LentSteps
import Percolator.Core.Proofs.LockStep
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.HistoryOps

/-! # What one step of a market's history leaves

A step in which the market stays and is not resolved. What each kind of step leaves of the positions, of the indices and
of the bankruptcy buffer. Used for the promises about a late and a quick keeper (`LateKeeper`, `QuickKeeper`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.LateKeeper
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lent (held)
open Percolator.Core.Proofs.Never (path_append)

/-- One step of the program in which the market `k` stays the same market and is not resolved. -/
structure Step (dep : Deployment) (dex k : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop where
  reached : Reached Percolator.Core.program dep a
  step : EntryStep dep a e b
  before : MarketOf a dep.progId dex k
  after : MarketOf b dep.progId dex k
  same : (marketAt b k).marketId = (marketAt a k).marketId
  open_yet : (marketAt b k).status ≠ STATUS_RESOLVED

/-- The market that a successful price update names is within the program's limits. -/
theorem call_limits (dep : Deployment) {a : Chain} (reached : Reached Percolator.Core.program dep a)
    (d : Audit.Cranks.Price) (at_ : d.c = a) (pid : d.pid = dep.progId) (ok : d.ok) :
    Positions.Limits d.mkt.before := by
  have r : Audit.MarketAt d.mkt.old d.pid := (Cranks.price_checks d ok).2.2.2.2.2.1
  have same : marketAt a d.mkt.key = d.mkt.before := by
    rw [← at_]
    rfl
  have market : MarketOf a dep.progId d.mkt.before.dex d.mkt.key := by
    rw [← at_, ← pid]
    exact ⟨r.2.1, r.2.2.1, r.2.2.2, rfl⟩
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep reached).2 d.mkt.before.dex
  have limits := (sane.2.2.1 d.mkt.key market).1
  rwa [same] at limits

/-- What is at `k` has a number above `n`, or has the number `n` and `P`. A history keeps this. -/
theorem g1_along (dep : Deployment) (dex k : Pubkey) (n : UInt64) (P : Rec.Market → Prop)
    (hP : ∀ m m', Audit.Never.OnlyMarketCounters m m' → m.status ≤ m'.status → m'.status ≤ STATUS_RESOLVED → P m → P m')
    (x y : Chain) (es : List TxEntry) (path : HistoryPath (EntryStep dep) x es y)
    (reached : Reached Percolator.Core.program dep x) (live : Proofs.Never.LiveDex x dep.progId dex)
    (below : n < (dexAt x dex).nextMarketId)
    (market : MarketOf x dep.progId dex k →
      n < (marketAt x k).marketId ∨ (n = (marketAt x k).marketId ∧ P (marketAt x k))) :
    MarketOf y dep.progId dex k →
      n < (marketAt y k).marketId ∨ (n = (marketAt y k).marketId ∧ P (marketAt y k)) := by
  have done := Proofs.Never.along Proofs.Never.opsStep
    (Inv := fun z => Proofs.Never.LiveDex z dep.progId dex ∧ n < (dexAt z dex).nextMarketId ∧
      (MarketOf z dep.progId dex k →
        n < (marketAt z k).marketId ∨ (n = (marketAt z k).marketId ∧ P (marketAt z k))))
    path reached (Proofs.Never.reached_numbered Proofs.Never.opsStep reached) ⟨live, below, market⟩ (by
      intro a b reachedA _ step how ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes dex live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets dex k is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · rcases market was with later | ⟨same, holds⟩
        · rw [Proofs.Never.counters_number rules]
          exact .inl later
        · refine .inr ⟨same.trans (Proofs.Never.counters_number rules).symm, ?_⟩
          rcases how with quiet | ⟨metas, sg, data, calls, -, one⟩
          · have data := quiet.data k was.1 is.1
            have eq : marketAt b k = marketAt a k := by
              unfold marketAt
              rw [data]
            rw [eq]
            exact holds
          · rcases Proofs.MarketEach.aMarketStaysUntilItHasEnded dep dex k a b _ ⟨reachedA, live.1, one⟩ was with
              ⟨-, counters, mono, top⟩ | ⟨-, gone⟩
            · exact hP _ _ counters mono top holds
            · have size := is.2.1
              rw [gone] at size
              exact absurd size (by decide)
      · exact .inl (UInt64.lt_of_lt_of_le below fresh))
  exact done.2.2.2

/-- A market that is there before and after a history was there all the way, and its status only moved forward. -/
theorem still_there (dep : Deployment) (dex k : Pubkey) (c a c' : Chain) (es fs : List TxEntry)
    (reached : Reached Percolator.Core.program dep c) (one : HistoryPath (EntryStep dep) c es a)
    (two : HistoryPath (EntryStep dep) a fs c') (at_ : MarketOf c dep.progId dex k)
    (end_ : MarketOf c' dep.progId dex k) (same : (marketAt c' k).marketId = (marketAt c k).marketId)
    (open_yet : (marketAt c' k).status ≠ STATUS_RESOLVED) :
    MarketOf a dep.progId dex k ∧ (marketAt a k).marketId = (marketAt c k).marketId ∧
    (marketAt a k).status ≠ STATUS_RESOLVED ∧ (marketAt a k).maxMoveBps = (marketAt c k).maxMoveBps ∧
    (marketAt a k).bankruptcyBufferAuth = (marketAt c k).bankruptcyBufferAuth := by
  have numbered := Proofs.Never.reached_numbered Proofs.Never.opsStep reached
  obtain ⟨live, below, -⟩ := numbered.markets dex k at_
  have reachedA : Reached Percolator.Core.program dep a := by
    obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
    exact ⟨entry, ne, c₀, _, fresh, path_append old one⟩
  have first := g1_along dep dex k (marketAt c k).marketId (fun _ => True) (fun _ _ _ _ _ h => h) c a es one
    reached live below (fun _ => .inr ⟨rfl, trivial⟩)
  have liveA : Proofs.Never.LiveDex a dep.progId dex ∧ (marketAt c k).marketId < (dexAt a dex).nextMarketId := by
    have done := Proofs.Never.along Proofs.Never.opsStep
      (Inv := fun z => Proofs.Never.LiveDex z dep.progId dex ∧ (marketAt c k).marketId < (dexAt z dex).nextMarketId)
      one reached numbered ⟨live, below⟩ (by
        intro x y _ _ step _ ⟨live, below⟩
        obtain ⟨now, up⟩ := step.dexes dex live
        exact ⟨now, UInt64.lt_of_lt_of_le below up⟩)
    exact done.2
  have there : MarketOf a dep.progId dex k ∧ (marketAt a k).marketId = (marketAt c k).marketId := by
    apply Classical.byContradiction
    intro not
    have last := g1_along dep dex k (marketAt c k).marketId (fun _ => False) (fun _ _ _ _ _ h => h) a c' fs two
      reachedA liveA.1 liveA.2 (fun is => (first is).elim .inl fun h => absurd ⟨is, h.1.symm⟩ not) end_
    rcases last with later | ⟨-, no⟩
    · rw [same] at later
      exact UInt64.lt_irrefl _ later
    · exact no
  have open_a : (marketAt a k).status ≠ STATUS_RESOLVED := by
    intro resolved
    have last := g1_along dep dex k (marketAt c k).marketId (fun m => m.status = STATUS_RESOLVED)
      (fun m m' _ mono top h => UInt8.le_antisymm top (h ▸ mono)) a c' fs two
      reachedA liveA.1 liveA.2 (fun _ => .inr ⟨there.2.symm, resolved⟩) end_
    rcases last with later | ⟨-, stays⟩
    · rw [same] at later
      exact UInt64.lt_irrefl _ later
    · exact open_yet stays
  have rules := Proofs.Never.rulesNeverChange Proofs.Never.opsStep dep dex k c a reached at_ ⟨es, one⟩ there.1
    there.2
  unfold Audit.Never.OnlyMarketCounters at rules
  refine ⟨there.1, there.2, open_a, ?_, ?_⟩
  · rw [rules]
  · rw [rules]

/-- A step that is not a price update leaves the indices of an active market, and a winding one keeps them too. -/
theorem index_stays (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (quiet : ¬ UpdatesPrice k e) (side : UInt8) : index (marketAt b k) side = index (marketAt a k) side := by
  have live := ((Proofs.Never.reached_numbered Proofs.Never.opsStep s.reached).markets dex k s.before).1
  rcases Proofs.Lend.pricesMoveOnlyInAPriceUpdate dep dex k a b e ⟨s.reached, live.1, s.step⟩ s.before s.after with
    ⟨-, -, long, short⟩ | ⟨metas, sg, data, calls, rfl, byte, -⟩
  · unfold index
    rw [long, short]
  · by_cases named : ∃ m ∈ metas, m.key = k
    · exact absurd (show UpdatesPrice k (.ours metas sg data calls) = true by
        simp only [UpdatesPrice, decide_eq_true_eq]
        exact ⟨byte, named⟩) quiet
    · have no : metaIsWritable metas k ≠ true := fun w => by
        obtain ⟨m, mem, h⟩ := List.any_eq_true.mp w
        exact named ⟨m, mem, beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h).1⟩
      have eq : marketAt b k = marketAt a k := by
        have step := s.step
        cases step
        unfold marketAt Chain.acctOrEmpty
        rw [Proofs.Committed.readOnly no]
      rw [eq]

/-- A price update changes no portfolio and not the bankruptcy buffer. -/
theorem price_leaves (dep : Deployment) (dex k : Pubkey) (a b : Chain) (e : TxEntry) (s : Step dep dex k a e b)
    (price : UpdatesPrice k e) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
    (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  cases e with
  | other q => exact absurd price (by simp [UpdatesPrice])
  | ours metas sg data calls =>
    simp only [UpdatesPrice, decide_eq_true_eq] at price
    have numbered := Proofs.Never.reached_numbered Proofs.Never.opsStep s.reached
    have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
    have saneAfter := (Proofs.Never.opsStep dep a b metas sg data calls s.reached numbered sane s.step).2 dex
    have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
    have all := Proofs.Pays.of_call Percolator.Core.itself (Q := fun b' => b' = b →
        PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
            (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer)
      entry price.1 s.step (fun d ok pid start _ _ done => by
        obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Audit.Cranks.routes_price ok
        have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
        let call : Audit.Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
        have works : call.ok := ok
        have lim := call_limits dep s.reached call start pid works
        obtain ⟨now, -, is, only⟩ := Audit.Cranks.price_effect call lim works
        have kept : ∀ x, (b.acctOrEmpty x).lamports ≠ 0 → call.after.acctOrEmpty x = b.acctOrEmpty x := by
          intro x funded
          rw [← done] at funded ⊢
          exact call.after_acct works (.inl funded)
        have rest : ∀ x, x ≠ call.mkt.key → call.after.acctOrEmpty x = a.acctOrEmpty x := fun x ne => by
          rw [← start]
          exact call.after_of_onlyChanges works only fun m => ne (List.mem_singleton.mp m)
        have atP := kept p (saneAfter.2.2.2 p (.inr (.inr there)))
        have atK := kept k (saneAfter.2.2.2 k (.inr (.inl s.after)))
        have ne : p ≠ call.mkt.key := fun eq => by
          have apart : Rec.Market.size.toNat ≠ Rec.Portfolio.accountSize.toNat := by decide
          have size : (call.after.acctOrEmpty call.mkt.key).data.size = Rec.Portfolio.accountSize.toNat := by
            rw [← eq, atP]
            exact there.2.1
          exact apart (is.2.2.1.symm.trans size)
        have eqP : b.acctOrEmpty p = a.acctOrEmpty p := atP.symm.trans (rest p ne)
        refine ⟨?_, ?_, ?_⟩
        · unfold PortfolioOf portfolioAt at there ⊢
          rwa [eqP] at there
        · unfold held sided positions
          rw [eqP]
        · unfold marketAt
          rw [← atK]
          by_cases here : k = call.mkt.key
          · rw [here]
            change (marketAt call.after call.mkt.key).bankruptcyBuffer = _
            rw [show marketAt call.after call.mkt.key = call.mkt.after from rfl, now, ← start,
              Proofs.NewMoney.rolled_eq]
            rfl
          · rw [rest k here])
    exact all rfl

/-- A call of the refresh or of the closing: what it leaves on the chain is what it shows. -/
theorem g3_committed {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (x : Pubkey) : r.committed.acctOrEmpty x = r.after.acctOrEmpty x := by
  obtain ⟨only, own, others⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which ok
  refine Proofs.Never.committed_after r ok only (fun y m => ?_) x
  have rich : ∀ {R : Type} (a : AttemptAccount R), a.OnlyDataChanges → a.new.lamports ≠ 0 := by
    intro R a h
    rw [h.2.1]
    exact h.1
  rcases List.mem_cons.mp m with first | listed
  · rw [first]
    exact rich _ own
  · obtain ⟨a, inside, same⟩ := List.mem_map.mp listed
    have := rich _ (others a inside)
    obtain ⟨meta_, -, built⟩ := List.mem_map.mp inside
    subst built
    exact same ▸ this

/-- Where the portfolio of a call, and every other one, is afterwards. -/
theorem g3_portfolios {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex p : Pubkey) (there : PortfolioOf r.committed r.pid dex p) :
    PortfolioOf r.c r.pid dex p ∧ (r.committed.acctOrEmpty p = r.c.acctOrEmpty p ∨
      (p = r.portfolio.key ∧ dex = r.dex.key)) := by
  have same := g3_committed r which h.1
  obtain ⟨only, own, others⟩ := Proofs.PortfolioRan.onlyTheseAccounts r which h.1
  have whole := Proofs.PortfolioRan.wholePortfolio r which h
  by_cases mine : p ∈ r.portfolio.key :: r.markets.map (·.key)
  · rcases List.mem_cons.mp mine with first | listed
    · have now := (Proofs.PortfolioSane.headerStays r which h).2.2.2.1
      have dex_ : dex = r.dex.key := by
        have one := there.2.2.2
        unfold portfolioAt at one
        rw [same p, first] at one
        exact one.symm.trans now.2.2.2
      subst dex_
      exact ⟨first ▸ whole.2.1, .inr ⟨first, rfl⟩⟩
    · exfalso
      obtain ⟨a, inside, key⟩ := List.mem_map.mp listed
      have size := (others a inside).2.2
      have market : (r.c.acctOrEmpty p).data.size = Rec.Market.size.toNat := by
        have facts : ∀ a ∈ r.markets, MarketOf r.c r.pid r.dex.key a.key := by
          rcases which with w | w
          · cases w
            obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := (·.c)) (mk := fun _ next => next)
                Impl.PortfolioProgram.refresh.wellFormed r
              (Proofs.PortfolioRan.refresh_ran h.1)
            exact fun a m => (f.market a m).1
          · cases w
            obtain ⟨f, -⟩ := Proofs.PortfolioAttempt.facts (cap := fun _ => 0) (mk :=
                Percolator.Core.Proofs.PortfolioAttempt.markIf (·.c != 0))
                Impl.PortfolioProgram.closeBroken.wellFormed r
              (Proofs.PortfolioRan.close_ran h.1)
            exact fun a m => (f.market a m).1
        exact key ▸ (facts a inside).2.1
      have after : (r.after.acctOrEmpty p).data.size = (r.c.acctOrEmpty p).data.size := by
        obtain ⟨meta_, -, built⟩ := List.mem_map.mp inside
        subst built
        exact key ▸ size
      have portfolio := there.2.1
      rw [same p, after, market] at portfolio
      exact absurd portfolio (by decide)
  · have kept := only p mine
    refine ⟨?_, .inl kept⟩
    unfold PortfolioOf portfolioAt at there ⊢
    rwa [kept] at there

/-- After the call, the portfolio of the call is settled. -/
theorem g3_after {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (k : Pubkey) : ∀ l ∈ held r.committed r.portfolio.key k, l.entryK = index (marketAt r.committed k) l.side := by
  intro l member
  have same := g3_committed r which h.1
  unfold held sided at member
  obtain ⟨inSided, market⟩ := List.mem_filter.mp member
  obtain ⟨inside, side⟩ := List.mem_filter.mp inSided
  have positions_ : positions r.committed r.portfolio.key = positions r.after r.portfolio.key := by
    unfold positions
    rw [same]
  have market_ : marketAt r.committed k = marketAt r.after k := by
    unfold marketAt
    rw [same]
  rw [positions_] at inside
  have settled := (Proofs.PortfolioThen.upToDateAfterwards r which h).1 l inside (of_decide_eq_true side)
  rw [market_, ← of_decide_eq_true market]
  exact settled.1

/-- A step that is a refresh or a closing is such a call, on a sane DEX. -/
theorem g3_call (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate) (Q : Chain → Prop)
    (each : ∀ r : PortfolioText.Call (byteArrayRead data 0), r.isRefresh ∨ r.isClose → r.Happened → r.pid = dep.progId →
      r.c = a → r.sg = sg → Q r.committed) : Q b := by
  have entry : dep.entrypoint = Percolator.Core.program := by
    obtain ⟨entry, -⟩ := s.reached
    exact entry
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
  refine Proofs.Pays.of_call (run := Percolator.Core.program) Percolator.Core.itself entry rfl s.step
    (fun d ok pid same _ sgs => ?_)
  have go : ∀ (count : PortfolioText.Accounts.count ≤ d.metas.length),
      byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate → Q d.committed := by
    intro count which
    let r : PortfolioText.Call (byteArrayRead data 0) := { d with enough := count }
    have happened : r.Happened := ⟨ok, by
      change Sane d.c d.pid r.dex.key
      rw [same, pid]
      exact sane _⟩
    exact each r which happened pid same sgs
  refine go ?_ op
  have count : ∀ {o : UInt8} (e : Attempt Percolator.Core.program o 0), e.ok →
      o = IxOp.refreshLeg ∨ o = IxOp.liquidate →
      PortfolioText.Accounts.count ≤ e.metas.length := by
    intro o e ok_ which
    rcases which with rfl | rfl
    · exact Proofs.PortfolioRan.refresh_count ok_
    · exact Proofs.PortfolioRan.close_count ok_
  exact count d ok op

/-- Refresh and closing: the portfolio of the call is settled afterwards, and every other one is as before. -/
theorem settles_by_portfolio (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.refreshLeg ∨ byteArrayRead data 0 = IxOp.liquidate)
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  refine g3_call dep dex k a b metas sg data calls s op (Q := fun b => PortfolioOf b dep.progId dex p →
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side)
    (fun r which h pid same _ there => ?_) there
  rw [← pid] at there ⊢
  rw [← same]
  obtain ⟨was, unchanged | ⟨mine, -⟩⟩ := g3_portfolios r which h dex p there
  · refine ⟨was, fun l member => .inl ?_⟩
    unfold held sided positions at member ⊢
    rwa [unchanged] at member
  · subst mine
    exact ⟨was, fun l member => .inr (g3_after r which h k l member)⟩

/-- What `settles_by_trade` says of a portfolio, from a chain before to a chain after. -/
def g4_Goal (pid dex k p : Pubkey) (a b : Chain) : Prop := PortfolioOf b pid dex p →
  PortfolioOf a pid dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side

theorem g4_same {pid dex k p : Pubkey} {a b : Chain} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    g4_Goal pid dex k p a b := fun there => by
  refine ⟨?_, fun l inside => .inl ?_⟩
  · unfold PortfolioOf portfolioAt at there ⊢
    rwa [same] at there
  · unfold held sided positions at inside ⊢
    rwa [same] at inside

theorem g4_settled {pid dex k p : Pubkey} {a b : Chain} (was : PortfolioOf a pid dex p) (settled : Settled b p) :
    g4_Goal pid dex k p a b := fun _ => by
  refine ⟨was, fun l inside => .inr ?_⟩
  obtain ⟨sided_, at_⟩ := List.mem_filter.mp inside
  obtain ⟨here, side⟩ := List.mem_filter.mp sided_
  have now := (settled l here (of_decide_eq_true side)).1
  rwa [of_decide_eq_true at_] at now

theorem g4_trades {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (sane : ∀ x, Sane d.c d.pid x) (dex k p : Pubkey) :
    g4_Goal d.pid dex k p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨t, matcher, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = t.dex
  rotate_left
  · intro isP
    exact g4_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mp isP
  by_cases one : p = t.a ∨ p = t.b
  · exact g4_settled was (TradeDone.settled_after done (sane _) p (by simpa [TradeAttempts.dealOf] using one)) isP
  have same : positions d.committed p = positions d.c p :=
    (TradeDone.untouched done was (fun e => one (.inl e)) fun e => one (.inr e)).1
  refine ⟨was, fun l inside => .inl ?_⟩
  unfold held sided at inside ⊢
  rwa [same] at inside

theorem g4_takes {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (sane : ∀ x, Sane d.c d.pid x) (dex k p : Pubkey) :
    g4_Goal d.pid dex k p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨h, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = h.dex
  rotate_left
  · intro isP
    exact g4_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid h.dex p := (TakeoverDone.kinds_after done (sane _) p).2.1.mp isP
  by_cases one : p = h.loser ∨ p = h.taker
  · exact g4_settled was (TakeoverDone.settled_after done (sane _) p
      (by simpa [TradeAttempts.hitOf] using one)) isP
  have notM : p ≠ h.market := fun e => by
    have m := done.records.2.2
    have size : Rec.Portfolio.accountSize.toNat = Rec.Market.size.toNat := was.2.1.symm.trans (e ▸ m.2.1)
    exact absurd size (by decide)
  exact g4_same (TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notM) isP

/-- The three trades and the takeover: a position that changed is settled. -/
theorem settles_by_trade (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∈ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k ∨ l.entryK = index (marketAt b k) l.side := by
  have sane := (Never.reached_sane Never.opsStep s.reached).2
  have entry : dep.entrypoint = Percolator.Core.program := s.reached.1
  have each : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
      byteArrayRead data 0 = op →
      (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → g4_Goal d.pid dex k p d.c d.committed) →
      g4_Goal dep.progId dex k p a b := fun op run routed byte goal =>
    Pays.of_call routed (Q := fun b => g4_Goal dep.progId dex k p a b) entry byte s.step fun d ok pid same _ _ => by
      have := goal d ok (fun x => by rw [pid, same]; exact sane x)
      rwa [pid, same] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at op
  rcases op with byte | byte | byte
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_trades d ok (TradeSignedAttempts.trades d ok) h dex k p) there
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_trades d ok (TradeWithMatcherAttempts.trades d ok) h dex k p) there
  · exact each _ _ Percolator.Core.itself byte
      (fun d ok h => g4_takes d ok (TakeoverAttempts.takes d ok) h dex k p) there

/-- A portfolio after the call has no position, or was one before and holds only what it held. -/
def g5_Keeps (c c' : Chain) (pid dex p : Pubkey) : Prop :=
  PortfolioOf c' pid dex p → sided c' p = [] ∨ (PortfolioOf c pid dex p ∧ ∀ l ∈ sided c' p, l ∈ sided c p)

theorem g5_same {c c' : Chain} {pid dex p : Pubkey} (eq : c'.acctOrEmpty p = c.acctOrEmpty p) :
    g5_Keeps c c' pid dex p := by
  intro is
  refine .inr ⟨?_, fun l m => ?_⟩
  · unfold PortfolioOf portfolioAt at is ⊢
    rwa [eq] at is
  · unfold sided positions at m ⊢
    rwa [eq] at m

theorem g5_lamports {c c' : Chain} {pid dex p : Pubkey} {n : UInt64}
    (eq : c'.acctOrEmpty p = { c.acctOrEmpty p with lamports := n }) : g5_Keeps c c' pid dex p := by
  have data : (c'.acctOrEmpty p).data = (c.acctOrEmpty p).data := by rw [eq]
  have owner : (c'.acctOrEmpty p).owner = (c.acctOrEmpty p).owner := by rw [eq]
  intro is
  refine .inr ⟨?_, fun l m => ?_⟩
  · unfold PortfolioOf portfolioAt at is ⊢
    rwa [data, owner] at is
  · unfold sided positions at m ⊢
    rwa [data] at m

theorem g5_size {c c' : Chain} {pid dex p : Pubkey}
    (size : (c'.acctOrEmpty p).data.size ≠ Rec.Portfolio.accountSize.toNat) : g5_Keeps c c' pid dex p :=
  fun is => absurd is.2.1 size

theorem g5_size_eq {c c' : Chain} {pid dex p : Pubkey} {n : Nat} (size : (c'.acctOrEmpty p).data.size = n)
    (other : n ≠ Rec.Portfolio.accountSize.toNat) : g5_Keeps c c' pid dex p :=
  g5_size (by rw [size]; exact other)

theorem g5_token {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {pid dex p : Pubkey} (now : (d.committed.acctOrEmpty p).data.size = 165) : g5_Keeps d.c d.after pid dex p := by
  refine g5_size ?_
  rcases Proofs.InitDex.emptied d.c d.committed p with eq | eq <;> rw [d.after_eq ok]
  · rw [eq, now]
    decide
  · rw [eq]
    decide

theorem g5_places {c c' : Chain} {pid dex p : Pubkey} (owner : (c.acctOrEmpty p).owner = pid)
    (size : (c.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat)
    (marker : byteArrayReadU32 (c.acctOrEmpty p).data 0 = Rec.Portfolio.marker)
    (dex' : (portfolioAt c' p).dex = (portfolioAt c p).dex)
    (places : ∀ j < 8, positionIn (c'.acctOrEmpty p).data j = positionIn (c.acctOrEmpty p).data j ∨
      (positionIn (c'.acctOrEmpty p).data j).active = 0 ∨
      (positionIn (c'.acctOrEmpty p).data j).side = SIDE_FLAT) : g5_Keeps c c' pid dex p := by
  intro is
  refine .inr ⟨⟨owner, size, marker, dex' ▸ is.2.2.2⟩, fun l m => ?_⟩
  unfold sided positions at m ⊢
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at m ⊢
  obtain ⟨⟨⟨j, low, rfl⟩, used⟩, sideOk⟩ := m
  rcases places j low with same | free | flat
  · exact ⟨⟨⟨j, low, same.symm⟩, used⟩, sideOk⟩
  · exact absurd free used
  · exact absurd flat sideOk

theorem g5_free {c c' : Chain} {pid dex p : Pubkey}
    (free : ∀ j < 8, (positionIn (c'.acctOrEmpty p).data j).active = 0) : g5_Keeps c c' pid dex p := by
  intro _
  refine .inl ?_
  unfold sided positions
  refine List.filter_eq_nil_iff.mpr fun l has => ?_
  obtain ⟨has, used⟩ := List.mem_filter.mp has
  obtain ⟨j, within, rfl⟩ := List.mem_map.mp has
  exact absurd (free j (List.mem_range.mp within)) (of_decide_eq_true used)

/-- What a row has to show. -/
def g5_Row (op : UInt8) : Prop := ∀ (dep : Deployment) (a b : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → byteArrayRead data 0 = op →
  EntryStep dep a (.ours metas sg data calls) b → (∀ x, Sane a dep.progId x) → (∀ x, Sane b dep.progId x) →
  ∀ dex p, g5_Keeps a b dep.progId dex p

theorem g5_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex p, g5_Keeps d.c d.after d.pid dex p) :
    g5_Row op := by
  intro dep a b metas sg data calls entry byte step saneA saneB
  refine Proofs.Pays.of_call routed (Q := fun b => (∀ x, Sane b dep.progId x) → ∀ dex p, g5_Keeps a b dep.progId dex p)
    entry byte step (fun d ok pid same _ _ saneAfter dex p is => ?_) saneB
  have funded := (saneAfter dex).2.2.2 p (.inr (.inr is))
  have eq : d.after.acctOrEmpty p = d.committed.acctOrEmpty p := by
    rw [d.after_eq ok]
    cases get : d.committed.accts p with
    | none => simp [Chain.acctOrEmpty, removeEmptied, get]
    | some x =>
      have rich : x.lamports ≠ 0 := by simpa [Chain.acctOrEmpty, get] using funded
      simp [Chain.acctOrEmpty, removeEmptied, get, rich]
  have isAfter : PortfolioOf d.after dep.progId dex p := by
    unfold PortfolioOf portfolioAt at is ⊢
    rwa [eq]
  have sidedEq : sided d.after p = sided d.committed p := by
    unfold sided positions
    rw [eq]
  have this := each d ok (fun x => by rw [pid, same]; exact saneA x) dex p
  rw [pid, same] at this
  rw [← sidedEq]
  exact this isAfter

theorem g5_initDex : g5_Row IxOp.initDex :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.InitDex.Call := { d with enough := Nat.le_of_eq (Proofs.InitDex.exact_count d ok).symm }
    rcases Proofs.InitDex.untouched call ok p with same | ⟨-, now⟩
    · exact g5_same same
    · exact g5_size now.not_record.2

theorem g5_createMarket : g5_Row IxOp.createMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.CreateMarket.Call :=
      { d with enough := Nat.le_of_eq (Proofs.CreateMarket.exactlyFour d ok).symm }
    obtain ⟨-, -, -, -, -, -, isDex, -, -, -⟩ := (Proofs.CreateMarket.works call).mp ok
    obtain ⟨-, record, -⟩ := Proofs.CreateMarket.exactlyAsAsked call ok
    obtain ⟨only, -, dexData, -⟩ := Proofs.CreateMarket.nothingElseChanges call ok
    by_cases mine : p ∈ [call.dex.key, call.market.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges ok only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq (dexData.2.2.trans isDex.2.2.1) (by decide)
    · exact g5_size_eq record.2.2.1 (by decide)

open Percolator.Core.Audit.PayIn in
theorem g5_deposit (kind : Audit.PayIn.Goal) : g5_Row kind.op :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.PayIn.Call kind := { d with enough := Nat.le_of_eq (Audit.PayIn.exactCount kind d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, -, takes, -⟩ := Audit.PayIn.onlyIf.1 kind call done
    obtain ⟨got, -, after, legs⟩ := Audit.PayIn.goalGetsIt kind call done
    obtain ⟨only, -⟩ := Audit.PayIn.nothingElseChanges kind call done
    have moves := Audit.PayIn.tokensArrive kind call done
    by_cases mine : p ∈ [call.goal.key, call.source.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · cases kind with
      | portfolio =>
        have gained : Rec.Portfolio.readBytes call.goal.new.data = { Rec.Portfolio.readBytes call.goal.old.data with
            bankrupt := 0, capital := (Rec.Portfolio.readBytes call.goal.old.data).capital + call.amount } := got
        have dex' : (portfolioAt call.after call.goal.key).dex = (portfolioAt call.c call.goal.key).dex := by
          change (Rec.Portfolio.readBytes call.goal.new.data).dex = (Rec.Portfolio.readBytes call.goal.old.data).dex
          rw [gained]
        have old := takes.1
        exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (legs rfl j within)
      | crossMarginBuffer => exact g5_size_eq after.1.2.2.1 (by decide)
      | bankruptcyBuffer => exact g5_size_eq after.1.2.2.1 (by decide)
    · exact g5_token done (moves.sourceBytes.2.1.trans moves.source.2.1)
    · exact g5_token done (moves.destinationBytes.2.1.trans moves.destination.2.1)

theorem g5_potPayout (pot : Audit.PotPayout.Pot) : g5_Row pot.op :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    let call : Audit.PotPayout.Call pot :=
      { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm }
    have done : call.ok := ok
    obtain ⟨-, -, after⟩ := Audit.PotPayout.onlyThisPotPays pot call done
    obtain ⟨only, -⟩ := Audit.PotPayout.nothingElseChanges pot call done
    have moves := Audit.PotPayout.tokensArrive pot call done
    by_cases mine : p ∈ [call.mkt.key, call.dest.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · exact g5_size_eq after.2.2.1 (by decide)
    · exact g5_token done (moves.destinationBytes.2.1.trans moves.destination.2.1)
    · exact g5_token done (moves.sourceBytes.2.1.trans moves.source.2.1)

open Percolator.Core.Audit.Withdraw in
theorem g5_withdraw : g5_Row IxOp.withdrawCollateral :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex a => by
    let call : Audit.Withdraw.Call := { d with enough := Proofs.Withdraw.atLeast d ok }
    have done : call.ok := ok
    have p := Proofs.Withdraw.did (d := call) done
    have old := p.isPortfolio
    obtain ⟨now, -, legs, -⟩ := Proofs.Withdraw.yourFreeMoneyPays call done
    by_cases mine : a ∈ [call.pfl.key, call.dest.key, call.vault.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done p.only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl
    · have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
        change call.pfl.after.dex = call.pfl.before.dex
        rw [now]
      exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (legs j within)
    · exact g5_token done (p.paid.destinationBytes.2.1.trans p.paid.destination.2.1)
    · exact g5_token done (p.paid.sourceBytes.2.1.trans p.paid.source.2.1)

open Percolator.Core.Audit.Cranks in
theorem g5_newPfl : g5_Row IxOp.initPortfolio :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_init ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : NewPfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, empty, -, -, only⟩ := init_effect call done
    by_cases mine : p ∈ [call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    refine g5_free fun j within => ?_
    have zero : positionIn (call.after.acctOrEmpty call.pfl.key).data j = noPosition := empty j within
    change (positionIn (call.after.acctOrEmpty call.pfl.key).data j).active = 0
    rw [zero]
    decide

open Percolator.Core.Audit.Cranks in
theorem g5_price : g5_Row IxOp.updateOracle :=
  g5_of_handler Percolator.Core.itself fun d ok sane dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_price ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Price := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have market : Audit.MarketAt call.mkt.old call.pid := (Cranks.price_checks call done).2.2.2.2.2.1
    have lim := (sane call.mkt.before.dex).2.2.1 call.mkt.key ⟨market.2.1, market.2.2.1, market.2.2.2, rfl⟩
    obtain ⟨-, -, is, only⟩ := price_effect call lim.1 done
    by_cases mine : p ∈ [call.mkt.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    exact g5_size_eq is.2.2.1 (by decide)

open Percolator.Core.Audit.Cranks in
theorem g5_windDown : g5_Row IxOp.startWindDown :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_windDown ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : WindDown := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := windDown_effect call done
    by_cases mine : p ∈ [call.mkt.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    exact g5_size_eq is.2.2.1 (by decide)

open Percolator.Core.Audit.Resolve in
theorem g5_resolve : g5_Row IxOp.resolveMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_resolve ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ResolveCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, is, only⟩ := resolve_effect call done
    by_cases mine : p ∈ [call.mkt.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    exact g5_size_eq is.2.2.1 (by decide)

open Percolator.Core.Audit.Resolve in
theorem g5_claim : g5_Row IxOp.claimResolved :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_claim ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClaimCall := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨-, -, -, -, -, -, oldP, -⟩ := claim_onlyIf call done
    obtain ⟨pflNow, -, taken, others, -, -, mktRec, -, only⟩ := claim_effect call done
    by_cases mine : p ∈ [call.mkt.key, call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq mktRec.2.2.1 (by decide)
    have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
      change call.pfl.after.dex = call.pfl.before.dex
      rw [pflNow]
    refine g5_places oldP.2.1 oldP.2.2.1 oldP.2.2.2 dex' fun j within => ?_
    by_cases here : j = call.index
    · subst here
      refine .inr (.inl ?_)
      have now : positionIn (call.after.acctOrEmpty call.pfl.key).data call.index = noPosition := taken
      change (positionIn (call.after.acctOrEmpty call.pfl.key).data call.index).active = 0
      rw [now]
      decide
    · exact .inl (others j within here)

open Percolator.Core.Audit.OwnerOps in
theorem g5_matcher : g5_Row IxOp.setPortfolioMatcher :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_matcher ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : Matcher := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    have old := (matcher_onlyIf call done).2.2.2.2.2.1
    obtain ⟨now, places, -, -, only⟩ := matcher_effect call done
    by_cases mine : p ∈ [call.pfl.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    obtain rfl := List.mem_singleton.mp mine
    have dex' : (portfolioAt call.after call.pfl.key).dex = (portfolioAt call.c call.pfl.key).dex := by
      change call.pfl.after.dex = call.pfl.before.dex
      rw [now]
    exact g5_places old.2.1 old.2.2.1 old.2.2.2 dex' fun j within => .inl (places j within)

open Percolator.Core.Audit.OwnerOps in
theorem g5_closePortfolio : g5_Row IxOp.closeAccount :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_portfolio ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : ClosePfl := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := portfolio_closed call done
    have size := (gone call done _ closed.2.1 closed.2.2).1
    by_cases mine : p ∈ [call.pfl.key, call.owner.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit Percolator.Core.Audit.OwnerOps in
theorem g5_closeEmptied : g5_Row IxOp.closeEmptied :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed CloseEmptiedText.routes ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseEmptiedText.Call := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨shut, paid, -, only⟩ := CloseEmptiedText.closed call done
    have size := (gone call done _ shut.2.1 shut.2.2).1
    by_cases mine : p ∈ [call.pfl.key, call.taker.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit.OwnerOps in
theorem g5_closeMarket : g5_Row IxOp.closeMarket :=
  g5_of_handler Percolator.Core.itself fun d ok _ dex p => by
    obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed routes_market ok
    have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
    let call : CloseMkt := { d with enough := Nat.le_of_eq count.symm }
    have done : call.ok := ok
    obtain ⟨closed, paid, -, only⟩ := market_closed call done
    have size := (gone call done _ closed.2.1 closed.2.2).1
    by_cases mine : p ∈ [call.mkt.key, call.dest.key]
    rotate_left
    · exact g5_same (call.after_of_onlyChanges done only mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · exact g5_size_eq size (by decide)
    · exact g5_lamports paid

open Percolator.Core.Audit.ClearPosition Percolator.Core.Proofs.ClearPosition in
theorem g5_clear : g5_Row IxOp.clearDeadLeg :=
  g5_of_handler Percolator.Core.itself fun d ok sane dex p => by
    let r : Audit.ClearPosition.Call :=
      { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm }
    have happened : r.Happened := ⟨ok, sane _⟩
    obtain ⟨i, l, n', f⟩ := facts r happened
    by_cases mine : p ∈ [r.mkt.key, r.pfl.key]
    rotate_left
    · exact g5_same (f.others p mine)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl
    · obtain ⟨data, size, -, eq⟩ := f.marketData
      refine g5_size_eq (n := Rec.Market.size.toNat) ?_ (by decide)
      change (r.after.acctOrEmpty r.mkt.key).data.size = _
      rw [eq]
      change data.size = _
      rw [size]
    intro is
    have old := (portfolio_same f dex r.pfl.key).mp is
    refine .inr ⟨old, fun x m => ?_⟩
    unfold sided positions at m ⊢
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at m ⊢
    obtain ⟨⟨⟨j, low, rfl⟩, used⟩, sideOk⟩ := m
    change (positionIn (r.after.acctOrEmpty r.pfl.key).data j).active ≠ 0 at used
    change (positionIn (r.after.acctOrEmpty r.pfl.key).data j).side ≠ SIDE_FLAT at sideOk
    by_cases here : j = i
    · subst here
      by_cases gain : l.posPnl = 0
      · rw [f.places.2.2 gain] at used
        exact absurd rfl used
      · rw [f.places.2.1 gain] at sideOk
        exact absurd rfl sideOk
    · exact ⟨⟨⟨j, low, (f.places.1 j low here).symm⟩, used⟩, sideOk⟩

theorem g5_rows : ∀ byte ∈ Percolator.Core.rows.map Prod.fst, byte ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
    IxOp.tradeWithMatcher, IxOp.takeover] → g5_Row byte := by
  intro byte listed op
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact g5_initDex
    | exact g5_createMarket
    | exact g5_newPfl
    | exact g5_price
    | exact g5_deposit .portfolio
    | exact g5_withdraw
    | exact g5_deposit .crossMarginBuffer
    | exact g5_potPayout .crossMarginBuffer
    | exact g5_clear
    | exact g5_windDown
    | exact g5_resolve
    | exact g5_claim
    | exact g5_closePortfolio
    | exact g5_closeEmptied
    | exact g5_potPayout .reward
    | exact g5_matcher
    | exact g5_deposit .bankruptcyBuffer
    | exact g5_potPayout .bankruptcyBuffer
    | exact g5_closeMarket
    | exact absurd (by simp) op

/-- All other rows: no position appears or changes. New portfolios are empty. -/
theorem settles_by_rest (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 ∉ [IxOp.refreshLeg, IxOp.liquidate, IxOp.trade,
      IxOp.tradeWithMatcher, IxOp.takeover, IxOp.updateOracle])
    (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    held b p k = [] ∨ PortfolioOf a dep.progId dex p ∧ ∀ l ∈ held b p k, l ∈ held a p k := by
  obtain ⟨bounds, ran⟩ := s.step.ran
  have entry := s.reached.1
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have saneA := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2
  have reachedB : Reached Percolator.Core.program dep b := by
    obtain ⟨e, ne, c₀, history, fresh, old⟩ := s.reached
    exact ⟨e, ne, c₀, _, fresh, path_append old (.entry s.step (.nil _))⟩
  have saneB := (Proofs.Never.reached_sane Proofs.Never.opsStep reachedB).2
  have row := g5_rows _ listed (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at op ⊢
    exact ⟨op.1, op.2.1, op.2.2.1, op.2.2.2.1, op.2.2.2.2.1⟩)
  rcases row dep a b metas sg data calls entry rfl s.step saneA saneB dex p there with none_ | ⟨old, sub⟩
  · refine .inl ?_
    unfold held
    rw [none_]
    rfl
  · refine .inr ⟨old, fun l m => ?_⟩
    unfold held at m ⊢
    obtain ⟨inside, market⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨sub l inside, market⟩

/-- A step that is no instruction of the program changes no position and no bankruptcy buffer. -/
theorem settles_by_others (dep : Deployment) (dex k : Pubkey) (a b : Chain) (other : Pubkey)
    (s : Step dep dex k a (.other other) b) (p : Pubkey) (there : PortfolioOf b dep.progId dex p) :
    PortfolioOf a dep.progId dex p ∧ held b p k = held a p k ∧
        (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer := by
  have ours : dep.progId ≠ Pubkey.zero := s.reached.2.1
  have quiet := Proofs.Never.quiet_other ours s.step
  have sane := (Proofs.Never.reached_sane Proofs.Never.opsStep s.reached).2 dex
  have owner := (quiet.records dex p (.inr (.inl there))).symm.trans there.1
  have data := quiet.data p owner there.1
  have header : portfolioAt b p = portfolioAt a p := by
    unfold portfolioAt
    rw [data]
  refine ⟨⟨owner, by rw [← data]; exact there.2.1, by rw [← data]; exact there.2.2.1, header ▸ there.2.2.2⟩, ?_, ?_⟩
  · unfold held sided positions
    rw [data]
  · have mOwner := (quiet.records dex k (.inl s.after)).symm.trans s.after.1
    have mData := quiet.data k mOwner s.after.1
    unfold marketAt
    rw [mData]

theorem g6_reached_after (dep : Deployment) (a b : Chain) (e : TxEntry)
    (reached : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  obtain ⟨entry, ne, c₀, history, fresh, old⟩ := reached
  exact ⟨entry, ne, c₀, _, fresh, path_append old (.entry step (.nil _))⟩

/-- Removing the emptied accounts leaves an account or takes its data. -/
theorem g6_emptied (c c' : Chain) (a : Pubkey) : (removeEmptied c c').acctOrEmpty a = c'.acctOrEmpty a ∨
    ((removeEmptied c c').acctOrEmpty a).data.size = 0 := by
  cases get : c'.accts a with
  | none => exact .inl (by simp only [Chain.acctOrEmpty, removeEmptied, get])
  | some x =>
    by_cases gone : x.lamports = 0 ∧ ¬ SameAcct (c'.acctOrEmpty a) (c.acctOrEmpty a)
    · have removed : (removeEmptied c c').accts a = none := by
        simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
      exact .inr (by simp only [Chain.acctOrEmpty, removed]; rfl)
    · have found : (removeEmptied c c').accts a = some x := by
        simp only [removeEmptied, get, gone, ↓reduceIte]
      exact .inl (by simp only [Chain.acctOrEmpty, found, get])

/-- A price update of another market changes neither a portfolio nor the market `k`. -/
theorem g6_other_price (dep : Deployment) (dex k : Pubkey) (a b : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall)
    (s : Step dep dex k a (.ours metas sg data calls) b)
    (op : byteArrayRead data 0 = IxOp.updateOracle) (unnamed : ∀ m ∈ metas, m.key ≠ k) :
    (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer ∧
    ∀ p, PortfolioOf b dep.progId dex p → PortfolioOf a dep.progId dex p ∧ held b p k = held a p k := by
  refine Proofs.Pays.of_call (Q := fun b => (marketAt b k).bankruptcyBuffer = (marketAt a k).bankruptcyBuffer ∧
      ∀ p, PortfolioOf b dep.progId dex p → PortfolioOf a dep.progId dex p ∧ held b p k = held a p k)
    Percolator.Core.itself s.reached.1 op s.step (fun d ok pid same ms _ => ?_)
  obtain ⟨st, post, mem, _, _, _, _, _, _, _, _, _, _, ran, _, _⟩ := d.ran_routed Cranks.routes_price ok
  have count := (CheckedDispatch.exactly_ok d.fits mem ran).1
  let call : Cranks.Price := { d with enough := Nat.le_of_eq count.symm }
  have done : call.ok := ok
  have lim := call_limits dep s.reached call same pid done
  obtain ⟨-, -, record, only⟩ := Cranks.price_effect call lim done
  have named : ∃ m ∈ metas, m.key = call.mkt.key := by
    rw [← ms]
    exact ⟨_, List.getElem_mem _, rfl⟩
  obtain ⟨m, inMetas, isKey⟩ := named
  have other : k ≠ call.mkt.key := fun e => unnamed m inMetas (isKey.trans e.symm)
  have kSame : d.committed.acctOrEmpty k = a.acctOrEmpty k := by
    rw [← same]
    exact only k (by simpa using other)
  refine ⟨by simp only [marketAt, kSame], fun p is => ?_⟩
  have notMkt : p ≠ call.mkt.key := by
    intro e
    have size : (d.committed.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat := is.2.1
    have after : (d.after.acctOrEmpty call.mkt.key).data.size = Rec.Market.size.toNat := record.2.2.1
    have either : (d.after.acctOrEmpty p).data.size = (d.committed.acctOrEmpty p).data.size ∨
        (d.after.acctOrEmpty p).data.size = 0 := by
      rw [d.after_eq ok]
      rcases g6_emptied d.c d.committed p with h | h
      · exact .inl (by rw [h])
      · exact .inr h
    rw [← e] at after
    rcases either with h | h
    · rw [after, size] at h
      exact absurd h (by decide)
    · rw [after] at h
      exact absurd h (by decide)
  have pSame : d.committed.acctOrEmpty p = a.acctOrEmpty p := by
    rw [← same]
    exact only p (by simpa using notMkt)
  refine ⟨?_, by simp only [held, sided, positions, pSame]⟩
  unfold PortfolioOf portfolioAt at is ⊢
  rwa [pSame] at is

end Percolator.Core.Proofs.LateKeeper
