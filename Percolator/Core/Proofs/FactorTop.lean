import Percolator.Core.Proofs.LateKeeperStays
import Percolator.Core.Proofs.SidedRows

/-! # No position is written at a factor above one

A position's `factor` is written when it is traded or taken over, and is then the factor of its side, which is never
above `FACTOR_ONE`. Every other instruction leaves it. So on a chain that the program can reach no factor is above
one. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.FactorTop
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never (path_append)

def Top (c : Chain) (pid : Pubkey) : Prop := ∀ dex p, PortfolioOf c pid dex p → ∀ l ∈ positions c p,
  l.side ≠ SIDE_FLAT → l.factor.toNat ≤ Audit.FACTOR_ONE

theorem side_top {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex) (market : MarketOf c pid dex k)
    (l : Rec.Leg) : (sideFactor l (marketAt c k)).toNat ≤ Audit.FACTOR_ONE := by
  have limits := (sane.2.2.1 k market).1
  unfold sideFactor
  split
  · exact limits.2.2.2.1
  · exact limits.2.2.2.2.1

/-- One call: every open position of `p` afterwards has a factor at most one, if every one before had. -/
def Keeps (pid dex p : Pubkey) (a b : Chain) : Prop := PortfolioOf b pid dex p →
  PortfolioOf a pid dex p ∧ ∀ l ∈ positions b p, l.side ≠ SIDE_FLAT →
    l ∈ positions a p ∨ (∃ l₀ ∈ positions a p, l.factor = l₀.factor ∧ l₀.side ≠ SIDE_FLAT) ∨
      l.factor.toNat ≤ Audit.FACTOR_ONE

theorem keeps_same {pid dex p : Pubkey} {a b : Chain} (same : b.acctOrEmpty p = a.acctOrEmpty p) :
    Keeps pid dex p a b := fun is => by
  refine ⟨?_, fun l mem _ => .inl ?_⟩
  · unfold PortfolioOf portfolioAt at is ⊢
    rwa [same] at is
  · unfold positions at mem ⊢
    rwa [same] at mem

theorem trades_keep {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Trades d) (sane : ∀ x, Sane d.c d.pid x) (dex p : Pubkey) :
    Keeps d.pid dex p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨t, matcher, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = t.dex
  rotate_left
  · intro isP
    exact keeps_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid t.dex p := (TradeDone.kinds_after done p).2.1.mp isP
  refine ⟨was, fun l has open_ => ?_⟩
  by_cases one : p = t.a ∨ p = t.b
  rotate_left
  · have same : positions d.committed p = positions d.c p :=
      (TradeDone.untouched done was (fun e => one (.inl e)) fun e => one (.inr e)).1
    exact .inl (same ▸ has)
  by_cases traded : l.market ∈ t.fills.map (·.market)
  rotate_left
  · have inLegs : l ∈ TradeText.legsIn d.committed p l.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    have kept : TradeText.legsIn d.committed p l.market = TradeText.legsIn d.c p l.market :=
      (TradeDone.trader done (by simpa [TradeAttempts.dealOf] using one)).2.2 l.market traded
    rw [kept] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  obtain ⟨f, mem, at_⟩ := List.mem_map.mp traded
  have factor := NoRug.trade_factor done (sane _) (by simpa [TradeAttempts.dealOf] using one) mem has at_.symm open_
  have market := (done.markets f mem).1
  refine .inr (.inr ?_)
  rw [factor]
  exact side_top (sane t.dex) market l

theorem takes_keep {op : UInt8} {run : Ptr → SolanaM Unit} (d : Attempt run op 0) (ok : d.ok)
    (shows : TradeAttempts.Takes d) (sane : ∀ x, Sane d.c d.pid x) (after : ∀ x, Sane d.committed d.pid x)
    (dex p : Pubkey) : Keeps d.pid dex p d.c d.committed := by
  obtain ⟨home, others, there⟩ := shows
  obtain ⟨h, rfl, is⟩ := there (sane home)
  obtain ⟨still, done, -⟩ := is.over ok
  by_cases here : dex = h.dex
  rotate_left
  · intro isP
    exact keeps_same (by rw [← still.1]; exact others dex p here (.inr (.inr (.inl (still.1 ▸ isP))))) isP
  subst here
  intro isP
  have was : PortfolioOf d.c d.pid h.dex p := (TakeoverDone.kinds_after done (sane _) p).2.1.mp isP
  refine ⟨was, fun l has open_ => ?_⟩
  by_cases one : p = h.loser ∨ p = h.taker
  rotate_left
  · have notM : p ≠ h.market := fun e => by
      have m := done.records.2.2
      have size : Rec.Portfolio.accountSize.toNat = Rec.Market.size.toNat := was.2.1.symm.trans (e ▸ m.2.1)
      exact absurd size (by decide)
    have same : d.committed.acctOrEmpty p = d.c.acctOrEmpty p :=
      TakeoverDone.stranger done (fun e => one (.inl e)) (fun e => one (.inr e)) notM
    refine .inl ?_
    unfold positions at has ⊢
    rwa [same] at has
  by_cases traded : l.market = h.market
  rotate_left
  · obtain ⟨-, -, others', -, -, -⟩ := TakeoverDone.party done one
    have inLegs : l ∈ TradeText.legsIn d.committed p l.market := List.mem_filter.mpr ⟨has, decide_eq_true rfl⟩
    have kept : TradeText.legsIn d.committed p l.market = TradeText.legsIn d.c p l.market := others' l.market traded
    rw [kept] at inLegs
    exact .inl (List.mem_filter.mp inLegs).1
  refine .inr (.inr ?_)
  rw [NoRug.takeover_factor done (sane _) one has traded open_]
  exact side_top (after h.dex) ((TakeoverDone.kinds_after done (sane _) h.market).1.mpr done.records.2.2) l

theorem portfolio_keeps {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (h : r.Happened)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) : Keeps r.pid dex p r.c r.committed := fun isP => by
  have was := (LateKeeper.g3_portfolios r which h dex p isP).1
  refine ⟨was, fun l has open_ => ?_⟩
  rcases Lock.portfolio_back r which h.1 dex p sane was has with held | ⟨-, l₀, -, member, now⟩
  · exact .inl held
  have factor : l.factor = l₀.factor := by rw [now.same]
  have side : l.side = l₀.side := by rw [now.same]
  exact .inr (.inl ⟨l₀, member, factor, side ▸ open_⟩)

/-- One call of the program keeps it. -/
theorem call_top (dep : Deployment) (a b : Chain) (metas : List TxAccMeta) (sg : List Pubkey) (data : ByteArray)
    (calls : List CpiCall) (reached : Reached Percolator.Core.program dep a)
    (step : EntryStep dep a (.ours metas sg data calls) b) (top : Top a dep.progId) : Top b dep.progId := by
  have entry : dep.entrypoint = Percolator.Core.program := reached.1
  have saneA := (Never.reached_sane Never.opsStep reached).2
  have saneB := (Never.reached_sane Never.opsStep (LateKeeper.g6_reached_after dep a b _ reached step)).2
  intro dex p isB l has open_
  have keeps : Keeps dep.progId dex p a b → l.factor.toNat ≤ Audit.FACTOR_ONE := fun keeps => by
    obtain ⟨was, each⟩ := keeps isB
    rcases each l has open_ with held | ⟨l₀, member, same, open₀⟩ | small
    · exact top dex p was l held open_
    · rw [same]
      exact top dex p was l₀ member open₀
    · exact small
  have each : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
      byteArrayRead data 0 = op →
      (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → (∀ x, Sane d.committed d.pid x) →
        Keeps d.pid dex p d.c d.committed) → Keeps dep.progId dex p a b :=
    fun op run routed byte goal => Pays.of_call routed (Q := fun b' => b' = b → Keeps dep.progId dex p a b') entry
      byte step (fun d ok pid same _ _ now => by
        have := goal d ok (fun x => by rw [pid, same]; exact saneA x) (fun x => by rw [pid, now]; exact saneB x)
        rwa [pid, same] at this) rfl
  by_cases trade : byteArrayRead data 0 = IxOp.trade
  · exact keeps (each _ _ Percolator.Core.itself trade fun d ok h _ =>
      trades_keep d ok (TradeSignedAttempts.trades d ok) h dex p)
  by_cases matched : byteArrayRead data 0 = IxOp.tradeWithMatcher
  · exact keeps (each _ _ Percolator.Core.itself matched fun d ok h _ =>
      trades_keep d ok (TradeWithMatcherAttempts.trades d ok) h dex p)
  by_cases takeover : byteArrayRead data 0 = IxOp.takeover
  · exact keeps (each _ _ Percolator.Core.itself takeover fun d ok h h' =>
      takes_keep d ok (TakeoverAttempts.takes d ok) h h' dex p)
  have portfolios : ∀ (op : UInt8) (run : Ptr → SolanaM Unit), Attempt.Routes Percolator.Core.program op run →
      byteArrayRead data 0 = op → (op = IxOp.refreshLeg ∨ op = IxOp.liquidate) →
      (∀ d : Attempt run op 0, d.ok → (∀ x, Sane d.c d.pid x) → Keeps d.pid dex p d.c d.committed) →
      l.factor.toNat ≤ Audit.FACTOR_ONE :=
    fun op run routed byte _ goal => keeps (each op run routed byte fun d ok h _ => goal d ok h)
  by_cases refresh : byteArrayRead data 0 = IxOp.refreshLeg
  · refine portfolios _ _ Percolator.Core.itself refresh (.inl rfl) fun d ok h => ?_
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_keeps r (.inl rfl) ⟨ok, h _⟩ dex p (h dex)
  by_cases close : byteArrayRead data 0 = IxOp.liquidate
  · refine portfolios _ _ Percolator.Core.itself close (.inr rfl) fun d ok h => ?_
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_keeps r (.inr rfl) ⟨ok, h _⟩ dex p (h dex)
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have row := LateKeeper.g5_rows _ listed (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨refresh, close, trade, matched, takeover⟩)
  have inSided : l ∈ sided b p := List.mem_filter.mpr ⟨has, decide_eq_true open_⟩
  rcases row dep a b metas sg data calls entry rfl step saneA saneB dex p isB with none_ | ⟨was, sub⟩
  · rw [none_] at inSided
    exact absurd inSided List.not_mem_nil
  exact top dex p was l (List.mem_filter.mp (sub l inSided)).1 open_

theorem reached_top (dep : Deployment) (c : Chain) (reached : Reached Percolator.Core.program dep c) :
    Top c dep.progId := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have done := Never.along Never.opsStep (Inv := fun z => Top z dep.progId) path start
    (Never.reached_numbered Never.opsStep start) (fun _ p is => absurd is.1 (fresh.unowned p)) (by
      intro a b reachedA _ _ how top
      rcases how with quiet | ⟨metas, sg, data, calls, -, one⟩
      · intro dex p isB l has open_
        have owner : (a.acctOrEmpty p).owner = dep.progId :=
          (quiet.records dex p (.inr (.inl isB))).symm.trans isB.1
        have same := quiet.data p owner isB.1
        have was : PortfolioOf a dep.progId dex p := by
          unfold PortfolioOf portfolioAt at isB ⊢
          rw [same] at isB
          exact ⟨owner, isB.2⟩
        refine top dex p was l ?_ open_
        unfold positions at has ⊢
        rwa [same] at has
      · exact call_top dep a b metas sg data calls reachedA one top)
  exact done.2

end Percolator.Core.Proofs.FactorTop
