import Percolator.Core.Proofs.MillionthTakeover
import Percolator.Core.Proofs.SidedRows
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.TakeoverAttempts
import Percolator.Core.Proofs.TradeSignedAttempts
import Percolator.Core.Proofs.TradeWithMatcherAttempts

/-!
# A call by others costs a position at most a millionth of a contract (`Audit/Headline.lean`)

Every operation either leaves what is written of a position, its size and factor, or rewrites it from the size it had
(a trade, a takeover).
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Millionth

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Lock (one_per_market)

/-- The conclusion for one call. -/
def Costs (c c' : Chain) (p : Pubkey) : Prop := ∀ l ∈ sided c p, ∀ l' ∈ sided c' p, l'.market = l.market →
  l'.side = l.side → sideFactor l' (marketAt c' l'.market) = sideFactor l (marketAt c l.market) →
  fraction c l - 1 / (Audit.PARTS : Rat) ≤ fraction c' l'

def CostsOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → Costs c c' p

theorem costs_of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      Costs d.c d.committed p) :
    CostsOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Costs c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

/-- A position whose size and factor are still written as they were. -/
theorem costs_of_written {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (each : ∀ l ∈ sided a p, ∀ l' ∈ sided b p, l'.market = l.market → l'.qty = l.qty ∧ l'.factor = l.factor) :
    Costs a b p := by
  intro l here l' there market _ factor
  obtain ⟨mem, live⟩ := List.mem_filter.mp here
  have positive := ((sane.2.1 p is).2.2.2 l mem).2.2.2.2.2.1 (of_decide_eq_true live)
  exact fraction_rewritten (UInt64.lt_iff_toNat_lt.mp positive.1) factor (.inl (each l here l' there market))

theorem costs_of_subset {a b : Chain} {pid dex p : Pubkey} (sane : Sane a pid dex) (is : PortfolioOf a pid dex p)
    (held : ∀ l' ∈ sided b p, l' ∈ sided a p) : Costs a b p :=
  costs_of_written sane is fun l here l' there market => by
    rw [one_per_market sane is (List.mem_filter.mp here).1 (List.mem_filter.mp (held l' there)).1 market]
    exact ⟨rfl, rfl⟩

theorem costs_of_sub {op : UInt8} (sub : Lock.SubOpStep op) : CostsOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    costs_of_subset sane is (sub dep dex p c c' metas sg data calls entry sane byte step is)

theorem costs_of_same {op : UInt8} (same : Untouch.SameOpStep op) : CostsOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    costs_of_subset sane is (by
      unfold Audit.Headline.sided
      rw [(same dep dex p c c' metas sg data calls entry sane byte step is).1]
      exact fun _ m => m)

/-- A refresh or a partial close writes no size. -/
theorem portfolio_costs {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) : Costs r.c r.committed p := by
  refine costs_of_written sane is fun l here l' there market => ?_
  have mine := (List.mem_filter.mp here).1
  rcases Lock.portfolio_back r which ok dex p sane is (List.mem_filter.mp there).1 with held | ⟨-, l₀, -, member, n⟩
  · rw [one_per_market sane is mine held market]
    exact ⟨rfl, rfl⟩
  have before : l₀ = l := one_per_market sane is mine member (n.id.2.1.trans market)
  subst before
  rw [n.same]
  exact ⟨rfl, rfl⟩

theorem refresh_costs : CostsOpStep IxOp.refreshLeg :=
  costs_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio_costs r (.inl rfl) ok dex p sane is

theorem liquidate_costs : CostsOpStep IxOp.liquidate :=
  costs_of_handler Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio_costs r (.inr rfl) ok dex p sane is

/-- What a call that keeps to its own DEX leaves in every other. -/
private theorem elsewhere {run : Ptr → SolanaM Unit} {op : UInt8} {d : Attempt run op 0} (ok : d.ok)
    {home dex p : Pubkey} (others : OtherDexes.OthersStay d.c d.after d.pid home) (ne : dex ≠ home)
    (sane : Sane d.c d.pid dex) (is : PortfolioOf d.c d.pid dex p) : Costs d.c d.committed p := by
  have eq := others dex p ne (.inl (.inr (.inl is)))
  have same : d.committed.acctOrEmpty p = d.c.acctOrEmpty p := by
    refine (Pays.committed_after ok ?_).trans eq
    rw [eq, is.2.1]
    decide
  refine costs_of_subset sane is ?_
  unfold Audit.Headline.sided positions
  rw [same]
  exact fun _ m => m

theorem trades_costs {run : Ptr → SolanaM Unit} {op : UInt8}
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Trades d) (d : Attempt run op 0) (ok : d.ok)
    (dex p : Pubkey) (sane : Sane d.c d.pid dex) (is : PortfolioOf d.c d.pid dex p) : Costs d.c d.committed p := by
  obtain ⟨home, others, there⟩ := shows d ok
  by_cases here : dex = home
  rotate_left
  · exact elsewhere ok others here sane is
  subst here
  obtain ⟨t, matcher, same, isTrade⟩ := there sane
  subst same
  obtain ⟨-, done, -⟩ := isTrade.over ok
  exact fun l here l' there market side factor => trade_costs done sane is here there market side factor

theorem takes_costs {run : Ptr → SolanaM Unit} {op : UInt8}
    (shows : ∀ d : Attempt run op 0, d.ok → TradeAttempts.Takes d) (d : Attempt run op 0) (ok : d.ok)
    (dex p : Pubkey) (sane : Sane d.c d.pid dex) (is : PortfolioOf d.c d.pid dex p) : Costs d.c d.committed p := by
  obtain ⟨home, others, there⟩ := shows d ok
  by_cases here : dex = home
  rotate_left
  · exact elsewhere ok others here sane is
  subst here
  obtain ⟨h, same, isTakeover⟩ := there sane
  subst same
  obtain ⟨-, done, -⟩ := isTakeover.over ok
  exact fun l here l' there market side factor => takeover_costs done sane sane is here there market side factor

/-- A new row of the table makes this fail until it has its own. -/
theorem costsOpSteps : ∀ op ∈ Percolator.Core.rows.map Prod.fst, CostsOpStep op := by
  intro op listed
  obtain ⟨⟨_, run⟩, member, rfl⟩ := List.mem_map.mp listed
  simp only [Percolator.Core.rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, -⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals first
    | exact costs_of_same Untouch.initDex_same
    | exact costs_of_same Untouch.createMarket_same
    | exact costs_of_same Untouch.price_same
    | exact costs_of_same Untouch.newPfl_same
    | exact costs_of_same (Untouch.deposit_same .portfolio)
    | exact costs_of_sub Lock.withdraw_sub
    | exact costs_of_same (Untouch.deposit_same .crossMarginBuffer)
    | exact costs_of_same (Untouch.potPayout_same .crossMarginBuffer)
    | exact refresh_costs
    | exact costs_of_handler Percolator.Core.itself (trades_costs TradeSignedAttempts.trades)
    | exact liquidate_costs
    | exact costs_of_sub Lock.clear_sub
    | exact costs_of_same Untouch.windDown_same
    | exact costs_of_handler Percolator.Core.itself (takes_costs TakeoverAttempts.takes)
    | exact costs_of_same Untouch.resolve_same
    | exact costs_of_sub Lock.claim_sub
    | exact costs_of_sub Lock.closePortfolio_sub
    | exact costs_of_sub Lock.closeEmptied_sub
    | exact costs_of_same (Untouch.potPayout_same .reward)
    | exact costs_of_sub Lock.matcher_sub
    | exact costs_of_handler Percolator.Core.itself (trades_costs TradeWithMatcherAttempts.trades)
    | exact costs_of_same (Untouch.deposit_same .bankruptcyBuffer)
    | exact costs_of_same (Untouch.potPayout_same .bankruptcyBuffer)
    | exact costs_of_same Untouch.closeMarket_same

/-- **Headline.** -/
theorem costsAtMostAMillionth : CostsAtMostAMillionth := by
  intro dep dex p c c' metas sg data calls entry sane is _ step
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact costsOpSteps _ listed dep dex p c c' metas sg data calls entry sane rfl step is

end Percolator.Core.Proofs.Millionth

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Millionth."
