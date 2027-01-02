import Percolator.Core.Proofs.SidedRows
import Percolator.Core.Proofs.UntouchedRows
import Percolator.Core.Proofs.Program

/-!
# Where a position comes from, in a call that is no trade and no takeover

Every position that a portfolio holds on a side afterwards was there before, in the same market, on the same side,
with the same quantity and factor. Only the DEX of the portfolio is taken to be sane, and anybody may sign.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Unsigned

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- Each position that `p` holds on a side in `c'` has its origin in `c`: same market, side, quantity and factor. -/
def FromBefore (c c' : Chain) (p : Pubkey) : Prop := ∀ l' ∈ sided c' p, ∃ l ∈ sided c p,
  l.market = l'.market ∧ l.side = l'.side ∧ l'.qty = l.qty ∧ l'.factor = l.factor

theorem of_sub {c c' : Chain} {p : Pubkey} (sub : ∀ l' ∈ sided c' p, l' ∈ sided c p) : FromBefore c c' p :=
  fun l' mem => ⟨l', sub l' mem, rfl, rfl, rfl, rfl⟩

def FromBeforeOpStep (op : UInt8) : Prop := ∀ (dep : Deployment) (dex p : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → PortfolioOf c dep.progId dex p → FromBefore c c' p

private theorem by_sub {op : UInt8} (sub : Lock.SubOpStep op) : FromBeforeOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    of_sub (sub dep dex p c c' metas sg data calls entry sane byte step is)

private theorem by_same {op : UInt8} (same : Untouch.SameOpStep op) : FromBeforeOpStep op :=
  fun dep dex p c c' metas sg data calls entry sane byte step is =>
    of_sub (Lock.sub_of_positions (same dep dex p c c' metas sg data calls entry sane byte step is).1)

/-- The refresh and Op 12 rewrite a position, but not its quantity or factor. -/
private theorem portfolio {op : UInt8} (r : PortfolioText.Call op) (which : r.isRefresh ∨ r.isClose) (ok : r.ok)
    (dex p : Pubkey) (sane : Sane r.c r.pid dex) (is : PortfolioOf r.c r.pid dex p) :
    FromBefore r.c r.committed p := fun l' mem => by
  obtain ⟨has, side⟩ := List.mem_filter.mp mem
  rcases Lock.portfolio_back r which ok dex p sane is has with held | ⟨-, l, -, member, now⟩
  · exact ⟨l', List.mem_filter.mpr ⟨held, side⟩, rfl, rfl, rfl, rfl⟩
  have market : l'.market = l.market := by rw [now.same]
  have sides : l'.side = l.side := by rw [now.same]
  have qty : l'.qty = l.qty := by rw [now.same]
  have factor : l'.factor = l.factor := by rw [now.same]
  exact ⟨l, List.mem_filter.mpr ⟨member, sides ▸ side⟩, market.symm, sides.symm, qty, factor⟩

private theorem of_portfolio {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex p, Sane d.c d.pid dex → PortfolioOf d.c d.pid dex p →
      FromBefore d.c d.committed p) : FromBeforeOpStep op := by
  intro dep dex p c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => FromBefore c b p) entry byte step (fun d ok pid same _ _ => ?_)
  have := each d ok dex p (by rw [pid, same]; exact sane) (by rw [pid, same]; exact is)
  rwa [same] at this

private theorem refresh : FromBeforeOpStep IxOp.refreshLeg :=
  of_portfolio Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.refreshLeg := { d with enough := Proofs.PortfolioRan.refresh_count ok }
    exact portfolio r (.inl rfl) ok dex p sane is

private theorem liquidate : FromBeforeOpStep IxOp.liquidate :=
  of_portfolio Percolator.Core.itself fun d ok dex p sane is => by
    let r : PortfolioText.Call IxOp.liquidate := { d with enough := Proofs.PortfolioRan.close_count ok }
    exact portfolio r (.inr rfl) ok dex p sane is

private theorem rows : ∀ byte ∈ Percolator.Core.rows.map Prod.fst,
    byte ∉ [IxOp.trade, IxOp.tradeWithMatcher, IxOp.takeover] → FromBeforeOpStep byte := by
  intro byte listed op
  simp only [Percolator.Core.rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact by_same Untouch.initDex_same
    | exact by_same Untouch.createMarket_same
    | exact by_same Untouch.price_same
    | exact by_same Untouch.newPfl_same
    | exact by_same (Untouch.deposit_same .portfolio)
    | exact by_same (Untouch.deposit_same .crossMarginBuffer)
    | exact by_same (Untouch.deposit_same .bankruptcyBuffer)
    | exact by_sub Lock.withdraw_sub
    | exact by_same (Untouch.potPayout_same .crossMarginBuffer)
    | exact by_same (Untouch.potPayout_same .reward)
    | exact by_same (Untouch.potPayout_same .bankruptcyBuffer)
    | exact refresh
    | exact liquidate
    | exact by_sub Lock.clear_sub
    | exact by_same Untouch.windDown_same
    | exact by_same Untouch.resolve_same
    | exact by_sub Lock.claim_sub
    | exact by_sub Lock.closePortfolio_sub
    | exact by_sub Lock.closeEmptied_sub
    | exact by_sub Lock.matcher_sub
    | exact by_same Untouch.closeMarket_same
    | exact absurd (by simp only [List.mem_cons, true_or, or_true]) op

/-- **A call that is no trade and no takeover** writes no new quantity or factor into a position of `p` that is on a
side afterwards. -/
theorem origin (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (data : ByteArray) (calls : List CpiCall) (entry : dep.entrypoint = Percolator.Core.program)
    (sane : Sane c dep.progId dex) (is : PortfolioOf c dep.progId dex p)
    (step : EntryStep dep c (.ours metas sg data calls) c')
    (trade : byteArrayRead data 0 ≠ IxOp.trade) (matched : byteArrayRead data 0 ≠ IxOp.tradeWithMatcher)
    (takeover : byteArrayRead data 0 ≠ IxOp.takeover) : FromBefore c c' p := by
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  have row := rows _ listed (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨trade, matched, takeover⟩)
  exact row dep dex p c c' metas sg data calls entry sane rfl step is

end Percolator.Core.Proofs.Unsigned
