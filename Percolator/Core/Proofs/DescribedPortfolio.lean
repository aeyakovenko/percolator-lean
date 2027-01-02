import Percolator.Core.Proofs.DescribedRan
import Percolator.Core.Proofs.Cranks
import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Proofs.CloseEmptied
import Percolator.Core.Proofs.ClearPosition
import Percolator.Core.Proofs.PortfolioRan
import Percolator.Core.Proofs.TradeSigned
import Percolator.Core.Proofs.TradeWithMatcher
import Percolator.Core.Proofs.TakeoverDirect

/-!
# The accounts of the calls on a portfolio and its positions
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Described

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Program

theorem newPortfolio (d : Attempt program IxOp.initPortfolio 0) (ok : d.ok) :
    Percolator.Core.Impl.NewPortfolio.Init.count ≤ d.metas.length :=
  of_exactly Cranks.routes_init d ok

theorem matcher (d : Attempt program IxOp.setPortfolioMatcher 0) (ok : d.ok) :
    Percolator.Core.Impl.SetMatcher.SetMatcher.count ≤ d.metas.length :=
  of_exactly OwnerOps.routes_matcher d ok

theorem closePortfolio (d : Attempt program IxOp.closeAccount 0) (ok : d.ok) :
    Percolator.Core.Impl.ClosePortfolio.ClosePortfolio.count ≤ d.metas.length :=
  of_exactly OwnerOps.routes_portfolio d ok

theorem closeEmptied (d : Attempt program IxOp.closeEmptied 0) (ok : d.ok) :
    Percolator.Core.Impl.ClosePortfolio.CloseEmptied.count ≤ d.metas.length :=
  of_exactly CloseEmptiedText.routes d ok

theorem trade (d : Attempt program IxOp.trade 0) (ok : d.ok) :
    TradeOp11.Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, ran⟩ := d.ran_routed Percolator.Core.routes_trade ok
  exact (Percolator.Core.Impl.Trade.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler
    d.fits (by decide) ⟨st, post, rfl, ran⟩).1

theorem tradeWithMatcher (d : Attempt program IxOp.tradeWithMatcher 0) (ok : d.ok) :
    TradeOp23.Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, ran⟩ := d.ran_routed Percolator.Core.routes_tradeWithMatcher ok
  exact (Percolator.Core.Impl.TradeWithMatcher.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler
    d.fits (by decide) ⟨st, post, rfl, ran⟩).1

theorem takeover (d : Attempt program IxOp.takeover 0) (ok : d.ok) :
    TakeoverText.Accounts.count ≤ d.metas.length := by
  obtain ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_,
    made⟩ := d.ran_routed Percolator.Core.routes_takeover ok
  exact (Percolator.Core.Impl.TakeoverProgram.ran d.c d.committed d.metas d.sg d.ix d.pid d.calls st.cpiHandler
    d.fits (by decide) ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy,
      unlinked, run, done_, made⟩).1

theorem clearDeadLeg (d : Attempt program IxOp.clearDeadLeg 0) (ok : d.ok) :
    Percolator.Core.Impl.ClearPosition.Clear.count ≤ d.metas.length :=
  Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm

theorem refresh (d : Attempt program IxOp.refreshLeg 0) (ok : d.ok) :
    PortfolioText.Accounts.count ≤ d.metas.length :=
  Proofs.PortfolioRan.refresh_count ok

theorem liquidate (d : Attempt program IxOp.liquidate 0) (ok : d.ok) :
    PortfolioText.Accounts.count ≤ d.metas.length :=
  Proofs.PortfolioRan.close_count ok

end Percolator.Core.Proofs.Described

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Described."
