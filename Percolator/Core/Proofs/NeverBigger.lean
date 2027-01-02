import Percolator.Core.Proofs.NeverBiggerRows
import Percolator.Core.Proofs.NeverBiggerTrades
import Percolator.Core.Proofs.HistoryOps

/-!
# What others do never makes your position bigger (`Headline.NeverBigger`)

One proof for each operation (`NeverBiggerOpStep`): the trades and the takeover in `NeverBiggerTrades.lean`, every other
row of the table in `NeverBiggerRows.lean`.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.NeverBigger

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

theorem neverBigger : Audit.Headline.NeverBigger := by
  intro dep dex p c c' metas sg all call is
  obtain ⟨entry, -, unsigned, data, calls, step, alone⟩ := call
  have row : NeverBiggerOpStep (byteArrayRead data 0) := by
    by_cases trade : byteArrayRead data 0 = IxOp.trade
    · exact trade ▸ trade_step
    by_cases matched : byteArrayRead data 0 = IxOp.tradeWithMatcher
    · exact matched ▸ matched_step
    by_cases takeover : byteArrayRead data 0 = IxOp.takeover
    · exact takeover ▸ takeover_step
    obtain ⟨bounds, ran⟩ := step.ran
    rw [entry] at ran
    have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
    exact others _ listed (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨trade, matched, takeover⟩)
  exact row dep dex p c c' metas sg data calls entry all unsigned alone rfl step is

/-- **On every chain that a history from the start reaches**, without the premise about the DEXes. -/
theorem neverBigger_reached (dep : Deployment) (dex p : Pubkey) (c c' : Chain) (metas : List TxAccMeta)
    (sg : List Pubkey) (data : ByteArray) (calls : List CpiCall) (reached : Reached Percolator.Core.program dep c)
    (unsigned : (portfolioAt c p).owner ∉ sg) (step : EntryStep dep c (.ours metas sg data calls) c')
    (alone : byteArrayRead data 0 = IxOp.tradeWithMatcher → (portfolioAt c p).matcherCtx = Pubkey.zero)
    (is : PortfolioOf c dep.progId dex p) : Smaller c c' p :=
  have all := (Never.reached_sane Never.opsStep reached).2
  neverBigger dep dex p c c' metas sg all ⟨reached.1, all dex, unsigned, data, calls, step, alone⟩ is

end Percolator.Core.Proofs.NeverBigger
