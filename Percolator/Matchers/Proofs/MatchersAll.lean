import LeanSVM.Verify.Hygiene
import Percolator.Matchers.Audit.MatchersAll
import Percolator.Matchers.Proofs.Matcher
import Percolator.Matchers.Proofs.OracleAmmMatcher
import Percolator.Matchers.Proofs.MatcherCalleeContract
import Percolator.Matchers.Proofs.LimitPromises
import Percolator.Matchers.Proofs.LimitHistory
import Percolator.Matchers.Proofs.LimitSentences
import Percolator.Matchers.Proofs.LimitOwner
import Percolator.Matchers.Proofs.LimitLinks
import Percolator.Matchers.Proofs.LimitExample

/-!
# Percolator.Matchers.Proofs.MatchersAll

Master proof bundle closing the 8 universal security promises and the 8 concrete
outer-existential (`∃`) non-vacuity witnesses (`*NV`) of the two quote matchers, and the sentences of the Limit
order book:
- `Percolator.Matcher` (4 universal + 4 `*NV`)
- `Percolator.OracleAmmMatcher` (4 universal + 4 `*NV`)

Runs `LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."` and verifies zero
transitive imports of `Percolator.Core.*` / `PercolatorCore.*`.
-/
namespace Percolator.Matchers.Proofs

open Percolator.Matchers.Audit

open Percolator.LimitBook.Proofs in
/-- The sentences of the Limit order book. -/
theorem limitBook_complete : LimitBookPromises :=
  ⟨onlySixCalls, accountCounts, onlyIf, effects, works, quoteWorks, quoteGoodAnswer, Example.someQuote, limitAndSize,
    linksAreMutual, ownerStays, neverGrows, neverBeyondSize, marketOrderPrice⟩

/-- Master closure theorem proving the 8 universal promises + 8 `*NV` witnesses. -/
theorem matchers_all_complete : MatchersAllPromises :=
  ⟨matcher_complete, limitBook_complete, oracleAmm_complete⟩

-- Listed: statements whose witnesses are fixed in ways the check cannot follow (lean-svm#223).
-- `limitBook_complete`: `answers`, `s'` are fixed by `Answers`, a recursion over the rows; `slot` by `∀ j < d.count`
--   in `Attributes`.
-- `matchers_all_complete`: the same three binders, through `LimitBookPromises` inside the bundle.
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."
  (reviewed := [`Percolator.Matchers.Proofs.limitBook_complete, `Percolator.Matchers.Proofs.matchers_all_complete])

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let bad := env.header.moduleNames.filter fun n =>
    let s := n.toString
    s.startsWith "Percolator.Core" || s.startsWith "PercolatorCore"
  if !bad.isEmpty then
    throwError "Core import leak detected: {bad}"
  IO.println "[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported."

end Percolator.Matchers.Proofs
