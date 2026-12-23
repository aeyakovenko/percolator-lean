import Percolator.Matchers.Audit.Matcher
import Percolator.Matchers.Audit.OracleAmmMatcher
import Percolator.Matchers.Audit.LimitBook

/-!
# Percolator.Matchers.Audit.MatchersAll

Audit bundle of the three companion matchers: the 8 universal promises and 8 concrete (`∃`) non-vacuity witnesses
of the two quote matchers (`Percolator.Matcher`, `Percolator.OracleAmmMatcher`), and the sentences of the Limit
order book (`Percolator.Matchers.Audit.LimitBook`). Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open Percolator.LimitBook.Audit in
/-- Every sentence of the Limit order book. -/
def LimitBookPromises : Prop :=
  OnlySixCalls ∧ AccountCounts ∧ OnlyIf ∧ Effects ∧ Works ∧ QuoteWorks ∧ QuoteGoodAnswer ∧ SomeQuote ∧
  LimitAndSize ∧ LinksAreMutual ∧ OwnerStays ∧ NeverGrows ∧ NeverBeyondSize ∧ MarketOrderPrice

/-- Master security bundle across all three companion matchers. -/
def MatchersAllPromises : Prop :=
  MatcherPromises ∧ LimitBookPromises ∧ OracleAmmPromises

end Percolator.Matchers.Audit
