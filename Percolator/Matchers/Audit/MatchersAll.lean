import Percolator.Matchers.Audit.Matcher
import Percolator.Matchers.Audit.LimitBook

/-!
# Percolator.Matchers.Audit.MatchersAll

Audit bundle of the two companion matchers: the 4 universal promises and 4 concrete (`∃`) non-vacuity witnesses
of the quote matcher (`Percolator.Matcher`), and the sentences of the Limit
order book (`Percolator.Matchers.Audit.LimitBook`). Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open Percolator.LimitBook.Audit in
/-- Every sentence of the Limit order book. -/
def LimitBookPromises : Prop :=
  OnlySixCalls ∧ AccountCounts ∧ OnlyIf ∧ Effects ∧ Works ∧ FillWorks ∧ SomeFill ∧ LimitAndSize ∧
  LinksAreMutual ∧ OwnerStays ∧ NeverGrows ∧ NeverBeyondSize ∧ MarketOrderPrice

/-- Master security bundle across both companion matchers. -/
def MatchersAllPromises : Prop :=
  MatcherPromises ∧ LimitBookPromises

end Percolator.Matchers.Audit
