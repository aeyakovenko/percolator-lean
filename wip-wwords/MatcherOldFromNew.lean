import Percolator.Matchers.Proofs.MatchersAll
import Percolator.Verify.PromisePropAmm

/-!
Not part of the tree (`lake env lean wip-wwords/MatcherOldFromNew.lean`). The old page statements about the matchers
(`Matcher`, `MatchersAll`, `PropAmmInit` on main), about today's programs, derived from the new sentences. The old
program `Percolator.Matcher` is gone, so the old forms themselves cannot be stated. In the tree,
`Percolator.Verify.PromisePropAmm` already derives what they said from the new sentences (`V.` below).

MatcherInitPinsAuthorityAndFrame: replaced by decision (PropAMM rewritten): `V.matcher_init_pins_authorities`. New form: 92 bytes; markets
  in eight places, those past the count are zero.
InitPromises (PropAmmInit.created): replaced by decision: `V.matcher_init_pins_authorities`.
MatcherQuoteBoundsReturnAndFrame: replaced by decision (new request and price rule): `V.matcher_match_return_header_and_bounds`. The old
  per-leg price rule `PropQuoteLegBound` is now `P.Quote.price`, with a half-spread discount for asks on both sides.
MatcherRejectsBadAuthOrPausedOrUnknown: `V.rejects` (with `V.refused_unchanged`).
MatcherUpdateAuthAndImmutableAllowlist: `V.matcher_config_requires_authority`.
LimitBookPromises: replaced by decision: fills by CPI became quotes (`FillWorks` -> `QuoteWorks`, `SomeFill` ->
  `SomeQuote`, `QuoteGoodAnswer` added). The other sentences have the same text, with `Quoting` for `Fill`, and are in
  today's bundle: `limitBook_kept`. Which order answers a row changed by decision (`Answer`).
MatchersAllPromises: today's bundle of the same name, `Proofs.matchers_all_complete`.
-/

set_option autoImplicit false

namespace MatcherOldFromNew

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook.Audit
open Percolator.Matchers.Proofs

#check @Percolator.Verify.PromisePropAmm.matcher_init_pins_authorities
#check @Percolator.Verify.PromisePropAmm.matcher_match_return_header_and_bounds
#check @Percolator.Verify.PromisePropAmm.matcher_config_requires_authority
#check @Percolator.Verify.PromisePropAmm.rejects
#check @Percolator.Verify.PromisePropAmm.refused_unchanged
#check @matchers_all_complete

/-- The sentences of the order book that the old page had and that did not change. -/
theorem limitBook_kept :
    OnlySixCalls ∧ AccountCounts ∧ OnlyIf ∧ Effects ∧ Works ∧ LimitAndSize ∧ LinksAreMutual ∧ OwnerStays ∧
    NeverGrows ∧ NeverBeyondSize ∧ MarketOrderPrice := by
  obtain ⟨six, counts, only, effects, works, _, _, _, limit, links, owner, grows, beyond, price⟩ := limitBook_complete
  exact ⟨six, counts, only, effects, works, limit, links, owner, grows, beyond, price⟩

end MatcherOldFromNew
