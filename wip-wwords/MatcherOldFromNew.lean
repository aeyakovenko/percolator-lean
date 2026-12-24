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
MatcherUpdateAuthAndImmutableAllowlist: `V.matcher_config_requires_authority`, and `update_apart` (context is not
  the owner's account).
LimitBookPromises: replaced by decision: fills by CPI became quotes (`FillWorks` -> `QuoteWorks`, `SomeFill` ->
  `SomeQuote`, `QuoteGoodAnswer` added). The other sentences have the same names and wording, with `Quoting` for `Fill`,
  and are in today's bundle: `limitBook_kept`. Words under them did change: `CanAnswer` (reduce-only means "closes a
  position"; "not in ramp" is now "old price or cut"; the band always applies) and `CallerIs` (instruction data of
  length at least 1, was 20). Which order answers a row changed by decision (`Answer`).
MatchersAllPromises: today's bundle of the same name, `Proofs.matchers_all_complete`.
The old examples (NV): `V.init_nv`, `V.update_nv`, `V.quote_nv`, `V.rejects_nv`.
`V.matcher_config_requires_authority` leaves out that context and owner differ (`update_apart`) and that the context stays
the program's (`Update`'s `OnlyDataChanges`).
-/

set_option autoImplicit false

namespace MatcherOldFromNew

open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook.Audit
open Percolator.Matchers.Proofs

#check @Percolator.Verify.PromisePropAmm.init_nv
#check @Percolator.Verify.PromisePropAmm.update_nv
#check @Percolator.Verify.PromisePropAmm.quote_nv
#check @Percolator.Verify.PromisePropAmm.rejects_nv

theorem update_apart (exactly : Percolator.PropAmm.Audit.UpdateExactlyWhenAllowed) (d : Percolator.PropAmm.Audit.Update)
    (ok : d.ok) : d.context.key ≠ d.owner.key := by
  obtain ⟨count, distinct, -⟩ := (exactly.2 d).1 ok
  obtain ⟨x, y, is⟩ := Percolator.Verify.PromisePropAmm.two_of count
  intro same
  have first : d.context.key = x.key := by
    obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
    subst is; rfl
  have second : d.owner.key = y.key := by
    obtain ⟨c, pid, sg, ix, metas, cpi, linked, returns, enough, fits, opcode, policy, unlinked⟩ := d
    subst is; rfl
  unfold Attempt.Distinct at distinct
  rw [is] at distinct
  rw [first, second] at same
  simp [same] at distinct

/-- The sentences of the order book that the old page had and that did not change. -/
theorem limitBook_kept :
    OnlySixCalls ∧ AccountCounts ∧ OnlyIf ∧ Effects ∧ Works ∧ LimitAndSize ∧ LinksAreMutual ∧ OwnerStays ∧
    NeverGrows ∧ NeverBeyondSize ∧ MarketOrderPrice := by
  obtain ⟨six, counts, only, effects, works, _, _, _, limit, links, owner, grows, beyond, price⟩ := limitBook_complete
  exact ⟨six, counts, only, effects, works, limit, links, owner, grows, beyond, price⟩

end MatcherOldFromNew
