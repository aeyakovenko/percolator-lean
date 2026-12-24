import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23

/-!
The old promises about the two trades (`PromiseCoreWaveHandlersTradeCore`, `PromiseCoreWaveHandlersTradeMatcher`),
derived from `OnlyIf` and `WhatItDoes` of the two new pages alone.

Old theorem: what derives it here.
- `trade_auth_spec`: `signedByBoth`
- `trade_both`: `tradeKeeps`
- `tradeWithMatcher_auth_spec`: `matcherConsent`. Weaker: that the matcher is executable is not said (the call to it
  fails on the chain otherwise)
- `tradeWithMatcher_both`: `matcherKeeps`
- helper: `invokeMatcher_owner_kept`, `cpi_not_spl`, `matcherCtxZeroAtExit_default` (steps of the two above; no page
  names them), and the other theorems of the two files

Assumed here and not in the old theorems: the DEX is sane before the call and the program is not a token program
(`Happened`).
-/
set_option autoImplicit false

namespace OldTrade
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-- What the old `_both` statements said about any trade, from its sentences: the DEX stays in order, no token account
pays, the money stays covered, and nothing but money, margins and the traded positions changes. -/
theorem keeps {d : Deal} {written : List Pubkey} (all : Sentences d written) :
    Sane d.after d.pid d.dex ∧
    (∀ dex vault, tokens d.before vault ≤ tokens d.after vault ∧ (tokens d.after vault = tokens d.before vault →
      MoneyBooked d.pid dex vault (d.a :: d.b :: d.fills.map (·.market)) d.before d.after)) ∧
    NothingElseChanges d written := by
  obtain ⟨-, -, -, -, -, -, -, -, money, -, -, nothing, -⟩ := all
  exact ⟨nothing.2.1, money, nothing⟩

section Signed
open Percolator.Core.Audit.TradeOp11

/-- Old Op 11: two different portfolios of this program, each with its owner, and both owners sign. -/
theorem signedByBoth (onlyIf : OnlyIf) (t : Call) (h : t.Happened) :
    t.buyer.key ≠ t.seller.key ∧ PortfolioOf t.c t.pid t.dex.key t.buyer.key ∧
    PortfolioOf t.c t.pid t.dex.key t.seller.key ∧ t.buyer.before.owner = t.buyerOwner.key ∧ t.buyerOwner.key ∈ t.sg ∧
    t.seller.before.owner = t.sellerOwner.key ∧ t.sellerOwner.key ∈ t.sg := by
  obtain ⟨⟨two, -, -, -, -, -, -, -, buyer, seller, signedB, ownerB, signedS, ownerS, -⟩, -⟩ := onlyIf t h
  exact ⟨two, buyer, seller, ownerB, signedB, ownerS, signedS⟩

theorem tradeKeeps (does : WhatItDoes) (t : Call) (h : t.Happened) :
    Sane t.after t.pid t.dex.key ∧
    (∀ dex vault, tokens t.c vault ≤ tokens t.after vault ∧ (tokens t.after vault = tokens t.c vault →
      MoneyBooked t.pid dex vault (t.buyer.key :: t.seller.key :: t.fills.map (·.market)) t.c t.after)) ∧
    NothingElseChanges t.deal [] :=
  keeps (does t h).1

end Signed

section Matcher
open Percolator.Core.Audit.TradeOp23

/-- Old Op 23: the taker's owner signs, the maker's portfolio names the matcher account, and that account belongs to
the program that is asked, which is not this one. -/
theorem matcherConsent (onlyIf : OnlyIf) (t : Call) (h : t.Happened) :
    t.takerOwner.key ∈ t.sg ∧ PortfolioOf t.c t.pid t.dex.key t.taker.key ∧
    t.taker.before.owner = t.takerOwner.key ∧ PortfolioOf t.c t.pid t.dex.key t.maker.key ∧
    t.maker.before.matcherCtx = t.ctx.key ∧ t.ctx.key ≠ Pubkey.zero ∧ t.matcher.key ≠ t.pid ∧
    t.ctx.old.owner = t.matcher.key := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, taker, maker, signed, owner, -, named, nonzero, owned, -, -, other, -⟩, -⟩ :=
    onlyIf t h
  exact ⟨signed, taker, owner, maker, named, nonzero, other, owned⟩

theorem matcherKeeps (does : WhatItDoes) (t : Call) (h : t.Happened) :
    Sane t.after t.pid t.dex.key ∧
    (∀ dex vault, tokens t.c vault ≤ tokens t.after vault ∧ (tokens t.after vault = tokens t.c vault →
      MoneyBooked t.pid dex vault (t.taker.key :: t.maker.key :: t.fills.map (·.market)) t.c t.after)) ∧
    NothingElseChanges t.deal [t.ctx.key] :=
  keeps (does t h).1

end Matcher
end OldTrade
#print axioms OldTrade.signedByBoth
#print axioms OldTrade.tradeKeeps
#print axioms OldTrade.matcherConsent
#print axioms OldTrade.matcherKeeps
