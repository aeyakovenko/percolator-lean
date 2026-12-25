import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.TradeOp23
import Percolator.Matchers.Audit.PropAmm

/-!
# You provide liquidity with the PropAMM: what can it cost you?

Your portfolio in Core names a PropAMM context (Op 22). From then on anybody can trade against you without your
signature, in a trade with a matcher (Op 23). In every other call you are as safe as everybody (`Headline`, 1a and 2a).

All three sentences are about every successful Op 23 in a sane DEX in which you are the maker, and in which the matcher of
your account is the PropAMM: every call to it that succeeds runs one instruction of that program (`Deployed`).
An example of a trade that meets all of this: `Core/Proofs/MakerIsSafeExample`.

What a fill COSTS you: the difference of its price to the mark, plus your fee on what you open or take over.

1. Every price is the mark or better for you, no price is old, no fill is larger than your context's limit, and a fill
   costs you at most the market's trading fee.
2. Every price is also the real price or better for you: the price that was noted in this slot from the market's
   adapter (`PropAmm`, `Note`).
3. If your half-spread is at least twice that fee, a fill costs you nothing but rounding.

WARNING: the limit holds for each fill, not in all. A taker can trade again, in the same transaction too, as long as
margins and the market allow. The price impact is per fill too, so splitting an order pays less of it.
WARNING: the real price is what your adapters' feeds published, and it can be as old as your context's age limit.
Whoever trades picks among the publications of that age. A noted price holds for the rest of its slot, and two
different ones can be noted in one slot, one after the other. So if the price moves by more than two half-spreads
within the age limit, somebody can buy at one and sell at the other. Choose a short age limit.
WARNING: while the mark is too far from the real price for any quote to fit the band, or your adapter has no price,
this matcher refuses. You cannot get out through it there.
WARNING: the fee is on what you open or take over. With a half-spread under twice the fee you can lose the difference:
a taker who trades on both sides at once halves it.
WARNING: the limit and the spread are what the context's owner set. Name only a context that you own.
NOT COVERED: the limit order book. Nor what the price does to your positions afterwards.
-/
set_option autoImplicit false

namespace Percolator.PropAmm.Audit.WithCore
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText

/-- **1.** The mark or better, never an old price, never more than the limit, at most the fee. -/
def MakerPaysAtMostTheFee : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  (if f.seller = t.maker.key then f.mark t.c ≤ f.price else f.price ≤ f.mark t.c) ∧
  (f.m t.c).status = STATUS_ACTIVE ∧ Young t.c (f.m t.c) ∧
  f.qty ≤ (view t.ctx.old.data).maxFillQty.toNat ∧ f.cost t.c t.maker.key ≤ f.fee t.c t.maker.key

/-- **2.** The real price or better: the price noted in this slot, as it stood in your context before the trade. -/
def NeverWorseThanTheRealPrice : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  ∃ real, PropAmm.Audit.Noted t.ctx.old.data t.c.slot (f.m t.c).marketId real ∧
    (if f.seller = t.maker.key then real.toNat ≤ f.price else f.price ≤ real.toNat)

/-- **3.** With a spread that covers the fee, a fill costs at most 3 of the smallest units, and 2 more for each
    coin. -/
def SpreadCoversTheFee : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  2 * (f.m t.c).tradeFeeBps.toNat ≤ (view t.ctx.old.data).halfSpreadBps.toNat →
  f.cost t.c t.maker.key ≤ (2 * f.qty / POS_SCALE.toNat + 3 : Nat)

end Percolator.PropAmm.Audit.WithCore
