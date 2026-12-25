import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.TradeOp23
import Percolator.Matchers.Audit.PropAmm

/-!
# You provide liquidity with the PropAMM: what can it cost you?

Your portfolio in Core names a PropAMM context (Op 22). From then on anybody can trade against you without your
signature, in a trade with a matcher (Op 23). In every other call you are as safe as everybody (`Headline`, 1a and 2a).

All four sentences are about every successful Op 23 in a sane DEX in which you are the maker, and in which the matcher
of your account is the PropAMM: every call to it that succeeds runs one instruction of that program (`Deployed`).
An example of a trade that meets all of this: `Core/Proofs/MakerIsSafeExample`.

What a fill COSTS you: the difference of its price to the mark, plus your fee on what you open or take over.

1. Every price is the mark or better for you, no price is old, no fill is larger than your context's limit, and a fill
   costs you at most the market's trading fee.
2. Every price is also the real price or better for you: the price noted last from the market's adapter
   (`PropAmm`, `Note`), not older than your context's `maxAge`. The older it is, the more the taker pays.
3. If your half-spread is at least twice that fee, a fill costs you nothing but rounding.
4. For the taker: no fill is further beyond the worse of mark and noted price than the widest distance that the
   maker's settings allow (`widestDistance`).

WARNING: the limit holds for each fill, not in all. A taker can trade again, in the same transaction too, as long as
margins and the market allow. The price impact is per fill too, so splitting an order pays less of it.
WARNING: the real price can be as old as `maxAge`, two publications can be used one after the other, and clocks can be
seconds off: the warnings in `PropAmm` hold here too.
WARNING: this matcher refuses while the mark is too far from the real price for any quote to fit the band, while the
age part has grown so large that none fits (this can be long before `maxAge`), or while your adapter has no price. You
cannot get out through it there.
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

/-- **2.** The real price or better, by at least the age part: the noted price as it stood in your context before the
trade, young enough then, and on top of it `staleCentiBps` for each second or slot of its age, as a share of the
mark. -/
def NeverWorseThanTheRealPrice : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  ∃ real age, PropAmm.Audit.Noted t.ctx.old.data ⟨t.c.slot, t.c.unixTimestamp⟩ (f.m t.c).marketId real age ∧
    let agePart := f.mark t.c * ((view t.ctx.old.data).staleCentiBps.toNat * age) / 1000000
    (if f.seller = t.maker.key then max (f.mark t.c) real.toNat + agePart ≤ f.price
     else f.price + agePart ≤ min (f.mark t.c) real.toNat)

/-- **3.** With a spread that covers the fee, a fill costs at most 3 of the smallest units, and 2 more for each
    coin. -/
def SpreadCoversTheFee : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  2 * (f.m t.c).tradeFeeBps.toNat ≤ (view t.ctx.old.data).halfSpreadBps.toNat →
  f.cost t.c t.maker.key ≤ (2 * f.qty / POS_SCALE.toNat + 3 : Nat)

/-- **4.** The taker pays at most the widest distance beyond the worse of the mark and the price noted in the context
before the trade. -/
def TakerPaysAtMostTheWidestDistance : Prop := ∀ t : TradeOp23.Call, t.Happened →
  Deployed t.matcher.key PropAmm.entry t.cpi t.linked → ∀ f ∈ t.fills,
  ∃ i, place t.ctx.old.data (f.m t.c).marketId = some i ∧ notedPrice t.ctx.old.data i ≠ 0 ∧
    let real := (notedPrice t.ctx.old.data i).toNat
    let most := widestDistance (view t.ctx.old.data) (f.mark t.c)
    (if f.seller = t.maker.key then f.price ≤ max (f.mark t.c) real + most
     else min (f.mark t.c) real ≤ f.price + most)

end Percolator.PropAmm.Audit.WithCore
