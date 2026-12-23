import Percolator.Core.Proofs.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverSteps
import Percolator.Core.Proofs.TradeSentence11

/-!
# The one fill inside an accepted takeover

`TakeoverDone.Done` says that `takeOver` succeeds on the numbers of the records, and `TakeoverSteps` takes that apart.
Here the hand-over is restated as a fill between a buyer and a seller, next to what was written. Every obligation is
proved from this.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.TakeoverSteps (Input Output Between Steps steps_iff)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf Stored SameAccount otherCredit)

namespace Hit
variable (h : Hit)
/-- The loser's position before. -/
def x : Position := read h.before h.loser h.market
def y : Position := read h.before h.taker h.market
/-- Who is the buyer of the fill: the taker of a long position, the loser of a short one. -/
def buyer : Pubkey := if h.x.long = 0 then h.loser else h.taker
def seller : Pubkey := if h.x.long = 0 then h.taker else h.loser
/-- The position that the fill starts from: the fee has left the loser's lock. -/
def start (fee : UInt64) (p : Pubkey) : Position :=
  if p = h.loser then { h.x with lock := h.x.lock - fee } else h.y
def terms : Impl.TradeStep.Terms := { termsOf h.m with feeBps := 0 }
/-- What `takeOver` was called with. -/
def input (gains other : UInt64) : Input :=
  ⟨termsOf h.m, h.m.liqFeeBps, h.asks, gains, true, other, bookOf h.m, h.x, h.y, purseOf h.before h.loser,
    purseOf h.before h.taker⟩
end Hit

/-- **The takeover, taken apart.** -/
structure Filled (h : Hit) (gains other : UInt64) (o : Output) (b : Between) : Prop where
  gain : gains.toNat = min (gainsOf h.before h.loser) (2 ^ 64 - 1)
  otherIs : other.toNat = min (otherCredit h.before h.taker [h.market]) (2 ^ 64 - 1)
  steps : Steps (h.input gains other) o b
  young : Young h.before h.m ∧ Priced h.before h.taker
  /-- The hand-over as a fill between the buyer and the seller. -/
  run : (fill h.terms ⟨b.qty, 0⟩ (bookOf h.m) (h.start b.fee h.buyer) (h.start b.fee h.seller)).eval =
    .ok (o.m, (if h.x.long = 0 then b.x else b.y, if h.x.long = 0 then b.tx else b.ty),
      (if h.x.long = 0 then b.y else b.x, if h.x.long = 0 then b.ty else b.tx))
  market : SameAccount h.before h.after h.market ∧ marketAt h.after h.market = marketWith h.m o.m
  first : Side h h.loser o.p o.x
  second : Side h h.taker o.q o.y
  only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k

theorem steps_of {t : Impl.TradeStep.Terms} {feeBps asks gains other : UInt64} {young : Bool} {m : Book}
    {x y : Position} {p q : Purse} {o : Output}
    (run : (takeOver t feeBps asks gains young other m x y p q).eval = .ok (o.m, (o.x, o.p), (o.y, o.q))) :
    ∃ b, Steps ⟨t, feeBps, asks, gains, young, other, m, x, y, p, q⟩ o b :=
  steps_iff.mp run

open Classical in
theorem filled {h : Hit} (done : Done h) : ∃ gains other o b, Filled h gains other o b := by
  obtain ⟨gains, other, m', x', y', p', q', gain, oth, run, account, market, first, second, only⟩ :=
    done.calculation
  obtain ⟨b, s⟩ := steps_of (o := ⟨m', x', p', y', q'⟩) run
  have young := of_decide_eq_true s.young
  rw [show decide (Young h.before h.m ∧ Priced h.before h.taker) = true from s.young] at s
  change Steps (h.input gains other) ⟨m', x', p', y', q'⟩ b at s
  refine ⟨gains, other, ⟨m', x', p', y', q'⟩, b, gain, oth, s, young, ?_, ⟨account, market⟩, first, second, only⟩
  have fill_ := s.fill
  have ne : h.taker ≠ h.loser := done.two.symm
  simp only [Hit.input, TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at fill_
  obtain ⟨⟨m2, ⟨a, ta⟩, c, tc⟩, fill_, e1, e2, e3⟩ := fill_
  subst e1
  by_cases long : h.x.long = 0
  all_goals
    simp only [long, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true,
      Prod.mk.injEq] at fill_ e2 e3
    obtain ⟨rfl, rfl⟩ := e2
    obtain ⟨rfl, rfl⟩ := e3
    simp only [Hit.buyer, Hit.seller, Hit.start, Hit.terms, long, ↓reduceIte, ne]
    exact fill_

end Percolator.Core.Proofs.TakeoverDone
