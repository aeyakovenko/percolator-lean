import Percolator.Core.Proofs.TakeoverNumbers
import Percolator.Core.Proofs.TakeoverPiece
import Percolator.Core.Proofs.TradeSentence11

/-!
# The one fill inside an accepted takeover

`TakeoverDone.Done` says that `takeOver` succeeds on the numbers of the records. Here that is taken apart once: the
fee leaves the loser's lock, one free fill at the mark hands the contracts over, both purses settle and top up, and the
taker passes the check. Every obligation is proved from this.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TakeoverDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill
open Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.TradeDone (termsOf bookOf marketWith read purseOf Stored SameAccount)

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
/-- The purse of `p` afterwards, `w` of the two results. -/
def purse (loser taker : Purse) (p : Pubkey) : Purse := if p = h.loser then loser else taker
end Hit

/-- One portfolio after the fill: its purse `w` and its position `y`, from the fill's position `a` and tally `n`. -/
structure Settled (h : Hit) (p : Pubkey) (old : Position) (a : Position) (n : Tally) (w : Purse) (y : Position) :
    Prop where
  steps : ∃ added settled : Purse, ((purseOf h.before p).add old a n).eval = .ok added ∧
    added.settled.eval = .ok settled ∧ w = (topUp settled a).1 ∧ y = (topUp settled a).2

open Classical in
/-- **The takeover, taken apart.** -/
structure Filled (h : Hit) (m' : Book) (a b : Position) (ta tb : Tally) (x' y' : Position) (p' q' : Purse)
    (held qty fee : UInt64) : Prop where
  worth_ : (Impl.TradeFill.worth
    ⟨0, pick h.x.long (bookOf h.m).long.contracts (bookOf h.m).short.contracts,
      pick h.x.long (bookOf h.m).long.units (bookOf h.m).short.units⟩ (h.x.long + h.x.short)).eval = .ok held
  some : 0 < held
  sides : (h.x.long = 0 ∨ h.y.short = 0) ∧ (h.x.short = 0 ∨ h.y.long = 0)
  allowed_ : ∃ gains, gains.toNat = min (gainsOf h.before h.loser) (2 ^ 64 - 1) ∧
    (allowed (purseOf h.before h.loser) h.x gains).eval = .ok true
  numbers : ∃ smallest need, (smallestPiece (termsOf h.m) h.m.liqFeeBps
      ⟨0, pick h.x.long (bookOf h.m).long.contracts (bookOf h.m).short.contracts,
        pick h.x.long (bookOf h.m).long.units (bookOf h.m).short.units⟩).eval = .ok smallest ∧
    (needed (termsOf h.m) h.m.liqFeeBps
      ⟨0, pick h.x.long (bookOf h.m).long.contracts (bookOf h.m).short.contracts,
        pick h.x.long (bookOf h.m).long.units (bookOf h.m).short.units⟩ held (h.x.mm - h.x.lock) smallest).eval =
          .ok need ∧
    (taken held h.asks need smallest).eval = .ok qty ∧
    (feeFor (termsOf h.m) h.m.liqFeeBps
      ⟨0, pick h.x.long (bookOf h.m).long.contracts (bookOf h.m).short.contracts,
        pick h.x.long (bookOf h.m).long.units (bookOf h.m).short.units⟩ (h.x.long + h.x.short) held h.x.lock
          qty).eval = .ok fee
  run : (fill h.terms ⟨qty, 0⟩ (bookOf h.m) (h.start fee h.buyer) (h.start fee h.seller)).eval =
    .ok (m', (a, ta), (b, tb))
  loser : Settled h h.loser h.x (if h.x.long = 0 then a else b) (if h.x.long = 0 then ta else tb) p' x'
  taker : ∃ gets, gets.toNat = (if h.x.long = 0 then tb else ta).gets.toNat + fee.toNat ∧
    Settled h h.taker h.y (if h.x.long = 0 then b else a)
      { (if h.x.long = 0 then tb else ta) with gets } q' y'
  check : (q'.check (decide (Young h.before h.m ∧ Priced h.before h.taker)) 0).eval = .ok ()
  market : SameAccount h.before h.after h.market ∧ marketAt h.after h.market = marketWith h.m m'
  first : Side h h.loser p' x'
  second : Side h h.taker q' y'
  only : ∀ k, k ∉ [h.market, h.loser, h.taker] → h.after.acctOrEmpty k = h.before.acctOrEmpty k

open Classical in
theorem filled {h : Hit} (done : Done h) :
    ∃ m' a b ta tb x' y' p' q' held qty fee, Filled h m' a b ta tb x' y' p' q' held qty fee := by
  obtain ⟨gains, m', x', y', p', q', gain, run, account, market, first, second, only⟩ := done.calculation
  simp only [takeOver, Scalar.eval_ok_bind, Scalar.eval_ok_require] at run
  obtain ⟨_, -, may, can, _, isAllowed, _, same, held, h2, _, some, smallest, h3, need, h4, qty, h5, fee, h6,
    ⟨m1, ⟨y1, ty⟩, x1, tx⟩, h7, gets, hg, p1, a1, p2, s1, q1, a2, q2, s2, _, ck, run⟩ := run
  simp only [Scalar.eval_ok_pure, Prod.mk.injEq] at run
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := run
  obtain rfl : may = true := isAllowed
  have sum : gets.toNat = ty.gets.toNat + fee.toNat := by
    obtain ⟨-, -, sum⟩ := (checkedAdd_eval_ok_iff ..).mp hg
    exact sum
  have ne : h.taker ≠ h.loser := done.two.symm
  have sides : (h.x.long = 0 ∨ h.y.short = 0) ∧ (h.x.short = 0 ∨ h.y.long = 0) := by
    simpa only [Hit.x, Hit.y, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using same
  simp only [TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at h7
  obtain ⟨⟨m2, ⟨a, ta⟩, b, tb⟩, h7, e1, e2, e3⟩ := h7
  subst e1
  refine ⟨m2, a, b, ta, tb, _, _, _, _, held, qty, fee, h2, of_decide_eq_true some, sides, ⟨gains, gain, can⟩,
    ⟨smallest, need, h3, h4, h5, h6⟩, ?_, ?_, ?_, ck, ⟨account, market⟩, first, second, only⟩
  all_goals
    by_cases long : h.x.long = 0
    all_goals
      have long' := long
      unfold Hit.x at long'
      simp only [long', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true,
        Prod.mk.injEq] at h7 e2 e3
      obtain ⟨rfl, rfl⟩ := e2
      obtain ⟨rfl, rfl⟩ := e3
  · simp only [Hit.buyer, Hit.seller, Hit.start, Hit.terms, long, ↓reduceIte, ne]
    exact h7
  · simp only [Hit.buyer, Hit.seller, Hit.start, Hit.terms, long, ↓reduceIte, ne]
    exact h7
  · simp only [long, ↓reduceIte]
    exact ⟨_, _, a1, s1, rfl, rfl⟩
  · simp only [long, ↓reduceIte]
    exact ⟨_, _, a1, s1, rfl, rfl⟩
  · simp only [long, ↓reduceIte]
    exact ⟨gets, sum, _, _, a2, s2, rfl, rfl⟩
  · simp only [long, ↓reduceIte]
    exact ⟨gets, sum, _, _, a2, s2, rfl, rfl⟩

end Percolator.Core.Proofs.TakeoverDone
