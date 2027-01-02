import Percolator.Core.Audit.TradeWords

/-! # The words of a takeover

One successful call, and what was asked, needed and taken, read from the chain. The sentences about the takeover are
written with these words. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.TakeoverText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (legsIn)

/-- One takeover: `taker` asks for `asks` contracts of the position that `loser` has in `market`. -/
structure Hit where
  (before after : Chain) (pid dex market loser taker : Pubkey) (asks : UInt64)

/-- The position of `p` in market `k`, empty if it has none. -/
def positionAt (c : Chain) (p k : Pubkey) : Rec.Leg := (legsIn c p k).headD noPosition
/-- Money that a lock lacks. -/
def lacks (l : Rec.Leg) : Nat := l.cachedMm.toNat - l.lockedMm.toNat
def cash (h : Rec.Portfolio) : Nat := h.capital.toNat + h.totalLockedMm.toNat

namespace Hit
variable (h : Hit)
def m : Rec.Market := marketAt h.before h.market
def m' : Rec.Market := marketAt h.after h.market
/-- The position that is taken over, and the taker's in the same market. -/
def x : Rec.Leg := positionAt h.before h.loser h.market
def x' : Rec.Leg := positionAt h.after h.loser h.market
def y : Rec.Leg := positionAt h.before h.taker h.market
def y' : Rec.Leg := positionAt h.after h.taker h.market
/-- Contracts of the position before. -/
def held : Nat := contracts h.x h.m

/-! ### How much is taken -/

/-- Money that covers the rounding of one piece: six millionths of a dollar, and on a side that was cut also the
    price of two contracts. -/
def rounding : Nat :=
  if (sideFactor h.x h.m).toNat = FACTOR_ONE then 6 else 6 + 2 * (h.m.markPrice.toNat / 10 ^ 6)
/-- The contracts worth `money` divided by `bps` ten-thousandths: the dollars rounded up, and then the contracts
    that they buy at the last price, rounded up. -/
def worth (money bps : Nat) : Nat := divUp (divUp (money * 10 ^ 4) bps * 10 ^ 6) h.m.markPrice.toNat
/-- The contracts that fill a lock which lacks `short` and pay the fee: each dollar taken brings `mmBps - liqFeeBps`. -/
def toFill (short : Nat) : Nat := h.worth (short + h.rounding) (h.m.mmBps.toNat - h.m.liqFeeBps.toNat)
/-- **The smallest piece**: the contracts whose margin is the market's minimum, or those that the rounding alone needs.
    A fee rate at or above the margin rate brings nothing, and then only the whole position will do. No created market
    has such rates (`CreateMarket.fee_below_margin` in the proofs, and rates never change). -/
def smallest : Nat := if h.m.mmBps ≤ h.m.liqFeeBps then h.held
  else max 1 (max (h.worth h.m.minMm.toNat h.m.mmBps.toNat) (h.toFill 0))
/-- The contracts that fill the lock of the position that is taken over. -/
def enough : Nat := h.toFill (lacks h.x)
/-- **What is needed**: enough, but not less than the smallest piece; the whole position if no more than that is
    left. -/
def needed : Nat := let n := max h.smallest h.enough; if h.held - n ≤ h.smallest then h.held else n
/-- **What is taken**: what the taker asks for, but never more than needed. -/
def qty : Nat := min h.asks.toNat h.needed

/-! ### What is still needed after a piece -/

/-- The fee of this takeover (`TheFee`). -/
def fee : Nat := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
  (h.x.lockedMm.toNat * h.qty / contractsUp h.x h.m)
/-- The position without the piece, written anew. -/
def rest : Rec.Leg := { h.x with
  qty := (h.x.qty.toNat * (sideFactor h.x h.m).toNat / h.x.factor.toNat - h.qty * PARTS).toUInt64
  factor := sideFactor h.x h.m }
/-- What would be needed right after the piece: the margin of the rest, less the lock without the fee. -/
def neededAfter : Nat :=
  let short := marginNeeded h.rest h.m h.m.mmBps - (h.x.lockedMm.toNat - h.fee)
  let n := max h.smallest (h.toFill short)
  if h.held - h.qty - n ≤ h.smallest then h.held - h.qty else n

open Classical in
/-- The unpaid gains of `p` that hold off a takeover: in full, in every active market with a young price. -/
noncomputable def gains (p : Pubkey) : Nat := ((positions h.before p).map fun l =>
  let m := marketAt h.before l.market
  if m.status = STATUS_ACTIVE ∧ Young h.before m then l.posPnl.toNat else 0).sum
end Hit

end Percolator.Core.Audit.TakeoverText
