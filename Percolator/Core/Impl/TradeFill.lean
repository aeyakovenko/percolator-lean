import Percolator.Core.Impl.TradeBook
import Percolator.Core.Impl.TradeMoney
import Percolator.Core.Impl.TradeSides

/-!
# One fill, whole, without accounts and pointers

`fill` books both traders, splits the quantity, moves both sides of the market, takes the money and sets the margins.
The handler checks the accounts and that both portfolios are up to date in their other markets, reads the numbers, and
writes them back.
-/
namespace Percolator.Core.Impl.TradeFill

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator
open Percolator.Core.Impl.Settle (Side Pool least greatest excess setMargins)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (split Split.charged Split.takenOff pay)
open Percolator.Core.Impl.TradeSides (move)
open Percolator.Core.Impl.TradeBook (bookBoth)

/-- `x` if `b` is not 0, otherwise `y`. Its own function, because the certifier cannot follow two such choices on the
    same number (lean-svm #214). -/
@[noinline] def pick (b x y : UInt64) : UInt64 := if b != 0 then x else y

/-- What the traders agreed on. Price 0 means the mark price. -/
structure Order where
  (mode qty price : UInt64)

/-- Numbers of the market that a fill changes. `openLegs` counts the positions with units. -/
structure Book where
  (long short : Side)
  pool : Pool
  (openLegs fees premium : UInt64)

/-- One trader: the position in this market, and the sums over the whole portfolio. -/
structure Trader where
  /-- Units on each side. At most one of the two is not 0. -/
  (long short : UInt64)
  (entryK unpaid mm im lock : UInt64)
  /-- Free money, locked money, and both margins, of all positions. -/
  (free locked allMm allIm : UInt64)

/-- Contracts that `units` of a side are worth, rounded down. -/
@[inline] def worth (s : Side) (units : UInt64) : Scalar UInt64 :=
  Scalar.ite (s.units ≤ s.contracts) (Scalar.pure units) (mulDivFloor units s.contracts s.units)

/-- 0: both open. 1: both reduce. 2: the seller hands over a long. 3: the buyer hands over a short. 4: anything.
    The buyer is `short` contracts short and the seller `long` contracts long. -/
@[inline] def allowed (mode qty short long : UInt64) : Bool :=
  mode = 4 || (mode ≤ 3 &&
    (if mode = 1 || mode = 3 then qty ≤ short else short = 0) &&
    (if mode = 1 || mode = 2 then qty ≤ long else long = 0))

/-- The trader after the fill, with `cash` for this market and `long` or `short` units. Unpaid gains do not count.
    `more`: the trader added contracts or paid for the fill. Then all prices must be young, all locks full, and all
    money must cover the initial margin. -/
@[inline] def close (t : Terms) (b : Book) (x : Trader) (cash unpaid long short : UInt64) (more young : Bool) :
    Scalar Trader := do
  Scalar.require (!more || young) PErr.oracleStale
  let side : Side := ⟨pick long b.long.k (pick short b.short.k 0), pick long b.long.contracts b.short.contracts,
    pick long b.long.units b.short.units⟩
  let y ← setMargins t.toTerms side ⟨0, long + short, 0, 0, 0, 0⟩
  let lock := least cash y.mm
  let allMm ← checkedAdd (x.allMm - x.mm) y.mm
  let allIm ← checkedAdd (x.allIm - x.im) y.im
  let locked ← checkedAdd (x.locked - x.lock) lock
  let money ← checkedAdd (cash - lock) locked
  Scalar.require (!more || (locked = allMm && allIm ≤ money)) PErr.insufficientMargin
  return { long, short, entryK := side.k, unpaid, mm := y.mm, im := y.im, lock
           free := cash - lock, locked, allMm, allIm }

/-- The buyer `a` buys from the seller `b`. `youngA`, `youngB`: the price is young enough in this market and in every
    other one where the trader has a position; a market that winds down needs no young price. -/
@[inline] def fill (t : Terms) (youngA youngB : Bool) (o : Order) (m : Book) (a b : Trader) :
    Scalar (Book × Trader × Trader) := do
  let price := pick o.price o.price t.mark
  let heldShort ← worth m.short a.short
  let heldLong ← worth m.long b.long
  Scalar.require (0 < o.qty && allowed o.mode o.qty heldShort heldLong) PErr.invalidParams
  let s := split o.qty heldShort heldLong
  let maxGap ← bpsFloor t.mark (t.imBps - t.mmBps)
  Scalar.require (s.closes = o.qty || excess price t.mark + excess t.mark price ≤ maxGap) PErr.execPriceClamp
  Scalar.require (s.opens = 0 || t.active) PErr.invalidStatus
  -- Both losses are booked first, then both gains.
  let cashA ← checkedAdd a.free a.lock
  let cashB ← checkedAdd b.free b.lock
  let (pool, x, y) ← bookBoth t.toTerms (pick a.long m.long.k m.short.k) (pick b.long m.long.k m.short.k) m.pool
    ⟨cashA, a.long + a.short, a.entryK, a.unpaid, 0, 0⟩ ⟨cashB, b.long + b.short, b.entryK, b.unpaid, 0, 0⟩
  let (long, sold, bought) ← move m.long b.long heldLong (s.takenOff false) (s.charged true)
  let (short, covered, shorted) ← move m.short a.short heldShort (s.takenOff true) (s.charged false)
  let contracts := greatest long.contracts short.contracts
  let value ← mulDivCeil contracts t.mark POS_SCALE
  Scalar.require (s.opens = 0 || (contracts ≤ t.maxContracts && contracts ≤ MAX_OI && value ≤ MAX_MKT_NOTIONAL))
    PErr.oiLimitExceeded
  let z ← pay t s o.qty price contracts ⟨x.cash, y.cash, m.fees, m.premium⟩
  let count (n : UInt64) : UInt64 := if n = 0 then 0 else 1
  let fewer ← checkedSub m.openLegs (count (a.long + a.short) + count (b.long + b.short))
  let openLegs ← checkedAdd fewer
    (count (a.long + bought + (a.short - covered)) + count (b.long - sold + (b.short + shorted)))
  let m : Book := { long, short, pool, openLegs, fees := z.fees, premium := z.premium }
  -- At the mark one can always get out. For everything else the whole portfolio must be priced and not short.
  let a ← close t m a z.buyer x.unpaid (a.long + bought) (a.short - covered)
    (s.charged true != 0 || z.buyer < x.cash) youngA
  let b ← close t m b z.seller y.unpaid (b.long - sold) (b.short + shorted)
    (s.charged false != 0 || z.seller < y.cash) youngB
  return (m, a, b)

end Percolator.Core.Impl.TradeFill
