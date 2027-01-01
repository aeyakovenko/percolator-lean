import Percolator.Core.Impl.Settle

/-!
# Bringing a whole portfolio up to date, without accounts and pointers

1. Every position is settled against its own unpaid gain and its own locked money only. What is left of a loss is its
   `debt`. Money that no position needs any more, and gains that are paid now, become free.
2. All free money then pays the debts, in the order of the list. So no gain comes too late to help.
3. A position whose debt is still not paid is broke. The refresh is refused then. The other call closes exactly these
   positions, and is refused if there are none.
4. If free money is left, it fills the locks up to the maintenance margin.
-/
namespace Percolator.Core.Impl.Portfolio

open LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator.Core.Impl.Settle

/-- The market has a price (`mark` is not 0), and it is at most `maxAge` slots old. -/
@[inline] def young (mark slot last maxAge : UInt64) : Bool := mark != 0 && excess slot last ≤ maxAge

/-- What only closing needs to know about the market. -/
structure Rest where
  /-- The other side: contracts that are open, its factor and its number of positions. -/
  (contracts factor holders : UInt64)
  /-- The number of positions on the position's own side. -/
  ownHolders : UInt64
  /-- Money of the market for bad debt. -/
  bankruptcyBuffer : UInt64
  openPositions : UInt64
  /-- The price is young enough, or the market winds down. -/
  mayClose : Bool

/-- One position with its market. `trader.cash` is only the money locked for this position, and `debt` the part of its
    loss that is still to be paid. -/
structure Position where
  (terms : Terms) (side : Side) (pool : Pool) (rest : Rest) (trader : Trader) (debt : UInt64)

/-- The trader's free money, and the sum of all debts, or `most` if it does not fit. -/
structure Purse where
  (free debt : UInt64)

/-- `a + b`, or `most` if it does not fit. -/
@[inline] def capped (a b : UInt64) : UInt64 := a + least b (most - a)

@[inline] def settleOne (w : Purse) (q : Position) : Scalar (Purse × Position) := do
  let (p, x, debt) ← settle q.side.k q.pool q.trader
  let x ← setMargins q.terms q.side x
  let lock := least x.cash x.mm
  let (p, paid) ← payGains true q.terms p { x with cash := 0 }
  let free ← checkedAdd w.free (x.cash - lock)
  let free ← checkedAdd free paid.cash
  return (⟨free, capped w.debt debt⟩, { q with pool := p, trader := { paid with cash := lock }, debt })

@[inline] def settleAll : Purse → List Position → Scalar (Purse × List Position)
  | w, [] => Scalar.pure (w, [])
  | w, q :: rest => do
    let (w, q) ← settleOne w q
    let (w, rest) ← settleAll w rest
    return (w, q :: rest)

/-- Pay as much of the debt as the free money can. The market gets it. -/
@[inline] def payOne (free : UInt64) (q : Position) : Scalar (UInt64 × Position) := do
  let paid := least free q.debt
  let pool ← collect q.pool paid
  return (free - paid, { q with pool, debt := q.debt - paid })

@[inline] def payAll : UInt64 → List Position → Scalar (UInt64 × List Position)
  | free, [] => Scalar.pure (free, [])
  | free, q :: rest => do
    let (free, q) ← payOne free q
    let (free, rest) ← payAll free rest
    return (free, q :: rest)

/-- **A thin lock**: nothing, or less than both the fee of taking the whole position over and one price step of it.
    `rate` is the smaller of the two, in parts of 10,000. -/
@[inline] def thin (mark contracts rate lock : UInt64) : Scalar Bool := do
  let value ← shareDown contracts mark POS_SCALE
  let least ← bpsFloor value rate
  return lock == 0 || lock < least

/-- A factor is never below a thousandth of one: `FACTOR_ONE / 1000`. -/
def FACTOR_FLOOR : UInt64 := FACTOR_ONE / 1000

/-- Close a broke position. The bankruptcy buffer pays what it can of the debt; the rest is missing in the market. The
    other side gives up as many contracts: its factor falls by that share. If it would fall below a thousandth, neither
    side keeps any contract. The market winds down only if the bankruptcy buffer is empty, and then the other side keeps
    its contracts and its factor. A side without positions has factor one, and without positions on either side the
    market counts no contract. -/
@[inline] def close (q : Position) : Scalar Position := do
  Scalar.require (q.rest.mayClose = true) PErr.oracleStale
  let fromBankruptcyBuffer := least q.debt q.rest.bankruptcyBuffer
  let bankruptcyBuffer := q.rest.bankruptcyBuffer - fromBankruptcyBuffer
  let pool ← collect q.pool fromBankruptcyBuffer
  let closed ← contractsDown q.side.factor q.trader.qty q.trader.factor
  let left ← checkedSub q.side.contracts closed
  let cut ← Scalar.ite (q.side.contracts = 0) (Scalar.pure 0) (mulDivFloor q.rest.factor left q.side.contracts)
  let ownHolders ← checkedSub q.rest.ownHolders 1
  let openPositions ← checkedSub q.rest.openPositions 1
  let active := q.terms.active && bankruptcyBuffer != 0
  let out := cut < FACTOR_FLOOR
  let empty := ownHolders == 0 && q.rest.holders == 0
  let kept := if out || empty then 0 else left
  -- in an active market both sides have the same contracts
  let own := if active then kept else if empty then 0 else left
  let others := if active then kept else if empty then 0 else q.rest.contracts
  let ownFactor := if ownHolders == 0 then FACTOR_ONE else if active && out then 0 else q.side.factor
  let otherFactor := if q.rest.holders == 0 then FACTOR_ONE else if !active then q.rest.factor
    else if out then 0 else cut
  return { q with
    terms := { q.terms with active }, side := { q.side with contracts := own, factor := ownFactor }, pool
    rest := { q.rest with
      contracts := others, factor := otherFactor, ownHolders, bankruptcyBuffer, openPositions }
    trader := ⟨0, 0, 0, 0, 0, 0, 0⟩, debt := q.debt - fromBankruptcyBuffer }

/-- Fill the locks up to the maintenance margin, one position after the other, as far as the free money goes. -/
@[inline] def fillLocks : UInt64 → List Position → UInt64 × List Position
  | free, [] => (free, [])
  | free, q :: rest =>
    let more := least free (excess q.trader.mm q.trader.cash)
    let (left, rest) := fillLocks (free - more) rest
    (left, { q with trader := { q.trader with cash := q.trader.cash + more } } :: rest)

/-- Bring the whole portfolio up to date, or refuse if a position is broke. -/
@[inline] def refreshAll (free : UInt64) (l : List Position) : Scalar (UInt64 × List Position) := do
  let (w, l) ← settleAll ⟨free, 0⟩ l
  Scalar.require (w.debt ≤ w.free ∧ w.debt ≠ most) PErr.insufficientMargin
  let (free, l) ← payAll w.free l
  return fillLocks free l

/-! ### The same, one position after the other

The program first adds up `free` and `debt` over all positions (`settleAll`), and then does everything for one position
before it goes to the next. `free` pays the debts. `spare`, the free money that no debt needs, fills the locks. -/

/-- Settle, pay the debt, fill the lock. The first two results are what is left of `free` and `spare`. -/
@[inline] def settleAndPayOne (free spare : UInt64) (q : Position) : Scalar (UInt64 × UInt64 × Position) := do
  let (_, q) ← settleOne ⟨0, 0⟩ q
  let (free, q) ← payOne free q
  let more := least spare (excess q.trader.mm q.trader.cash)
  return (free, spare - more, { q with trader := { q.trader with cash := q.trader.cash + more } })

end Percolator.Core.Impl.Portfolio
