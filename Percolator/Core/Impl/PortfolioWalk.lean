import LeanSVM.Verify.PassedWalk
import Percolator.Core.Impl.Portfolio

/-!
# Refresh (`[10]`) and closing broke positions (`[12, 0]`), for a whole portfolio

Accounts: dex, portfolio, then all markets of the portfolio in ascending market number. Anybody may call.
Both calls are a `Walk`: it checks every market, and finds the position that names it.

1. The first pass only reads. It adds up the free money and the debts.
2. More debt than free money: something is broke. Then only `closeBroken` may go on, otherwise only `refresh`.
3. The second pass settles each position, pays its debt and fills its lock from what no debt needs. `closeBroken`
   closes it if the free money was not enough.
4. The sums in the portfolio are added up again from its positions.

What happens to the numbers is defined in `Impl/Settle.lean` and `Impl/Portfolio.lean`. Here is only what is read and
what is written.
-/
namespace Percolator.Core.Impl.PortfolioWalk

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.PassedWalk LeanSVM.Verify.VerifiedHandler
open Percolator Percolator.Core.Impl.Settle Percolator.Core.Impl.Portfolio

/-! ### What is read -/

/-- A position, as the portfolio records it. -/
structure Place where
  (side : UInt8) (units entryK unpaid lock : UInt64)

def place : View Leg.size.toNat Place := do
  return ⟨← View.u8 Leg.sideOff, ← View.u64 Leg.rawBasisOff, ← View.u64 Leg.entryKOff, ← View.u64 Leg.posPnlOff,
    ← View.u64 Leg.lockedMmOff⟩

/-- A position together with its market. -/
structure Seen where
  p : Position
  status : UInt8
  /-- The slot of the last price, and how old a price may be. -/
  (last maxAge : UInt64)
  /-- The first 8 bytes of the market: `status` is one of them. -/
  word0 : UInt64
  /-- The stored cut of the position's own side, and of the other side. -/
  (ownCut otherCut : UInt64)

/-- In a market, every number of the short side stands 8 bytes behind the same number of the long side. -/
def seen (l : Place) : View Market.size.toNat Seen := do
  let short := l.side != SIDE_LONG
  let status ← View.u8 Market.statusOff
  let k ← View.pair short Market.kLongOff
  return {
    status
    last := ← View.u64 Market.lastOracleSlotOff
    maxAge := ← View.u64 Market.maxStalenessOff
    word0 := ← View.u64 Market.magicOff
    ownCut := ← View.pair short Market.adlLongOff
    otherCut := ← View.pair (!short) Market.adlLongOff
    p := {
      terms := {
        mark := ← View.u64 Market.markPriceOff, imBps := ← View.u64 Market.imBpsOff
        mmBps := ← View.u64 Market.mmBpsOff, minMargin := ← View.u64 Market.minMmOff
        lendBps := (← View.u16 Market.maxFrontBpsOff).toUInt64, active := status == STATUS_ACTIVE }
      side := {
        k := if l.side == SIDE_FLAT then l.entryK else k
        contracts := ← View.pair short Market.oiLongOff, units := ← View.pair short Market.rawBasisLongOff }
      pool := {
        cash := ← View.u64 Market.realizedPoolOff, insurance := ← View.u64 Market.insuranceOff
        owed := ← View.u64 Market.totalPosPnlOff, lent := ← View.u64 Market.insFrontedOff
        lentEver := ← View.u64 Market.cumFrontedOff, repaidEver := ← View.u64 Market.cumRepaidOff }
      rest := {
        contracts := ← View.pair (!short) Market.oiLongOff, units := ← View.pair (!short) Market.rawBasisLongOff
        buffer := ← View.u64 Market.bufferOff, bufferPaidEver := ← View.u64 Market.cumBadDebtPaidOff
        openPositions := ← View.u64 Market.activeLegsOff, mayClose := false }
      trader := { cash := l.lock, units := l.units, entryK := l.entryK, unpaid := l.unpaid, im := 0, mm := 0 }
      debt := 0 } }

/-! ### What is computed

The walk hands on four words: `a` free money that is left, `b` the sum of the debts, `c` free money that no debt needs,
`d` the clock slot. -/

/-- First pass: what this position frees and what it owes. -/
def add (s : State) (m : Seen) (_ : Place) : Scalar State := do
  let (w, _) ← settleOne ⟨s.a, s.b⟩ m.p
  return { s with a := w.free, b := w.debt }

/-- The numbers that are written, one by one, because the compiler cannot hand on a whole `Position`. -/
structure Written where
  (free spare slot debt : UInt64)
  (cash insurance owed lent lentEver repaidEver : UInt64)
  (word0 buffer bufferPaidEver openPositions : UInt64)
  (ownContracts ownUnits ownCut otherContracts otherCut : UInt64)
  side : UInt8
  (entryK unpaid mm im lock : UInt64)
  /-- Nothing is left of the position: its place is free again. -/
  gone : Bool

/-- Everything as it is after settling and paying. -/
def paid (s : State) (m : Seen) (l : Place) (free spare : UInt64) (q : Position) : Written :=
  let p := q.pool
  let t := q.trader
  ⟨free, spare, s.d, s.b, p.cash, p.insurance, p.owed, p.lent, p.lentEver, p.repaidEver, m.word0, q.rest.buffer,
    q.rest.bufferPaidEver, q.rest.openPositions, q.side.contracts, q.side.units, m.ownCut, q.rest.contracts, m.otherCut,
    l.side, t.entryK, t.unpaid, t.mm, t.im, t.cash, l.side == SIDE_FLAT && l.units == 0 && t.unpaid == 0 && t.cash == 0⟩

/-- Second pass of the refresh. -/
def pay (s : State) (m : Seen) (l : Place) : Scalar Written := do
  let (free, spare, q) ← settleAndPayOne s.a s.c m.p
  return paid s m l free spare q

/-- Second pass of the closing call: a position with an unpaid debt is closed. -/
def payOrClose (s : State) (m : Seen) (l : Place) : Scalar Written := do
  let (free, spare, q) ← settleAndPayOne s.a s.c m.p
  Scalar.ite (q.debt = 0) (Scalar.pure (paid s m l free spare q)) (do
    let mayClose := m.status == STATUS_WINDDOWN ||
      (m.status == STATUS_ACTIVE && young m.p.terms.mark s.d m.last m.maxAge)
    let c ← close { q with rest := { q.rest with mayClose } }
    let p := c.pool
    let status := if c.terms.active then STATUS_ACTIVE else STATUS_WINDDOWN
    let ownCut ← cutIndex c.side.contracts c.side.units
    let otherCut ← cutIndex c.rest.contracts c.rest.units
    return ⟨free, spare, s.d, s.b, p.cash, p.insurance, p.owed, p.lent, p.lentEver, p.repaidEver,
      setByte m.word0 4 status, c.rest.buffer, c.rest.bufferPaidEver, c.rest.openPositions, c.side.contracts,
      c.side.units, ownCut, c.rest.contracts, otherCut, l.side, 0, 0, 0, 0, 0, true⟩)

/-! ### What is written -/

def poolWords (w : Written) (next : Writes) : Writes :=
  .put Market.realizedPoolOff w.cash <| .put Market.insuranceOff w.insurance <| .put Market.totalPosPnlOff w.owed <|
  .put Market.insFrontedOff w.lent <| .put Market.cumFrontedOff w.lentEver <|
  .put Market.cumRepaidOff w.repaidEver next

def sideWords (w : Written) : Writes :=
  let own : UInt64 := if w.side == SIDE_LONG then 0 else 8
  let other : UInt64 := if w.side == SIDE_LONG then 8 else 0
  .put Market.magicOff w.word0 <| .put Market.bufferOff w.buffer <| .put Market.cumBadDebtPaidOff w.bufferPaidEver <|
  .put Market.activeLegsOff w.openPositions <| .put (Market.oiLongOff + own) w.ownContracts <|
  .put (Market.rawBasisLongOff + own) w.ownUnits <| .put (Market.adlLongOff + own) w.ownCut <|
  .put (Market.oiLongOff + other) w.otherContracts <| .put (Market.adlLongOff + other) w.otherCut .nil

def placeWords (w : Written) : Writes :=
  .put Leg.entryKOff w.entryK <| .put Leg.posPnlOff w.unpaid <| .put Leg.cachedMmOff w.mm <|
  .put Leg.cachedImOff w.im <| .put Leg.lockedMmOff w.lock .nil

/-! ### The two calls -/

/-- The part that both calls share. `bytes` is the length of the data. -/
@[reducible, inline] def walk (len : UInt64) (check_ : Query (Fin 2) len.toNat Unit) (decide_ : State → Scalar State)
    (compute : State → Seen → Place → Scalar Written) (marketWords : Written → Writes) :
    Walk 2 len Market.size.toNat Leg.size.toNat UInt64 Seen Place Written where
  specs := [(0, { owner := .program, minSize := Dex.size, exactSize := some Dex.size,
                  tag := some (Dex.magicOff, MAGIC_DEX), errTag := PErr.invalidMagic }),
            (1, { writable := true, owner := .program, minSize := PflOff.size, exactSize := some PflOff.size,
                  tag := some (PortfolioHeader.magicOff, MAGIC_PORTFOLIO), errTag := PErr.invalidMagic })]
  passed := { writable := true, owner := .program, minSize := Market.size, exactSize := some Market.size,
              tag := some (Market.magicOff, MAGIC_MARKET), errTag := PErr.invalidMagic }
  backRefs := [(Market.dexOff, 0)]
  table := { acc := 1, first := PortfolioHeader.size, size := Leg.size, count := MAX_LEGS, used := Leg.activeOff
             id := Leg.marketIdOff, key := Leg.marketOff, accId := Market.marketIdOff }
  max := MAX_LEGS
  read := do
    check (← same (.field 1 PortfolioHeader.dexOff) (.account 0)) PErr.dexMismatch
    check_
    word 1 PortfolioHeader.capitalOff
  start free slot := ⟨free, 0, 0, slot⟩
  look := { row := place, acc := seen, compute := add }
  decide _ := decide_
  step := { row := place, acc := seen, compute, next := fun w => ⟨w.free, w.debt, w.spare, w.slot⟩
            accWords := marketWords, recWords := placeWords, clear := (·.gone) }
  sums := [Leg.lockedMmOff, Leg.cachedMmOff, Leg.cachedImOff]
  finish
    -- If something was broke, all free money went into debts: then `c` is 0.
    | _, s, [locked, mm, im] => .put PortfolioHeader.capitalOff s.c <| .put PortfolioHeader.totalLockedMmOff locked <|
        .put PortfolioHeader.totalMmOff mm <| .put PortfolioHeader.totalImOff im .nil
    | _, _, _ => .nil
  errRecord := PErr.legNotFound
  errKey := PErr.marketMismatch
  errOrder := PErr.marketMismatch
  errCount := PErr.stalePortfolioLeg

/-- `[10]`: refused if a position is broke. -/
def refresh := walk 1 (do check ((← ixLen) == 1) Err.invalidInstructionData)
  (fun s => do
    Scalar.require (s.b ≤ s.a ∧ s.b ≠ most) PErr.insufficientMargin
    return { s with c := excess s.a s.b })
  pay fun w => poolWords w .nil

/-- `[12, 0]`: refused if no position is broke. -/
def closeBroken := walk 2
  (do
    check ((← ixLen) == 2) Err.invalidInstructionData
    check ((← argByteAt 1) == 0) Err.invalidInstructionData)
  (fun s => do
    Scalar.require (s.a < s.b) PErr.positionHealthy
    return { s with c := excess s.a s.b })
  payOrClose fun w => poolWords w (sideWords w)

end Percolator.Core.Impl.PortfolioWalk
