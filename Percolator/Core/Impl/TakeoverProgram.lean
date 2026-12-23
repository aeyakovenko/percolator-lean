import Percolator.Core.Impl.TradeRecords
import Percolator.Core.Impl.Takeover
import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.PassedWalkCommand

/-!
# Op 15: takeover

Whoever finds a position whose lock is not full may take it over, or a part of it, at the mark, and gets a fee. Both
portfolios are up to date before.

Accounts: the dex, the loser's portfolio, the taker's portfolio, the taker's owner (signs), then the markets in
ascending order of their numbers. Passed are all markets in which one of the two has a position. Data: `[15]`, then 8
bytes per passed market: 0 in all but one, and there the contracts asked for. Nobody gets more than needed.

The call runs in this order.

1. Checks on the accounts (`reads`).
2. First pass over the markets (`lookCalc`): the records of both are up to date; the loser's unpaid gains and the
   taker's credit in the other markets are added up.
3. The one market that is asked for (`stepCalc`, by `Takeover.takeOver`).
4. At the end (`atEnd`): records with nothing in them are erased, and the two headers are written.

The compiled program is in `TakeoverProgramPointers`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.OfferCall Percolator
open LeanSVM.Verify.PassedWalk (View)
open Percolator.Core.Impl.TradeFill (Position Book Purse pick)
open Percolator.Core.Impl.TradeRecords (MarketAsk marketAsk Market market position holdings portfolioSpec dexSpec
  marketSpec upToDate creditOf isActive termsOf bookOf positionWords bookWords MAX_PASSED_MARKETS)

/-! ### What is carried -/

/-- From the accounts: both portfolio headers, `T` of the taker and `L` of the loser, and the length of the data. -/
structure Read where
  (capT lockT mmT imT capL lockL mmL imL len : UInt64)

/-- Carried from market to market. -/
structure St where
  (capT lockT mmT imT capL lockL mmL imL : UInt64)
  /-- The loser's unpaid gains in active markets with a young price. -/
  gains : UInt64
  /-- What the taker's unpaid gains in the other markets count as margin. -/
  other : UInt64
  slot : UInt64
  /-- The number of markets that are asked for, plus `65536` times the number passed, plus `2^32` if a market in which
  the taker has a position is active and has no young price. -/
  flags : UInt64

/-- What the last pass reads of a record. -/
structure Held where
  (lock mm raw unpaid : UInt64)

/-- What goes into the two headers. -/
structure Sums where
  (capT lockT mmT imT capL lockL mmL imL : UInt64)

structure Top where
  (lock raw unpaid : UInt64)
  s : St

/-- What the takeover reads of the market. -/
structure Row where
  w : TradeRecords.Market
  (lastSlot maxStale liqFeeBps : UInt64)

def row : View 424 Row := do
  return ⟨← market, ← View.u64 Rec.Market.lastOracleSlotOff, ← View.u64 Rec.Market.maxStalenessOff,
    ← View.u64 Rec.Market.liqFeeBpsOff⟩

/-! ### The checks on the accounts -/

def reads : Reads 4 1 96 424 8 Read MarketAsk Position UInt64 where
  specs := [(0, dexSpec), (1, portfolioSpec), (2, portfolioSpec)]
  distinct := [(1, 2)]
  read := do
    -- the taker signs and owns the taker's portfolio; both portfolios belong to this dex
    Query.check (← Query.signer 3) Err.missingRequiredSignature
    Query.check (← Query.same (.field 1 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 2 Rec.Portfolio.dexOff) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 2 Rec.Portfolio.ownerOff) (.account 3)) Err.illegalOwner
    return ⟨← Query.word 2 Rec.Portfolio.capitalOff, ← Query.word 2 Rec.Portfolio.totalLockedMmOff,
      ← Query.word 2 Rec.Portfolio.totalMmOff, ← Query.word 2 Rec.Portfolio.totalImOff,
      ← Query.word 1 Rec.Portfolio.capitalOff, ← Query.word 1 Rec.Portfolio.totalLockedMmOff,
      ← Query.word 1 Rec.Portfolio.totalMmOff, ← Query.word 1 Rec.Portfolio.totalImOff, ← Query.ixLen⟩
  market := marketSpec
  backRefs := [(Rec.Market.dexOff, 0)]
  takerAll := true
  makerAll := true
  taker := holdings 2
  maker := holdings 1
  row := marketAsk
  position := position
  legFirst := 1
  leg := do return ← View.u64 0
  size asks := asks
  max := MAX_PASSED_MARKETS

/-! ### The first pass -/

/-- A refresh would pay no gain: there is none, or the market cannot pay all that it owes. `unpaid` is zero only if
both gains are. -/
@[inline] def noPayableGain (m : MarketAsk) (unpaid : UInt64) : Scalar Unit := do
  let funds ← Settle.poolFunds
    { mark := 0, imBps := 0, mmBps := 0, minMargin := 0, lendBps := m.word0 >>> 48, active := isActive m.word0 }
    ⟨m.cash, m.insurance, m.owed, m.lent⟩
  -- what `Settle.payGains` would pay
  let paid := if isActive m.word0 then (if m.owed ≤ funds then unpaid else 0) else 0
  Scalar.require (paid == 0) Err.invalidAccountData

/-- One market, `p` the taker's position and `q` the loser's. `asks` is what is asked for here. Returns the new
`gains`, `other` and `flags`. -/
@[inline] def lookCalc (capT capL asks slot gains other flags : UInt64) (m : MarketAsk) (p q : Position) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  upToDate m p capT
  upToDate m q capL
  noPayableGain m (p.unpaid ||| q.unpaid)
  let young := Portfolio.young m.mark slot m.lastSlot m.maxStale
  let counts := isActive m.word0 && young
  let gains := Settle.plus gains (if counts then q.unpaid else 0)
  let credit ← creditOf m p.unpaid
  let other := Settle.plus other (if asks == 0 then credit else 0)
  let stale := isActive m.word0 && !young && (p.long ||| p.short) != 0
  return (gains, other, (flags + 65536) ||| (if stale then 0x100000000 else 0))

/-- Nothing is asked and no one is called. -/
def asks : Asks 4 1 0 Read MarketAsk Position UInt64 Unit Unit St Unit where
  start a slot := ⟨a.capT, a.lockT, a.mmT, a.imT, a.capL, a.lockL, a.mmL, a.imL, 0, 0, slot, 0⟩
  look s a asks m p q := do
    let (gains, other, flags) ← lookCalc a.capT a.capL asks s.slot s.gains s.other s.flags m p q
    return { s with gains, other, flags }
  offer _ _ _ _ _ _ := Scalar.pure ()
  offerWords _ := .nil
  headSize := 0
  offerSize := 0
  head _ _ _ := .nil
  program := 0
  accounts := []
  answerSpecs := []
  answer _ := Pure.pure ()
  answers := 0
  answerFirst := 0
  record := Pure.pure ()

/-! ### The takeover -/

/-- What it gives: the market, the taker's position and the loser's, and the free money of both. -/
structure Took where
  (book : Book) (y x : Position) (freeT freeL : UInt64)

/-- `y` is the taker's position, `x` the loser's. -/
@[inline] def takeCalc (slot asks flags gains other capT lockT mmT imT capL lockL mmL imL lastSlot maxStale
    liqFeeBps : UInt64) (w : TradeRecords.Market) (y x : Position) : Scalar Took := do
  let t := termsOf w
  Scalar.require (isActive w.word0) Err.invalidAccountData
  let young := ((flags >>> 32) &&& 1) == 0 && Portfolio.young t.mark slot lastSlot maxStale
  let (m, (x, p), (y, q)) ← Takeover.takeOver t liqFeeBps asks gains young other (bookOf w) x y
    ⟨capL, lockL, mmL, imL, ⟨0, 0, 0, 0, false⟩⟩ ⟨capT, lockT, mmT, imT, ⟨0, 0, 0, 0, false⟩⟩
  return ⟨m, y, x, q.free, p.free⟩

structure Stepped where
  (took : Took) (next : St)

def stepCalc (s : St) (asks : UInt64) (r : Row) (y x : Position) : Scalar Stepped := do
  let v ← takeCalc s.slot asks s.flags s.gains s.other s.capT s.lockT s.mmT s.imT s.capL s.lockL s.mmL s.imL
    r.lastSlot r.maxStale r.liqFeeBps r.w y x
  return ⟨v, { s with capT := v.freeT, capL := v.freeL, flags := s.flags + 1 }⟩

def perAnswer : PerAnswer 96 424 Row Position UInt64 Unit Unit St Stepped where
  row := row
  position := position
  step s _ asks _ r y x := stepCalc s asks r y x
  next v := v.next
  marketWords v := bookWords v.took.book
  takerWords v := positionWords v.took.y
  makerWords v := positionWords v.took.x

/-! ### The end -/

/-- A record with nothing in it is erased. -/
def topUp : TopUp 96 St Held Top where
  view := do
    return ⟨← View.u64 Rec.Leg.lockedMmOff, ← View.u64 Rec.Leg.cachedMmOff, ← View.u64 Rec.Leg.rawBasisOff,
      ← View.u64 Rec.Leg.posPnlOff⟩
  compute _ s p := Scalar.pure ⟨p.lock, p.raw, p.unpaid, s⟩
  next t := t.s
  words _ := .nil
  empty t := t.lock == 0 && t.raw == 0 && t.unpaid == 0

/-- One market was asked for, the data has 8 bytes per market, and each header gets its free money and its three sums
over the records. -/
def atEnd : AtEnd 96 Read Held Unit St Top Sums where
  settle s _ _ := Scalar.pure s
  topUp := some topUp
  takerSums := [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat]
  makerSums := [Rec.Leg.lockedMmOff.toNat, Rec.Leg.cachedMmOff.toNat, Rec.Leg.cachedImOff.toNat]
  check s a _ t l := do
    Scalar.require ((s.flags &&& 0xFFFF) == 1) Err.invalidArgument
    let passed := (s.flags >>> (16 : UInt64)) &&& (0xFFFF : UInt64)
    Scalar.require (a.len == 1 + (8 : UInt64) * passed) Err.invalidInstructionData
    match t, l with
    | [lockT, mmT, imT], [lockL, mmL, imL] => return ⟨s.capT, lockT, mmT, imT, s.capL, lockL, mmL, imL⟩
    | _, _ => return ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := .put Rec.Portfolio.capitalOff c.capT <| .put Rec.Portfolio.totalLockedMmOff c.lockT <|
    .put Rec.Portfolio.totalMmOff c.mmT <| .put Rec.Portfolio.totalImOff c.imT .nil
  makerHead c := .put Rec.Portfolio.capitalOff c.capL <| .put Rec.Portfolio.totalLockedMmOff c.lockL <|
    .put Rec.Portfolio.totalMmOff c.mmL <| .put Rec.Portfolio.totalImOff c.imL .nil

/-- The whole operation. -/
def call : OfferCall 4 1 0 96 424 8 Read MarketAsk Position UInt64 Unit Unit St Unit Stepped Top Sums Held Row
    Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

end Percolator.Core.Impl.TakeoverProgram
