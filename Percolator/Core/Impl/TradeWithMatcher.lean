import Percolator.Core.Impl.TradeFill
import Percolator.Core.Impl.Portfolio
import LeanSVM.Verify.OfferCall
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.PassedWalkCommand

/-!
# Op 23: trade with a matcher

A taker trades in up to 16 markets at once against a maker who is priced by the maker's own program, the matcher.
What the taker asks for is in the instruction data, one `Order` per market passed.

Accounts: the dex, the taker's portfolio, the taker (signs), the maker's portfolio, the matcher program, the matcher's
account for this maker, the instructions sysvar, then the markets in ascending order of their numbers. Passed are all
markets that are traded or in which the taker or the maker holds a position.

The call runs in this order.

1. Checks on the accounts (`reads`).
2. First pass over the markets (`lookCalc`): records are up to date in the markets that are not traded, and the maker's
   also in the traded ones; which markets lack a young price is noted. For a traded market the offer to the matcher is
   written (`offerCalc`).
3. The matcher is asked, once, for a price and a size per traded market (`asks`).
4. Second pass: each quote is checked against the order and filled (`stepCalc`, by `TradeFill.fill`).
5. At the end (`atEnd`): each side's free money is settled, locks are filled up, and each side is checked once
   (`TradeFill.Purse.check`).

The compiled program is in `TradeWithMatcherPointers`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.OfferCall Percolator
open LeanSVM.Verify.PassedWalk (View Table)
open Percolator.Core.Impl.TradeFill (Position Book Tally pick)

/-! ### What is carried from market to market -/

/-- From the accounts: the free money of taker and maker, and the number of the last request to the matcher. -/
structure Read where
  (capT capM seq : UInt64)

/-- The sums over the traded markets, `T` for the taker and `M` for the maker: debts, freed money, gains and payments
(see `TradeFill.Tally`), and what the unpaid gains count as margin. -/
structure St where
  (dT fT gT pT : UInt64)
  /-- Fills of the taker that need initial margin, plus `65536` times those of the maker, plus `2^32` if a market of
  the taker has no young price, plus `2^33` for the maker. -/
  counts : UInt64
  (dM fM gM pM slot credT credM : UInt64)

/-- What the top-up reads of a record. -/
structure Held where
  (lock mm raw unpaid : UInt64)

/-- What goes into the two portfolio headers. -/
structure Sums where
  (capT lockT mmT imT capM lockM mmM imM : UInt64)

structure Top where
  (lock raw unpaid : UInt64)
  s : St

/-- One market's order in the instruction data. `qty` 0: the market is not traded. -/
structure Order where
  (onlyReduce buys : UInt8)
  (qty limit : UInt64)

/-- One answer of the matcher. -/
structure Quote where
  (price size : UInt64)

/-! ### The records on chain -/

/-- Each portfolio has a table of 8 positions of 96 bytes. -/
def holdings (account : Fin 7) : Table 7 :=
  { acc := account, first := 136, size := 96, count := 8, used := 0, id := 8, key := 16, accId := 8 }

/-- What the first pass reads of a market. -/
structure MarketAsk where
  (id : UInt64)
  (long short : Settle.Side)
  (cash insurance owed lent mark imBps mmBps minMargin word0 lastSlot maxStale : UInt64)

def marketAsk : View 424 MarketAsk := do
  let long : Settle.Side := ⟨← View.u64 304, ← View.u64 320, ← View.u64 336⟩
  let short : Settle.Side := ⟨← View.u64 312, ← View.u64 328, ← View.u64 344⟩
  return ⟨← View.u64 8, long, short, ← View.u64 360, ← View.u64 368, ← View.u64 376, ← View.u64 384, ← View.u64 280,
    ← View.u64 208, ← View.u64 216, ← View.u64 256, ← View.u64 0, ← View.u64 288, ← View.u64 264⟩

/-- What a fill reads of a market. -/
structure Market where
  (kL cL uL kS cS uS : UInt64)
  (cash insurance owed lent openLegs fees premium : UInt64)
  (mark imBps mmBps minMargin word0 feeBps maxContracts maxMoveBps : UInt64)

def market : View 424 Market := do
  return ⟨← View.u64 304, ← View.u64 320, ← View.u64 336, ← View.u64 312, ← View.u64 328, ← View.u64 344,
    ← View.u64 360, ← View.u64 368, ← View.u64 376, ← View.u64 384, ← View.u64 352, ← View.u64 400, ← View.u64 296,
    ← View.u64 280, ← View.u64 208, ← View.u64 216, ← View.u64 256, ← View.u64 0, ← View.u64 232, ← View.u64 248,
    ← View.u64 240⟩

/-- A position record. The second byte of its first word is the side (1 long, 2 short), the units are one number. -/
@[inline] def positionOf (word0 units entryK unpaid mm im lock : UInt64) : Position :=
  let side := (word0 >>> 8) &&& 0xFF
  ⟨pick (side ^^^ 1) 0 units, pick (side ^^^ 2) 0 units, entryK, unpaid, mm, im, lock⟩

def position : View 96 Position := do
  return positionOf (← View.u64 0) (← View.u64 48) (← View.u64 56) (← View.u64 64) (← View.u64 72) (← View.u64 80)
    (← View.u64 88)

def order : View 18 Order := do
  return ⟨← View.u8 0, ← View.u8 1, ← View.u64 2, ← View.u64 10⟩

/-! ### The checks on the accounts -/

def reads : Reads 7 2 96 424 18 Read MarketAsk Position Order where
  specs := [(0, { owner := .program, minSize := 80, exactSize := some 80, tag := some (0, 0x58454450) }),
            (1, { writable := true, owner := .program, minSize := 904, exactSize := some 904,
                  tag := some (0, 0x4F4C4650) }),
            (3, { writable := true, owner := .program, minSize := 904, exactSize := some 904,
                  tag := some (0, 0x4F4C4650) }),
            (5, { writable := true, minSize := 144 })]
  distinct := [(1, 3)]
  read := do
    -- the taker signs; both portfolios belong to this dex; the taker owns one and not the other
    Query.check (← Query.signer 2) Err.missingRequiredSignature
    Query.check (← Query.same (.field 1 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 3 8) (.account 0)) Err.invalidAccountData
    Query.check (← Query.same (.field 1 40) (.account 2)) Err.illegalOwner
    Query.check (!(← Query.same (.field 3 40) (.account 2))) Err.invalidArgument
    -- the maker has set this matcher account, and it belongs to the matcher program passed
    let w0 ← Query.word 3 72
    let w1 ← Query.word 3 80
    let w2 ← Query.word 3 88
    let w3 ← Query.word 3 96
    Query.check (!((w0 ||| w1 ||| w2 ||| w3) == 0)) Err.invalidArgument
    Query.check (← Query.same (.field 3 72) (.account 5)) Err.invalidArgument
    Query.check (← Query.same (.owner 5) (.account 4)) Err.illegalOwner
    Query.requireLamports 5
    let prog ← LeanSVM.Verify.DslPubkeyQuery.readKey 4
    -- no token program as matcher: otherwise a token account could be passed as its account
    Query.check (((prog.w0 ^^^ LeanSVM.CPI.TOKEN_PROG_W0) ||| (prog.w1 ^^^ LeanSVM.CPI.TOKEN_PROG_W1) |||
      (prog.w2 ^^^ LeanSVM.CPI.TOKEN_PROG_W2) ||| (prog.w3 ^^^ LeanSVM.CPI.TOKEN_PROG_W3)) != 0) Err.invalidArgument
    Query.check (((prog.w0 ^^^ LeanSVM.CPI.TOKEN_2022_W0) ||| (prog.w1 ^^^ LeanSVM.CPI.TOKEN_2022_W1) |||
      (prog.w2 ^^^ LeanSVM.CPI.TOKEN_2022_W2) ||| (prog.w3 ^^^ LeanSVM.CPI.TOKEN_2022_W3)) != 0) Err.invalidArgument
    -- the instructions sysvar
    let sys ← LeanSVM.Verify.DslPubkeyQuery.readKey 6
    Query.check (sys.w0 == 0x66d17b1817d5a706) Err.invalidArgument
    Query.check (sys.w1 == 0xc0c2fd5504d4da35) Err.invalidArgument
    Query.check (sys.w2 == 0xa57556218fc624c1) Err.invalidArgument
    Query.check (sys.w3 == 0x000000085fcbbadb) Err.invalidArgument
    return ⟨← Query.word 1 104, ← Query.word 3 104, ← Query.word 5 8⟩
  market := { owner := .program, writable := true, minSize := 424, exactSize := some 424, tag := some (0, 0x50544B4D) }
  backRefs := [(16, 0)]
  taker := holdings 1
  maker := holdings 3
  row := marketAsk
  position := position
  legFirst := 2
  leg := order
  size o := o.qty

/-! ### The first pass -/

/-- The side of the market on which the position is; zeros if it is on neither. -/
@[inline] def sideOf (m : MarketAsk) (p : Position) : Settle.Side :=
  ⟨pick p.long m.long.k (pick p.short m.short.k 0),
    pick p.long m.long.contracts (pick p.short m.short.contracts 0),
    pick p.long m.long.units (pick p.short m.short.units 0)⟩

@[inline] def isActive (word0 : UInt64) : Bool := (word0 >>> 32) &&& 0xFF == 0

/-- The position is up to date in this market: its price counter and margins are those of now, and its lock is full
if the trader has free money. An empty record passes. -/
@[inline] def upToDate (m : MarketAsk) (p : Position) (capital : UInt64) : Scalar Unit := do
  let side := sideOf m p
  let units ← checkedAdd p.long p.short
  let contracts ← Settle.contractsOf side units
  let t : Settle.Terms :=
    { mark := m.mark, imBps := m.imBps, mmBps := m.mmBps, minMargin := m.minMargin, lendBps := 0, active := true }
  let mm ← Settle.marginFor t side units contracts m.mmBps
  let im ← Settle.marginFor t side units contracts m.imBps
  Scalar.require (p.entryK == side.k) Err.invalidAccountData
  Scalar.require (p.mm == mm) Err.invalidAccountData
  Scalar.require (p.im == im) Err.invalidAccountData
  Scalar.require (p.lock ≤ p.mm) Err.invalidAccountData
  if capital != 0 then Scalar.require (p.lock == p.mm) Err.invalidAccountData

/-- What an unpaid gain in this market counts towards the initial margin (`Settle.credit`). -/
@[inline] def creditOf (m : MarketAsk) (unpaid : UInt64) : Scalar UInt64 :=
  Settle.credit { mark := 0, imBps := 0, mmBps := 0, minMargin := 0, lendBps := m.word0 >>> 48,
                  active := isActive m.word0 }
    ⟨m.cash, m.insurance, m.owed, m.lent⟩ unpaid

/-- 1 if the market is active and has no young price. -/
@[inline] def staleOf (m : MarketAsk) (slot : UInt64) : UInt64 :=
  if isActive m.word0 && !(Portfolio.young m.mark slot m.lastSlot m.maxStale) then 1 else 0

/-- One market, `p` the taker's position and `q` the maker's. `qty` is what the taker asks for here. Returns the new
`counts`, `credT` and `credM`. A traded market gets its credit after the fill. -/
@[inline] def lookCalc (capT capM qty slot counts credT credM : UInt64) (m : MarketAsk) (p q : Position) :
    Scalar (UInt64 × UInt64 × UInt64) := do
  upToDate m q capM
  let stale := staleOf m slot
  let inT := pick (p.long ||| p.short ||| qty) 1 0
  let inM := pick (q.long ||| q.short ||| qty) 1 0
  let counts := counts ||| ((stale &&& inT) <<< 32) ||| ((stale &&& inM) <<< 33)
  if qty == 0 then
    upToDate m p capT
    let t ← creditOf m p.unpaid
    let k ← creditOf m q.unpaid
    return (counts, ← checkedAdd credT t, ← checkedAdd credM k)
  else return (counts, credT, credM)

/-- What the matcher is told about one traded market. -/
structure Row where
  (flags id qty mark band contracts : UInt64)

@[inline] def offerCalc (buys : UInt8) (qty limit slot : UInt64) (m : MarketAsk) (q : Position) : Scalar Row := do
  Scalar.require (limit != 0) Err.invalidInstructionData
  let side := sideOf m q
  let had ← checkedAdd q.long q.short
  let contracts ← Settle.contractsOf side had
  -- flags: the taker buys; the price is old; a side of the market was cut; the side of the maker
  let old : UInt64 := if isActive m.word0 && Portfolio.young m.mark slot m.lastSlot m.maxStale then 0 else 256
  let cut := if ((m.long.units ^^^ m.long.contracts) ||| (m.short.units ^^^ m.short.contracts)) == 0 then 0 else 65536
  let makerSide := pick q.long 16777216 (pick q.short 33554432 0)
  let band ← checkedSub m.imBps m.mmBps
  return ⟨pick buys.toUInt64 1 0 + old + cut + makerSide, m.id, qty, m.mark, band, contracts⟩

/-- The request to the matcher: a head of 16 bytes and 48 bytes per traded market. The answers are read from the
matcher's account, 16 bytes per traded market from offset 16 on, after the word "MRET" and the request's number. -/
def asks : Asks 7 2 16 Read MarketAsk Position Order Quote Unit St Row where
  start _ slot := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, slot, 0, 0⟩
  look s a o m p q := do
    let (counts, credT, credM) ← lookCalc a.capT a.capM o.qty s.slot s.counts s.credT s.credM m p q
    return { s with counts, credT, credM }
  offer s _ o m _ q := offerCalc o.buys o.qty o.limit s.slot m q
  offerWords o := .put 0 o.flags <| .put 8 o.id <| .put 16 o.qty <| .put 24 o.mark <| .put 32 o.band <|
    .put 40 o.contracts .nil
  headSize := 16
  offerSize := 48
  head a _ count := .put 0 (count <<< (8 : UInt64) + (2 : UInt64)) <| .put 8 (a.seq + 1) .nil
  program := 4
  accounts := [(5, true), (3, false), (6, false)]
  answerSpecs := [(5, { writable := true, minSize := 144 })]
  answer a := do
    Query.check ((← Query.word 5 0) == 0x5445524D) Err.invalidAccountData
    Query.check ((← Query.word 5 8) == a.seq + 1) Err.invalidAccountData
  answers := 5
  answerFirst := 16
  record := do return ⟨← View.u64 0, ← View.u64 8⟩

/-! ### The second pass: one traded market -/

/-- The quote is for no more than the taker asked for and no worse than the limit, and "only reduce" holds: `had` is
what the taker has on the other side. -/
@[inline] def accept (buys onlyReduce : UInt64) (most limit price size had : UInt64) : Scalar Unit := do
  Scalar.require (0 < size && size ≤ most) Err.invalidAccountData
  Scalar.require (0 < price && price ≤ 1000000000000) Err.invalidAccountData
  Scalar.require (pick buys (pick (if price ≤ limit then 1 else 0) 1 0)
    (pick (if limit ≤ price then 1 else 0) 1 0) != 0) Err.invalidArgument
  Scalar.require (onlyReduce == 0 || size ≤ had) Err.invalidArgument

/-- What a fill gives: the market, both positions, both tallies and the two credits. -/
structure Filled where
  (book : Book) (a b : Position) (n k : Tally) (creditA creditB : UInt64)

/-- The quote `price`, `size` is checked and filled. `x` is the taker's position, `y` the maker's. -/
@[inline] def fillCalc (buys onlyReduce most limit price size : UInt64) (w : Market) (x y : Position) :
    Scalar Filled := do
  let status := (w.word0 >>> 32) &&& 0xFF
  let t : TradeStep.Terms :=
    { mark := w.mark, imBps := w.imBps, mmBps := w.mmBps, minMargin := w.minMargin, lendBps := w.word0 >>> 48
      active := isActive w.word0, feeBps := w.feeBps, maxContracts := w.maxContracts, maxMoveBps := w.maxMoveBps
      premium := w.feeBps != 0 }
  let m : Book :=
    ⟨⟨w.kL, w.cL, w.uL⟩, ⟨w.kS, w.cS, w.uS⟩, ⟨w.cash, w.insurance, w.owed, w.lent⟩, w.openLegs, w.fees, w.premium⟩
  Scalar.require (t.mark != 0 && status ≤ 1) Err.invalidAccountData
  let other : Settle.Side :=
    ⟨pick buys m.short.k m.long.k, pick buys m.short.contracts m.long.contracts, pick buys m.short.units m.long.units⟩
  let had ← TradeFill.worth other (pick buys x.short x.long)
  accept buys onlyReduce most limit price size had
  let (m, (a, n), (b, k)) ← TradeFill.fillTaker (buys != 0) t ⟨4, size, price⟩ m x y
  let creditA ← Settle.credit t.toTerms m.pool a.unpaid
  let creditB ← Settle.credit t.toTerms m.pool b.unpaid
  return ⟨m, a, b, n, k, creditA, creditB⟩

structure Stepped where
  (filled : Filled) (next : St)

/-- One traded market: the fill, and both tallies and credits added up. -/
def stepCalc (s : St) (o : Order) (q : Quote) (w : Market) (x y : Position) : Scalar Stepped := do
  let v ← fillCalc o.buys.toUInt64 o.onlyReduce.toUInt64 o.qty o.limit q.price q.size w x y
  let dT ← checkedAdd s.dT v.n.debt
  let fT ← checkedAdd s.fT v.n.freed
  let gT ← checkedAdd s.gT v.n.gets
  let pT ← checkedAdd s.pT v.n.pays
  let counts ← checkedAdd s.counts
    ((if v.n.needsInitial then 1 else 0) + (if v.k.needsInitial then 65536 else 0))
  let dM ← checkedAdd s.dM v.k.debt
  let fM ← checkedAdd s.fM v.k.freed
  let gM ← checkedAdd s.gM v.k.gets
  let pM ← checkedAdd s.pM v.k.pays
  let credT ← checkedAdd s.credT v.creditA
  let credM ← checkedAdd s.credM v.creditB
  return ⟨v, ⟨dT, fT, gT, pT, counts, dM, fM, gM, pM, s.slot, credT, credM⟩⟩

/-- A position record: in use, its side, the units and the numbers. -/
@[inline] def positionWords (x : Position) : LeanSVM.Writes :=
  .put 0 (1 + pick x.long 256 (pick x.short 512 0)) <| .put 48 (x.long + x.short) <|
  .put 56 x.entryK <| .put 64 x.unpaid <| .put 72 x.mm <| .put 80 x.im <| .put 88 x.lock .nil

@[inline] def bookWords (m : Book) : LeanSVM.Writes :=
  .put 320 m.long.contracts <| .put 336 m.long.units <| .put 328 m.short.contracts <| .put 344 m.short.units <|
  .put 360 m.pool.cash <| .put 368 m.pool.insurance <| .put 376 m.pool.owed <| .put 384 m.pool.lent <|
  .put 352 m.openLegs <| .put 400 m.fees <| .put 296 m.premium .nil

def perAnswer : PerAnswer 96 424 Market Position Order Quote Unit St Stepped where
  row := market
  position := position
  step s _ o q w x y := stepCalc s o q w x y
  next v := v.next
  marketWords v := bookWords v.filled.book
  takerWords v := positionWords v.filled.a
  makerWords v := positionWords v.filled.b

/-! ### The end -/

/-- Free money after the fills (`TradeFill.Purse.settled`). -/
@[inline] def settled (capital debt freed gets pays : UInt64) : Scalar UInt64 := do
  let p ← TradeFill.Purse.settled ⟨capital, 0, 0, 0, ⟨debt, freed, gets, pays, false⟩⟩
  return p.free

/-- Fill up the lock of one traded position from the free money (`TradeFill.topUp`). A record with nothing in it is
erased. -/
def topUp : TopUp 96 St Held Top where
  view := do return ⟨← View.u64 88, ← View.u64 72, ← View.u64 48, ← View.u64 64⟩
  compute maker s p := do
    let free := if maker then s.fM else s.fT
    let (purse, x) := TradeFill.topUp ⟨free, 0, 0, 0, ⟨0, 0, 0, 0, false⟩⟩ ⟨0, 0, 0, 0, p.mm, 0, p.lock⟩
    Scalar.pure ⟨x.lock, p.raw, p.unpaid, ⟨s.dT, if maker then s.fT else purse.free, s.gT, s.pT, s.counts, s.dM,
      if maker then purse.free else s.fM, s.gM, s.pM, s.slot, s.credT, s.credM⟩⟩
  next t := t.s
  words t := .put 88 t.lock .nil
  empty t := t.lock == 0 && t.raw == 0 && t.unpaid == 0

/-- One side, after all fills (`TradeFill.Purse.check`). `need`: how many of its fills need initial margin. `stale`:
1 if one of its markets has no young price. -/
@[inline] def check (need gets pays stale free locked allMm allIm credit : UInt64) : Scalar Unit :=
  TradeFill.Purse.check ⟨free, locked, allMm, allIm, ⟨0, 0, gets, pays, need != 0⟩⟩ (stale == 0) credit

/-- Both sides are settled, the locks are filled up, both are checked, and the header of each portfolio gets its free
money and its three sums over the records. -/
def atEnd : AtEnd 96 Read Held Unit St Top Sums where
  settle s a _ := do
    let t ← settled a.capT s.dT s.fT s.gT s.pT
    let m ← settled a.capM s.dM s.fM s.gM s.pM
    return ⟨s.dT, t, s.gT, s.pT, s.counts, s.dM, m, s.gM, s.pM, s.slot, s.credT, s.credM⟩
  topUp := some topUp
  takerSums := [88, 72, 80]
  makerSums := [88, 72, 80]
  check s _ _ t m :=
    match t, m with
    | [lockT, mmT, imT], [lockM, mmM, imM] => do
      check (s.counts &&& 0xFFFF) s.gT s.pT ((s.counts >>> 32) &&& 1) s.fT lockT mmT imT s.credT
      check ((s.counts >>> 16) &&& 0xFFFF) s.gM s.pM ((s.counts >>> 33) &&& 1) s.fM lockM mmM imM s.credM
      return ⟨s.fT, lockT, mmT, imT, s.fM, lockM, mmM, imM⟩
    | _, _ => Scalar.pure ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  takerHead c := .put 104 c.capT <| .put 112 c.lockT <| .put 120 c.mmT <| .put 128 c.imT .nil
  makerHead c := .put 104 c.capM <| .put 112 c.lockM <| .put 120 c.mmM <| .put 128 c.imM .nil

/-- The whole operation. -/
def call : OfferCall 7 2 16 96 424 18 Read MarketAsk Position Order Quote Unit St Row Stepped Top Sums Held Market
    Position :=
  ⟨reads, asks, perAnswer, atEnd⟩

end Percolator.Core.Impl.TradeWithMatcher
