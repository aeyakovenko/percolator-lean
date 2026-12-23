import Percolator.Core.Impl.TakeoverProgram
import Percolator.Core.Impl.TradeWithMatcherPointers

/-!
# Op 15, as compiled

Written by hand for the compiler. Each calculation here copies what it needs into its room on the stack and does what
its plain twin in `TakeoverProgram` says; nothing in here has to be read.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslGenericEntry
open LeanSVM.Verify.OfferCall Percolator
open Percolator.Core.Impl.TradeFill (Position Book)
open Percolator.Core.Impl.TradeRecords (MarketAsk positionOf upToDate creditOf isActive)
open Percolator.Core.Impl.TradeWithMatcher (w p positionAt marketAt putPosition)

@[inline] instance : InMemory Read :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capL, x.lockL, x.mmL, x.imL, x.len))
    (fun (a, b, c, d, e, f, g, h, i) => ⟨a, b, c, d, e, f, g, h, i⟩) (fun _ => rfl)
@[inline] instance : InMemory St :=
  InMemory.iso (fun x => (x.capT, x.lockT, x.mmT, x.imT, x.capL, x.lockL, x.mmL, x.imL, x.gains, x.other, x.slot,
      x.flags))
    (fun (a, b, c, d, e, f, g, h, i, j, k, l) => ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩) (fun _ => rfl)

/-- `takeCalc`. Words of the input: 0.. the market, 20.. the taker's record, 30.. the loser's, 40.. the market's terms,
50 its last slot, 51 staleness, 52 the fee, 53 what is asked, 60.. the carried state. -/
@[inline, dsl_unroll] def takeWords (i o : Ptr) : SolanaM Unit := do
  let m ← marketAt i
  let y ← positionAt i 20
  let x ← positionAt i 30
  let v ← (takeCalc (← w i 70) (← w i 53) (← w i 71) (← w i 68) (← w i 69) (← w i 60) (← w i 61) (← w i 62)
    (← w i 63) (← w i 64) (← w i 65) (← w i 66) (← w i 67) (← w i 50) (← w i 51) (← w i 52) m y x).run
  p o 0 v.book.long.contracts; p o 1 v.book.long.units; p o 2 v.book.short.contracts; p o 3 v.book.short.units
  p o 4 v.book.pool.cash; p o 5 v.book.pool.insurance; p o 6 v.book.pool.owed; p o 7 v.book.pool.lent
  p o 8 v.book.openLegs; p o 9 v.book.fees; p o 10 v.book.premium
  putPosition o 20 v.y; putPosition o 30 v.x
  p o 40 v.freeT; p o 41 v.freeL

@[inline, dsl_unroll] def askCalc (i o : Ptr) : SolanaM Unit := do
  let m : MarketAsk := ⟨← w i 0, ⟨← w i 1, ← w i 2, ← w i 3⟩, ⟨← w i 4, ← w i 5, ← w i 6⟩, ← w i 7, ← w i 8,
    ← w i 9, ← w i 10, ← w i 11, ← w i 12, ← w i 13, ← w i 14, ← w i 15, ← w i 16, ← w i 17⟩
  let x ← positionAt i 20
  let y ← positionAt i 27
  let (gains, other, flags) ←
    (lookCalc (← w i 34) (← w i 35) (← w i 36) (← w i 37) (← w i 38) (← w i 39) (← w i 40) m x y).run
  p o 0 gains; p o 1 other; p o 2 flags

@[noinline] def askF (i o : Ptr) : SolanaM Unit :=
  unroll_entry_flat [askCalc, asks, w, p, positionAt, positionOf, lookCalc, noPayableGain, upToDate,
    TradeRecords.sideOf, creditOf, Settle.credit, Settle.poolFunds, Settle.plus, isActive, TradeFill.pick,
    Portfolio.young, Settle.excess, Settle.contractsOf, Settle.marginFor, Settle.shareOfValue, Settle.shareDown,
    DslArith.bpsCeil, DslArith.bpsFloor, DslArith.mulDivCeil, DslArith.mulDivFloor, DslArith.checkedAdd,
    DslArith.checkedSub, Settle.least, Settle.greatest, Settle.most] (askCalc i o)

@[inline, dsl_unroll] def askWork (room run leg data pt pm _at : Ptr) : SolanaM Unit := do
  copyWords data room
    [(8, 0), (304, 8), (320, 16), (336, 24), (312, 32), (328, 40), (344, 48), (360, 56), (368, 64), (376, 72),
     (384, 80), (280, 88), (208, 96), (216, 104), (256, 112), (0, 120), (288, 128), (264, 136)]
  copyWords pt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords pm room [(0, 216), (48, 224), (56, 232), (64, 240), (72, 248), (80, 256), (88, 264)]
  copyWords run room [(96, 272), (128, 280), (272, 296), (256, 304), (264, 312), (280, 320)]
  storeU64 room 288 (← loadU64 leg 0)
  askF room (room + 352)
  copyWords (room + 352) run [(0, 256), (8, 264), (16, 280)]

@[noinline] def askOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [askBody, askWork, copyWords, zeroAt, stackSize, findAt, legAt]
    (askBody call askWork acc firstT firstM run i)

@[noinline] def calcF (i o : Ptr) : SolanaM Unit := unroll_entry_flat [takeWords, takeCalc, w, p, marketAt,
    positionAt, positionOf, putPosition, TradeRecords.termsOf, TradeRecords.bookOf, isActive, TradeFill.pick,
    Portfolio.young, DslArith.checkedAdd, DslArith.checkedSub, DslArith.mulDivCeil, DslArith.mulDivFloor,
    DslArith.bpsCeil, DslArith.bpsFloor, Settle.credit, Settle.poolFunds, Settle.plus,
    TradeFill.fill, TradeFill.place, TradeFill.worth, TradeFill.pickPosition, TradeFill.pickTally,
    Settle.setMargins, Settle.marginFor, Settle.greatest, Settle.shareOfValue, Settle.contractsOf,
    Settle.payGains, Settle.collect, Settle.settle, Settle.shareUp, Settle.shareDown, Settle.least, Settle.excess,
    Settle.most, TradeMoney.pay, TradeMoney.split, TradeMoney.Split.charged, TradeMoney.Split.takenOff,
    TradeStep.movePremium, TradeSides.move, TradeBook.bookBoth, TradeBook.payBoth, TradeBook.book,
    Takeover.takeOver, Takeover.allowed, Takeover.smallestPiece, Takeover.needed, Takeover.taken, Takeover.feeFor,
    Takeover.enoughFor, Takeover.contractsFor, Takeover.rounding, TradeFill.fillTaker, TradeFill.Purse.add,
    TradeFill.Purse.settled, TradeFill.Purse.check, TradeFill.topUp] (takeWords i o)

@[inline, dsl_unroll] def stepWork (room run leg _ans d rt rm : Ptr) : SolanaM Unit := do
  copyWords d room
    [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96), (384, 104),
    (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352), (232, 368),
    (248, 376), (240, 384), (288, 400), (264, 408)]
  copyWords d room [(224, 416)]
  copyWords rt room [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)]
  copyWords rm room [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)]
  storeU64 room 424 (← loadU64 leg 0)
  copyWords run room [(192, 480), (200, 488), (208, 496), (216, 504), (224, 512), (232, 520), (240, 528), (248, 536),
    (256, 544), (264, 552), (272, 560), (280, 568)]
  let out := room + 576
  calcF room out
  copyWords out d
    [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
    (80, 296)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  copyWords out run [(320, 192), (328, 224)]
  storeU64 run 280 ((← loadU64 run 280) + 1)

@[noinline] def stepOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [stepBody, stepWork, copyWords, addWords, zeroAt, stackSize, placeAt, findAt, legAt]
    (stepBody call stepWork acc firstT firstM run i)

def askLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    askOne acc firstT firstM run i
    askLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def stepLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    stepOne acc firstT firstM run i
    stepLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

@[noinline] def topOne (acc firstT firstM run i : UInt64) : SolanaM Unit :=
  unroll_reached call [topBody, topOneRun, legAt, findAt, InMemory.load, InMemory.store, InMemory.size]
    (topBody topUp call acc firstT firstM run i)

def topLoop (acc firstT firstM run i : UInt64) : SolanaM Unit := do
  if h : i ≥ 16 then return ()
  else
    if i ≥ (← loadU64 run 16) then return ()
    topOne acc firstT firstM run i
    topLoop (← AccountView.nextCursor acc) firstT firstM run (i + 1)
termination_by (16 - i).toNat
decreasing_by exact PassedWalk.up h

def entry (input : Ptr) : SolanaM Unit :=
  unroll_reached call [mainDirect, mainWith, zeroAt, stackSize, words, LeanSVM.Verify.PassedWalk.sumAll,
      LeanSVM.Verify.PassedWalk.saveKeys, InMemory.load, InMemory.store, InMemory.size]
    (mainDirect call askLoop stepLoop topLoop 960 LeanSVM.getClockSlot input)

end Percolator.Core.Impl.TakeoverProgram
