import Percolator.Records
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslLoop
import LeanSVM.Verify.DslArith
import LeanSVM.Verify.DslMultiWrite
import Percolator.Core.Impl.Portfolio

/-!
# ClearDeadLeg (`[13]`): close one position without a counterparty

Accounts: market, portfolio. Anybody may call. The position must be settled with its market (`entryK` is the market's
index), so no loss is open. In an active market it must be worth no contract; in a market that winds down any position
can be closed.
-/
namespace Percolator.Core.Impl.ClearPosition

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch LeanSVM.Verify.DslLoop LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core.Impl Percolator.Core.Impl.Portfolio

/-- Where the position and its side of the market stand. -/
structure Place where
  /-- Start of the position in the portfolio. -/
  leg : UInt64
  /-- In a market, every number of the short side stands 8 bytes behind the same number of the long side. -/
  side : UInt64
  /-- No unpaid gain: nothing is left of the position. -/
  empty : Bool

/-- The numbers that change. -/
structure Numbers where
  (contracts units openPositions free locked mm im : UInt64)

/-- The position's own numbers. `word0` holds its side in byte 1. -/
structure Mine where
  (word0 units locked mm im : UInt64)
  windsDown : Bool

/-- Place `i` is in use and has the market's number. -/
@[inline] def isPlace (mid i : UInt64) : Query (Fin 2) 0 Bool := do
  let leg := Rec.Portfolio.size + i * Rec.Leg.size
  Query.branch ((← Query.byte 1 (leg + Rec.Leg.activeOff)) != 0)
    (do return (← Query.word 1 (leg + Rec.Leg.marketIdOff)) == mid)
    (Query.pure false)
/-- The place of the position in the market with this number. -/
@[inline] def findPlace (mid : UInt64) : Query (Fin 2) 0 UInt64 :=
  findMapList (isPlace mid) id (queryFail PErr.legNotFound) [0, 1, 2, 3, 4, 5, 6, 7]

/-- The contracts of the position leave its side only if the market winds down. -/
@[inline] def closeOne : (Place × Mine × Numbers) → UInt64 → Scalar Numbers
  | (_, x, n), _ => do
    let held ← Scalar.ite (n.units ≤ n.contracts) (Scalar.pure x.units) (mulDivFloor x.units n.contracts n.units)
    Scalar.require (x.windsDown || held == 0) PErr.nonzeroOi
    let contracts ← checkedSub n.contracts held
    let units ← checkedSub n.units x.units
    let openPositions ← checkedSub n.openPositions 1
    let free ← checkedAdd n.free x.locked
    let locked ← checkedSub n.locked x.locked
    let mm ← checkedSub n.mm x.mm
    let im ← checkedSub n.im x.im
    return ⟨contracts, units, openPositions, free, locked, mm, im⟩

@[inline] def handler : VerifiedHandlerNEv 2 (Fin 2) 0 (Place × Mine × Numbers) Numbers :=
  VerifiedHandlerNEv.mk2 0 1 [(0, Rec.Market.account { writable := true }),
      (1, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })] [(0, 1)]
    (read := do
      Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
      let status ← Query.byte 0 Rec.Market.statusOff
      Query.check (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus
      let leg := Rec.Portfolio.size + (← findPlace (← Query.word 0 Rec.Market.marketIdOff)) * Rec.Leg.size
      Query.check (← Query.same (.field 1 (leg + Rec.Leg.marketOff)) (.account 0)) PErr.marketMismatch
      let word0 ← Query.word 1 leg
      let sideByte := (word0 >>> 8) &&& 0xFF
      Query.check (sideByte != SIDE_FLAT.toUInt64) PErr.invalidSide
      let side : UInt64 := if sideByte == SIDE_LONG.toUInt64 then 0 else 8
      Query.check ((← Query.word 1 (leg + Rec.Leg.entryKOff)) == (← Query.word 0 (Rec.Market.kLongOff + side)))
        PErr.stalePortfolioLeg
      let place : Place := ⟨leg, side, (← Query.word 1 (leg + Rec.Leg.posPnlOff)) == 0⟩
      let mine : Mine := ⟨word0, ← Query.word 1 (leg + Rec.Leg.rawBasisOff), ← Query.word 1 (leg + Rec.Leg.lockedMmOff),
        ← Query.word 1 (leg + Rec.Leg.cachedMmOff), ← Query.word 1 (leg + Rec.Leg.cachedImOff),
        status == STATUS_WINDDOWN⟩
      return (place, mine, ⟨← Query.word 0 (Rec.Market.oiLongOff + side),
        ← Query.word 0 (Rec.Market.rawBasisLongOff + side),
        ← Query.word 0 Rec.Market.activeLegsOff, ← Query.word 1 Rec.Portfolio.capitalOff,
        ← Query.word 1 Rec.Portfolio.totalLockedMmOff, ← Query.word 1 Rec.Portfolio.totalMmOff,
        ← Query.word 1 Rec.Portfolio.totalImOff⟩))
    (compute := closeOne)
    (f₁ := fun (p, _, _) _ n => Writes.nil
      |>.put (Rec.Market.oiLongOff + p.side) n.contracts |>.put (Rec.Market.rawBasisLongOff + p.side) n.units
      |>.put Rec.Market.activeLegsOff n.openPositions)
    (f₂ := fun (p, x, _) _ n =>
      let sums (w : Writes) := w
        |>.put Rec.Portfolio.capitalOff n.free |>.put Rec.Portfolio.totalLockedMmOff n.locked
        |>.put Rec.Portfolio.totalMmOff n.mm |>.put Rec.Portfolio.totalImOff n.im
        |>.put (p.leg + Rec.Leg.rawBasisOff) 0 |>.put (p.leg + Rec.Leg.cachedMmOff) 0
        |>.put (p.leg + Rec.Leg.cachedImOff) 0 |>.put (p.leg + Rec.Leg.lockedMmOff) 0
      condWrites p.empty
        (sums Writes.nil |>.put p.leg 0 |>.put (p.leg + Rec.Leg.marketIdOff) 0 |>.put (p.leg + Rec.Leg.marketOff) 0
          |>.put (p.leg + Rec.Leg.marketOff + 8) 0 |>.put (p.leg + Rec.Leg.marketOff + 16) 0
          |>.put (p.leg + Rec.Leg.marketOff + 24) 0 |>.put (p.leg + Rec.Leg.entryKOff) 0)
        (sums Writes.nil |>.put p.leg (x.word0 &&& ~~~((0xFF : UInt64) <<< 8))))
    (errAlias := PErr.aliasedAccounts)

/-- The entry: exactly these two accounts. -/
def handle (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly handler LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.Core.Impl.ClearPosition
