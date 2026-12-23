import Percolator.Core.Impl.AdminOpsDsl
import Percolator.Core.Impl.Portfolio

/-!
# ClearDeadLeg (`[13]`): close one position without a counterparty

Accounts: market, portfolio. Anybody may call. The position must be settled with its market (`entryK` is the market's
index), so no loss is open. In an active market it must be worth no contract; in a market that winds down any position
can be closed.
-/
namespace Percolator.Core.Impl.ClearPosition

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslBranch LeanSVM.Verify.DslMultiWrite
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

/-- The contracts of the position leave its side only if the market winds down. -/
@[inline] def closeOne : (Place × Mine × Numbers) → UInt64 → Scalar (Numbers × UInt64)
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
    let index ← cutIndex contracts units
    return (⟨contracts, units, openPositions, free, locked, mm, im⟩, index)

@[inline] def handler : VerifiedHandlerNEv 2 (Fin 2) 0 (Place × Mine × Numbers) (Numbers × UInt64) :=
  VerifiedHandlerNEv.mk2 0 1 [(0, marketSpec), (1, portfolioSpec)] [(0, 1)]
    (read := do
      Query.check ((← Query.ixLen) == 1) Err.invalidInstructionData
      Query.check ((← Query.size 0) == Market.size) Err.invalidAccountData
      Query.check ((← Query.size 1) == PflOff.size) Err.invalidAccountData
      let status ← Query.byte 0 Market.statusOff
      Query.check (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus
      let leg := PflOff.headerSize + (← findLegIdx2 (← Query.word 0 Market.marketIdOff)) * Leg.size
      Query.check (← Query.same (.field 1 (leg + Leg.marketOff)) (.account 0)) PErr.marketMismatch
      let word0 ← Query.word 1 leg
      let sideByte := (word0 >>> 8) &&& 0xFF
      Query.check (sideByte != SIDE_FLAT.toUInt64) PErr.invalidSide
      let side : UInt64 := if sideByte == SIDE_LONG.toUInt64 then 0 else 8
      Query.check ((← Query.word 1 (leg + Leg.entryKOff)) == (← Query.word 0 (Market.kLongOff + side)))
        PErr.stalePortfolioLeg
      let place : Place := ⟨leg, side, (← Query.word 1 (leg + Leg.posPnlOff)) == 0⟩
      let mine : Mine := ⟨word0, ← Query.word 1 (leg + Leg.rawBasisOff), ← Query.word 1 (leg + Leg.lockedMmOff),
        ← Query.word 1 (leg + Leg.cachedMmOff), ← Query.word 1 (leg + Leg.cachedImOff), status == STATUS_WINDDOWN⟩
      return (place, mine, ⟨← Query.word 0 (Market.oiLongOff + side), ← Query.word 0 (Market.rawBasisLongOff + side),
        ← Query.word 0 Market.activeLegsOff, ← Query.word 1 PortfolioHeader.capitalOff,
        ← Query.word 1 PortfolioHeader.totalLockedMmOff, ← Query.word 1 PortfolioHeader.totalMmOff,
        ← Query.word 1 PortfolioHeader.totalImOff⟩))
    (compute := closeOne)
    (f₁ := fun (p, _, _) _ (n, index) => Writes.nil
      |>.put (Market.oiLongOff + p.side) n.contracts |>.put (Market.rawBasisLongOff + p.side) n.units
      |>.put (Market.adlLongOff + p.side) index |>.put Market.activeLegsOff n.openPositions)
    (f₂ := fun (p, x, _) _ (n, _) =>
      let sums (w : Writes) := w
        |>.put PortfolioHeader.capitalOff n.free |>.put PortfolioHeader.totalLockedMmOff n.locked
        |>.put PortfolioHeader.totalMmOff n.mm |>.put PortfolioHeader.totalImOff n.im
        |>.put (p.leg + Leg.rawBasisOff) 0 |>.put (p.leg + Leg.cachedMmOff) 0
        |>.put (p.leg + Leg.cachedImOff) 0 |>.put (p.leg + Leg.lockedMmOff) 0
      condWrites p.empty
        (sums Writes.nil |>.put p.leg 0 |>.put (p.leg + Leg.marketIdOff) 0 |>.put (p.leg + Leg.marketOff) 0
          |>.put (p.leg + Leg.marketOff + 8) 0 |>.put (p.leg + Leg.marketOff + 16) 0
          |>.put (p.leg + Leg.marketOff + 24) 0 |>.put (p.leg + Leg.entryKOff) 0
          |>.put (p.leg + Leg.lastRefreshSlotOff) 0)
        (sums Writes.nil |>.put p.leg (x.word0 &&& ~~~((0xFF : UInt64) <<< 8))))
    (errAlias := PErr.aliasedAccounts)

/-- The entry: exactly these two accounts at the front. -/
def handle (input : Ptr) : SolanaM Unit := do
  let (mkt, pfl, ix, pid) ← LeanSVM.Verify.unpack2 input PErr.aliasedAccounts
  unroll_branch [handler, closeOne, cutIndex, marketSpec, portfolioSpec, matchLegAt2, findLegIdx2,
      LeanSVM.Verify.DslLoop.findMapList, LeanSVM.Verify.DslLoop.queryFail, LeanSVM.Verify.Query.branch,
      VerifiedHandlerNEv.mk2, VerifiedHandlerNEv.run, VerifiedHandlerNEv.toUpdateNEv, UpdateNEv.run, wordStoresN]
    (handler.run (pure 0) (Query.Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 mkt pfl) ix pid))

end Percolator.Core.Impl.ClearPosition
