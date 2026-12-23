import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerCloses
import Percolator.Core.Kernels
import Percolator.Core.Records

/-! Core Op 19: the owner closes an empty portfolio and gets its lamports. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.ClosePortfolio
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator
open Percolator.Core.Rec (Portfolio)

accounts ClosePortfolio := pfl, owner

/-- Where place `j` of a portfolio starts: the places follow the header. -/
@[inline] def placeAt (j : Nat) : UInt64 := Rec.Portfolio.size + Rec.Leg.size * UInt64.ofNat j
/-- Every one of the `MAX_LEGS` places of the portfolio is empty. -/
@[inline] def noPlaceTaken {ι : Type} {l : Nat} (i : ι) : Query ι l Bool := do
  let p0 ← Rec.Leg.qAt.active i (placeAt 0)
  let p1 ← Rec.Leg.qAt.active i (placeAt 1)
  let p2 ← Rec.Leg.qAt.active i (placeAt 2)
  let p3 ← Rec.Leg.qAt.active i (placeAt 3)
  let p4 ← Rec.Leg.qAt.active i (placeAt 4)
  let p5 ← Rec.Leg.qAt.active i (placeAt 5)
  let p6 ← Rec.Leg.qAt.active i (placeAt 6)
  let p7 ← Rec.Leg.qAt.active i (placeAt 7)
  return p0 == 0 && p1 == 0 && p2 == 0 && p3 == 0 && p4 == 0 && p5 == 0 && p6 == 0 && p7 == 0

open ClosePortfolio in
/-- Op 19: the owner closes an empty portfolio and gets its lamports. -/
@[inline] def closePortfolioBase (_ : UInt64) : Handler 1 (Fin ClosePortfolio.count) 1 Unit Unit where
  targets := fun _ => pfl
  specs := [(pfl, Portfolio.accountOf PflOff.size { writable := true }), (owner, { signer := true, writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Portfolio.q.owner pfl) (.account owner)) PErr.ownerMismatch
    check ((← Portfolio.q.capital pfl) == 0 && (← Portfolio.q.totalLockedMm pfl) == 0 &&
      (← Portfolio.q.totalMm pfl) == 0 && (← Portfolio.q.totalIm pfl) == 0) PErr.nonzeroState
    check (← noPlaceTaken pfl) PErr.nonzeroState
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨19, slot, 0, 0, 0⟩

@[inline] def closePortfolio (now : UInt64) : Handler 1 (Fin ClosePortfolio.count) 1 Unit Unit :=
  (closePortfolioBase now).closes 0 ClosePortfolio.owner

def closePortfolioEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly closePortfolio Kernels.getClockSlot 1 input

end Percolator.Core.Impl.ClosePortfolio
