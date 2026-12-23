import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerCloses
import Percolator.Core.Kernels
import Percolator.Core.Proofs.Records

/-! Core Op 19: the owner closes an empty portfolio and gets its lamports. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.ClosePortfolio
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator
open Percolator.Core.Rec (Portfolio)

accounts ClosePortfolio := pfl, owner

/-- Every place of the portfolio is empty. -/
@[inline] def noPlaceTaken {ι : Type} {l : Nat} (i : ι) : Query ι l Bool := do
  let a ← byte i 144
  let b ← byte i 248
  let c ← byte i 352
  let d ← byte i 456
  let e ← byte i 560
  let f ← byte i 664
  let g ← byte i 768
  let h ← byte i 872
  return a == 0 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0 && g == 0 && h == 0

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
