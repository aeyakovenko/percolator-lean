import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Core.Kernels
import Percolator.Core.Proofs.Records

/-! Core Op 22: the owner names the matcher that may trade for a portfolio. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.SetMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator
open Percolator.Core.Rec (Portfolio)

accounts SetMatcher := pfl, owner, ctx

open SetMatcher in
/-- Op 22: the owner names the matcher of a portfolio. The System program, whose key is zero, is nobody. -/
@[inline] def setMatcher (_ : UInt64) : Handler 1 (Fin SetMatcher.count) 1 Pubkey Unit where
  targets := fun _ => pfl
  specs := [(pfl, Portfolio.accountOf PflOff.size { writable := true }), (owner, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Portfolio.q.owner pfl) (.account owner)) PErr.ownerMismatch
    readKey ctx
  compute := fun _ _ => Pure.pure ()
  fields := fun _ matcher _ _ => Portfolio.set [.matcherCtx matcher]
  event := fun _ slot _ => ⟨22, slot, 0, 0, 0⟩

def setMatcherEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly setMatcher Kernels.getClockSlot 1 input

end Percolator.Core.Impl.SetMatcher
