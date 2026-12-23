import LeanSVM.Verify.DslIxSysvar
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.Memory
import Percolator.Layout

/-!
# Checks on which account was passed
-/
set_option autoImplicit false

namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

/-- 0 exactly if the two keys are the same. Without a branch for each word: the certifier refuses that. -/
@[inline] def keyDiff (a b : Pubkey) : UInt64 :=
  (a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3)

/-- Account `i` is neither SPL Token nor Token-2022. -/
@[inline] def requireNotTokenProgram {ι : Type} {l : Nat} (i : ι) : Query ι l Unit := do
  let k ← LeanSVM.Verify.DslPubkeyQuery.readKey i
  Query.check (keyDiff k splTokenProgId != 0) Err.invalidArgument
  Query.check (keyDiff k splToken2022ProgId != 0) Err.invalidArgument

/-- Account `i` is the instructions sysvar. -/
@[inline] def requireInstructionsSysvar {ι : Type} {l : Nat} (i : ι) : Query ι l Unit := do
  let k ← LeanSVM.Verify.DslPubkeyQuery.readKey i
  Query.check (k.w0 == DslIxSysvar.sysvarInstructionsId.w0) Err.invalidArgument
  Query.check (k.w1 == DslIxSysvar.sysvarInstructionsId.w1) Err.invalidArgument
  Query.check (k.w2 == DslIxSysvar.sysvarInstructionsId.w2) Err.invalidArgument
  Query.check (k.w3 == DslIxSysvar.sysvarInstructionsId.w3) Err.invalidArgument

end Percolator.Core.Impl
