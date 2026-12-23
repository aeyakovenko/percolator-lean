import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import Percolator.PropAmm.Records

/-!
# The PropAMM as declared handlers (`percolator-lean#278`)

Each op takes exactly its accounts.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery Percolator

/-- With these settings the quote's `quantity * impact + half-spread` fits in 64 bits, whatever is asked. -/
@[inline] def quoteFits (halfSpread impact maxFill : UInt64) : Bool :=
  impact == 0 || maxFill <= (0xFFFFFFFFFFFFFFFF - halfSpread) / impact

/-! ### Op 1 `UpdatePropAmm`: `context` (writable), `owner` (signer) -/

@[inline] def contextSpec : AccountSpec (Fin 2) := Context.accountOf contextSize { writable := true }

structure Update where
  (paused allowedCount unused1 unused2 : UInt8)
  unused3 : UInt32
  (halfSpread impact maxFill : UInt64)

@[inline] def updateHandler : Handler 1 (Fin 2) 28 Update Update where
  targets := fun _ => 0
  specs := [(1, { signer := true }), (0, contextSpec)]
  read := do
    Query.check (← Query.same (.account 1) (Context.q.owner 0)) PErr.ownerMismatch
    let paused ← Query.argByteAt 1
    Query.check (paused <= 1) PErr.invalidParams
    let halfSpread ← Query.arg 4
    let impact ← Query.arg 12
    let maxFill ← Query.arg 20
    Query.check (halfSpread <= BPS_DEN && impact <= BPS_DEN && maxFill > 0) PErr.invalidParams
    Query.check (quoteFits halfSpread impact maxFill) PErr.invalidParams
    return ⟨paused, ← Context.q.allowedCount 0, ← Context.q.unused1 0, ← Context.q.unused2 0, ← Context.q.unused3 0,
      halfSpread, impact, maxFill⟩
  compute := fun r _ => Pure.pure r
  fields := fun _ _ _ r =>
    Context.set [.halfSpreadBps r.halfSpread, .impactBps r.impact, .maxFillQty r.maxFill,
      .word25 r.paused r.allowedCount r.unused1 r.unused2 r.unused3]
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

def updateEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => updateHandler) getClockSlot PErr.aliasedAccounts input

/-! ### Dispatch -/

def rows : CheckedDispatch.OpcodeRows := [(1, CheckedDispatch.exactly 2 updateEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end Percolator.PropAmm
