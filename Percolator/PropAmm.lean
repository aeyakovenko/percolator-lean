import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.StepHandler
import Percolator.PropAmm.Quote

/-!
# The PropAMM as declared handlers

Each op takes exactly its accounts.
-/
set_option autoImplicit false

namespace Percolator.PropAmm
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.StepHandler Percolator

def paused : UInt64 := 200

/-- With these settings the quote's `quantity * impact + half-spread` fits in 64 bits, whatever is asked. -/
@[inline] def quoteFits (halfSpread impact maxFill : UInt64) : Bool :=
  impact == 0 || maxFill <= (0xFFFFFFFFFFFFFFFF - halfSpread) / impact

/-! ### Op 1 `UpdatePropAmm`: `context` (writable), `owner` (signer) -/

@[inline] def contextSpec {n : Nat} : AccountSpec (Fin (n + 1)) := Context.accountOf contextSize { writable := true }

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

/-! ### Op 2 `PropAmmQuote`: `context` (writable), `maker`, the instructions account, no signer

The data is a `MatcherRequest`. Core also passes the maker's portfolio and the instructions account; this matcher reads neither. -/

structure Quoting where
  (number count : UInt64)

@[inline] def quoteHandler : Handler 1 (Fin 3) 64 Quoting Quoting where
  targets := fun _ => 0
  specs := [(0, contextSpec), (1, {}), (2, {})]
  read := do
    Query.check ((← Context.q.paused 0) == 0) paused
    let count := (← Query.argByteAt 1).toUInt64
    Query.check (1 <= count && count <= 8 && MatcherHead.size + count * MatcherAt.size <= (← Query.ixLen))
      Err.invalidInstructionData
    let halfSpread ← Context.q.halfSpreadBps 0
    let impact ← Context.q.impactBps 0
    let maxFill ← Context.q.maxFillQty 0
    Query.check (halfSpread <= BPS_DEN && maxFill > 0) PErr.invalidParams
    Query.check (quoteFits halfSpread impact maxFill) PErr.invalidParams
    return ⟨← Query.arg 8, count⟩
  compute := fun r _ => Pure.pure r
  -- the number that the answer carries; the loop then answers the asks
  fields := fun _ _ _ r => Context.set [.header 0, .seq r.number]
  event := fun _ now _ => ⟨2, now, 0, 0, 0⟩

/-- The handler with its loop over the asks. -/
@[inline, dsl_unroll] def quoteSteps : UInt64 → Handler 1 (Fin 3) 64 Quoting Quoting :=
  withLoop (fun _ => quoteHandler) (quoteLoop 0 Quoting.count)

def quoteEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry quoteSteps getClockSlot PErr.aliasedAccounts input

/-! ### Dispatch -/

def rows : CheckedDispatch.OpcodeRows :=
  [(1, CheckedDispatch.exactly 2 updateEntry), (2, CheckedDispatch.exactly 3 quoteEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end Percolator.PropAmm
