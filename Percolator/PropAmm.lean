import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.StepHandler
import Percolator.PropAmm.Quote
import Percolator.ZeroAt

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

/-! ### Op 0 `InitPropAmm`: `context` (writable, signer), `owner` (signer)

The context signs, so nobody can take it between its creation and this instruction. -/

/-- A fresh account of this program. -/
@[inline] def freshSpec : AccountSpec (Fin 2) :=
  { writable := true, signer := true, owner := .program, minSize := contextSize, exactSize := some contextSize,
    tag := some (0, 0), errTag := Err.accountAlreadyInitialized }

/-- Market slot `i`: a number that is not zero if the list is that long, and zero after its end. -/
@[inline] def marketSlot (i count id : UInt64) : Query (Fin 2) 92 UInt64 := do
  Query.check ((decide (i < count)) == (id != 0)) PErr.invalidParams
  return id

@[inline] def initHandler : Handler 1 (Fin 2) 92 Context Context where
  targets := fun _ => 0
  specs := [(0, freshSpec), (1, { signer := true })]
  read := do
    let paused ← Query.argByteAt 1
    let allowedCount ← Query.argByteAt 2
    let count := allowedCount.toUInt64
    let halfSpread ← Query.arg 4
    let impact ← Query.arg 12
    let maxFill ← Query.arg 20
    Query.check (1 <= count && count <= 8) PErr.invalidParams
    Query.check (paused <= 1 && halfSpread <= BPS_DEN && impact <= BPS_DEN && maxFill > 0) PErr.invalidParams
    Query.check (quoteFits halfSpread impact maxFill) PErr.invalidParams
    let owner ← readKey 1
    let market0 ← marketSlot 0 count (← Query.arg 28)
    let market1 ← marketSlot 1 count (← Query.arg 36)
    let market2 ← marketSlot 2 count (← Query.arg 44)
    let market3 ← marketSlot 3 count (← Query.arg 52)
    let market4 ← marketSlot 4 count (← Query.arg 60)
    let market5 ← marketSlot 5 count (← Query.arg 68)
    let market6 ← marketSlot 6 count (← Query.arg 76)
    let market7 ← marketSlot 7 count (← Query.arg 84)
    return { status := 0, seq := 0, owner := owner, halfSpreadBps := halfSpread, impactBps := impact,
             maxFillQty := maxFill, paused := paused, allowedCount := allowedCount, unused1 := 0, unused2 := 0,
             unused3 := 0, market0 := market0, market1 := market1, market2 := market2, market3 := market3,
             market4 := market4, market5 := market5, market6 := market6, market7 := market7,
             maxAge := 0, maxConfBps := 0, staleCentiBps := 0, adapterProg := owner }
  compute := fun r _ => Pure.pure r
  -- the 16 words of the quotes, then the settings with the marker
  fields := fun _ _ _ r => zeroAt 16 16 (by decide) <| Context.init r
  event := fun _ _ _ => ⟨0, 0, 0, 0, 0⟩

def initEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry (fun _ => initHandler) getClockSlot PErr.aliasedAccounts input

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

The data is a `MatcherRequest`. Core also passes the maker's portfolio and the instructions account; this matcher
reads neither. -/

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
  [(0, CheckedDispatch.exactly 2 initEntry), (1, CheckedDispatch.exactly 2 updateEntry), (2, CheckedDispatch.exactly 3 quoteEntry)]

def entry (input : Ptr) : SolanaM Unit :=
  unroll_entry [LeanSVM.Verify.CheckedDispatch.dispatchRows, LeanSVM.Verify.CheckedDispatch.selectOp]
    (CheckedDispatch.dispatchRows rows PErr.invalidInstruction input)

end Percolator.PropAmm
