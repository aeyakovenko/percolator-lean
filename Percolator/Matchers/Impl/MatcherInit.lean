import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.TransactionHandler
import Percolator.Matchers.Impl.MatcherDsl

/-!
# Percolator.Matchers.Impl.MatcherInit

`InitPropAmm` as one declared handler. Accounts: `0: ctx (W, S)`, `1: owner (S)`. Instruction:
`[0, paused, nAllowed, pad, halfSpreadBps, impactBps, maxFillQty, market_0 .. market_7]`, the
numbers as `u64` from byte 4 on: 92 bytes. The first `nAllowed` market ids are not zero, the rest are.
-/

set_option autoImplicit false

namespace Percolator.Matcher.Dsl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent

/-- What one Init read: the parameters, the owner's key and the eight market slots. -/
structure InitView where
  paused        : UInt8
  count         : UInt8
  halfSpreadBps : UInt64
  impactBps     : UInt64
  maxFillQty    : UInt64
  owner         : Pubkey
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64

/-- Market slot `i`: a number that is not zero if the list is that long, and zero after its end. -/
@[inline] def marketQ (i count id : UInt64) : Query (Fin 2) 92 UInt64 := do
  Query.check ((decide (i < count)) == (id != 0)) PErr.invalidParams
  return id

@[inline] def initRead : Query (Fin 2) 92 InitView := do
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  Query.check ((← Query.lamports 0) != 0) Err.accountNotRentExempt
  Query.check ((← Query.tag 0 PropOff.magic) == 0) Err.accountAlreadyInitialized
  let paused ← Query.argByteAt 1
  let count ← Query.argByteAt 2
  let n := count.toUInt64
  let halfSpreadBps ← Query.arg 4
  let impactBps ← Query.arg 12
  let maxFillQty ← Query.arg 20
  Query.check ((← Query.ixLen) >= 92) Err.invalidInstructionData
  Query.check (n >= 1 && n <= MAX_LEGS) PErr.invalidParams
  Query.check (paused <= 1 && halfSpreadBps <= BPS_DEN && impactBps <= BPS_DEN && maxFillQty > 0)
    PErr.invalidParams
  let owner ← DslPubkeyQuery.readKey 1
  let m0 ← marketQ 0 n (← Query.arg 28)
  let m1 ← marketQ 1 n (← Query.arg 36)
  let m2 ← marketQ 2 n (← Query.arg 44)
  let m3 ← marketQ 3 n (← Query.arg 52)
  let m4 ← marketQ 4 n (← Query.arg 60)
  let m5 ← marketQ 5 n (← Query.arg 68)
  let m6 ← marketQ 6 n (← Query.arg 76)
  let m7 ← marketQ 7 n (← Query.arg 84)
  return ⟨paused, count, halfSpreadBps, impactBps, maxFillQty, owner, m0, m1, m2, m3, m4, m5, m6, m7⟩

/-- Every word of the new context. The header and the quote slots start at zero. -/
@[inline] def initFields (v : InitView) : LeanSVM.Writes :=
  Writes.nil
    |>.put 0 MAGIC_MRET.toUInt64
    |>.put 8 0 |>.put 16 0 |>.put 24 0 |>.put 32 0 |>.put 40 0 |>.put 48 0 |>.put 56 0 |>.put 64 0
    |>.put 72 0 |>.put 80 0 |>.put 88 0 |>.put 96 0 |>.put 104 0 |>.put 112 0 |>.put 120 0
    |>.put 128 0 |>.put 136 0
    |>.put 144 v.owner.w0 |>.put 152 v.owner.w1 |>.put 160 v.owner.w2 |>.put 168 v.owner.w3
    |>.put PropOff.halfSpreadBps v.halfSpreadBps
    |>.put PropOff.impactBps v.impactBps
    |>.put PropOff.maxFillQty v.maxFillQty
    |>.put PropOff.paused (v.paused.toUInt64 ||| (v.count.toUInt64 <<< 8))
    |>.put 208 v.m0 |>.put 216 v.m1 |>.put 224 v.m2 |>.put 232 v.m3
    |>.put 240 v.m4 |>.put 248 v.m5 |>.put 256 v.m6 |>.put 264 v.m7

@[inline] def initHandler (_now : UInt64) : Handler 1 (Fin 2) 92 InitView Unit where
  targets := fun _ => 0
  specs :=
    [(0, { writable := true, signer := true, owner := .program, minSize := PropOff.size,
           exactSize := some PropOff.size }),
     (1, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := initRead
  compute := fun _ _ => Query.Scalar.pure ()
  fields := fun _ v _ _ => initFields v
  event := fun v _ _ => ⟨10, v.count.toUInt64, v.halfSpreadBps, v.impactBps, v.maxFillQty⟩

end Percolator.Matcher.Dsl
