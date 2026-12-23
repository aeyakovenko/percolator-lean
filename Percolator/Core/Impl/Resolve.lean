import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import Percolator.Records
import Percolator.Core.Impl.HandOn

/-! Core Op 16: anybody resolves a market that is winding down and has no position left. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.Resolve
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator

accounts Resolve := mkt

/-- What Op 16 reads. -/
structure Seen where
  (reserved : UInt8) (maxFrontBps : UInt16)
  (gains pool insurance buffer rewards : UInt64)
  (noInsuranceKey noBufferKey noRecipient : Bool)

open Resolve in
/-- Op 16. The payout ratio is fixed here: (money in the pool, at most all gains) over (all gains). -/
@[inline] def resolve (_ : UInt64) : Handler 1 (Fin Resolve.count) 1 Seen Home where
  targets := fun _ => mkt
  specs := [(mkt, Rec.Market.account { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Rec.Market.q.status mkt) == STATUS_WINDDOWN) PErr.invalidStatus
    check ((← Rec.Market.q.oiLong mkt) == 0 && (← Rec.Market.q.oiShort mkt) == 0 &&
      (← Rec.Market.q.rawBasisLong mkt) == 0 && (← Rec.Market.q.rawBasisShort mkt) == 0 &&
      (← Rec.Market.q.activeLegs mkt) == 0) PErr.nonzeroState
    -- the first word holds the marker, `status`, `reserved` and `maxFrontBps`; a store of it keeps the last two
    let first ← word mkt 0
    return ⟨← Rec.Market.q.reserved mkt, (first >>> 48).toUInt16, ← Rec.Market.q.totalPosPnl mkt,
      ← Rec.Market.q.realizedPool mkt, ← Rec.Market.q.insurance mkt, ← Rec.Market.q.buffer mkt,
      ← Rec.Market.q.rewardAccrued mkt, ← keyIsZero (Rec.Market.q.insuranceAuth mkt),
      ← keyIsZero (Rec.Market.q.bufferAuth mkt),
      ← keyIsZero (Rec.Market.q.rewardRecipient mkt)⟩
  compute := fun v _ =>
    handOn v.gains v.pool v.insurance v.buffer v.rewards (!v.noInsuranceKey) v.noBufferKey (!v.noRecipient)
  fields := fun _ v _ h => Rec.Market.set
    [.header STATUS_RESOLVED v.reserved v.maxFrontBps, .insFronted 0,
      .resolvedNum (if v.pool < v.gains then v.pool else v.gains), .resolvedDen v.gains, .realizedPool h.pool,
      .insurance h.insurance, .buffer h.buffer, .rewardAccrued h.rewards]
  event := fun v slot _ => ⟨16, slot, v.gains, 0, 0⟩

def resolveEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly resolve LeanSVM.getClockSlot 1 input

end Percolator.Core.Impl.Resolve
