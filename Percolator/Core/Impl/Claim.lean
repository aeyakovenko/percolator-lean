import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslArith
import Percolator.Records
import Percolator.Core.Impl.HandOn

/-! Core Op 17: anybody pays the gain of one closed position of a resolved market into its portfolio. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.Claim
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator

accounts Claim := mkt, pfl

/-- What Op 17 reads. -/
structure Seen where
  (base gain num den pool gains capital insurance buffer rewards : UInt64)
  (noInsuranceKey noBufferKey noRecipient : Bool)

/-- What it computes. -/
structure Paid where
  (gains capital : UInt64)
  home : Home

open Claim in
/-- Op 17. Data: `[17, place]`. The pay is the gain times the ratio, rounded down. The place is then empty.

The position holds no locked margin: a flat position never does (`pflMarginHeaderLedger`). -/
@[inline] def claim (_ : UInt64) : Handler 2 (Fin Claim.count) 2 Seen Paid where
  targets := fun i => if i = 0 then mkt else pfl
  specs := [(mkt, Rec.Market.account { writable := true }),
    (pfl, Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })]
  distinct := [(mkt, pfl), (pfl, mkt)]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 2) Err.invalidInstructionData
    let place ← argByteAt 1
    check (place.toUInt64 < MAX_LEGS) Err.invalidArgument
    let base := Rec.Portfolio.placeOff place.toUInt64
    check ((← Rec.Market.q.status mkt) == STATUS_RESOLVED) PErr.invalidStatus
    check (← same (Rec.Portfolio.q.dex pfl) (Rec.Market.q.dex mkt)) PErr.dexMismatch
    check ((← Rec.Leg.qAt.active pfl base) != 0) PErr.nonzeroState
    check (← same (Rec.Leg.qAt.market pfl base) (.account mkt)) PErr.marketMismatch
    check ((← Rec.Leg.qAt.side pfl base) == SIDE_FLAT && (← Rec.Leg.qAt.rawBasis pfl base) == 0 &&
      (← Rec.Leg.qAt.lockedMm pfl base) == 0) PErr.nonzeroState
    return ⟨base, ← Rec.Leg.qAt.posPnl pfl base, ← Rec.Market.q.resolvedNum mkt, ← Rec.Market.q.resolvedDen mkt,
      ← Rec.Market.q.realizedPool mkt, ← Rec.Market.q.totalPosPnl mkt, ← Rec.Portfolio.q.capital pfl,
      ← Rec.Market.q.insurance mkt, ← Rec.Market.q.buffer mkt, ← Rec.Market.q.rewardAccrued mkt,
      ← keyIsZero (Rec.Market.q.insuranceAuth mkt), ← keyIsZero (Rec.Market.q.bufferAuth mkt),
      ← keyIsZero (Rec.Market.q.rewardRecipient mkt)⟩
  compute := fun v _ => do
    let pay ← Scalar.mulDiv v.gain (if v.den == 0 then 0 else v.num) (if v.den == 0 then 1 else v.den)
    Scalar.require (pay <= v.pool) PErr.insufficientFunds
    let gains ← Scalar.sub v.gains v.gain
    let capital ← Scalar.add v.capital pay
    let home ← handOn gains (v.pool - pay) v.insurance v.buffer v.rewards (!v.noInsuranceKey) v.noBufferKey (!v.noRecipient)
    return ⟨gains, capital, home⟩
  fields := fun i v _ n =>
    if i = 0 then
      Rec.Market.set [.realizedPool n.home.pool, .totalPosPnl n.gains, .insurance n.home.insurance,
        .buffer n.home.buffer, .rewardAccrued n.home.rewards]
    else Rec.Portfolio.Put.writes (.capital n.capital)
      (Rec.Leg.initAt v.base ⟨0, 0, 0, 0, 0, Pubkey.zero, 0, 0, 0, 0, 0, 0⟩)
  event := fun v slot _ => ⟨17, slot, v.gain, 0, 0⟩

def claimEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly claim LeanSVM.getClockSlot 1 input

end Percolator.Core.Impl.Claim
