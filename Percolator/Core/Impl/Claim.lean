import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.DslArith
import Percolator.Core.Records
import Percolator.Core.Impl.HandOn

/-! Core Op 17: anybody pays the gain of one closed position of a resolved market into its portfolio. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.Claim
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator
open Percolator.Core.Rec (Market Portfolio Leg)

accounts Claim := mkt, pfl

/-- Where place `j` of a portfolio starts: the places follow the header. -/
@[inline] def placeAt (j : UInt64) : UInt64 := Portfolio.size + Leg.size * j

/-- What Op 17 reads. -/
structure Seen where
  (base gain num den pool gains capital insurance buffer rewards : UInt64)
  (noInsuranceKey noBufferKey : Bool)

/-- What it computes. -/
structure Paid where
  (gains capital : UInt64)
  home : Home

open Claim in
/-- Op 17. Data: `[17, place]`. The pay is the gain times the ratio, rounded down. The place is then empty.

The position holds no locked margin: a flat position never does (`pflMarginHeaderLedger`). -/
@[inline] def claim (_ : UInt64) : Handler 2 (Fin Claim.count) 2 Seen Paid where
  targets := fun i => if i = 0 then mkt else pfl
  specs := [(mkt, Market.account { writable := true }),
    (pfl, Portfolio.accountOf PflOff.size { writable := true })]
  distinct := [(mkt, pfl), (pfl, mkt)]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 2) Err.invalidInstructionData
    let place ← argByteAt 1
    check (place.toUInt64 < MAX_LEGS) Err.invalidArgument
    let base := placeAt place.toUInt64
    check ((← Market.q.status mkt) == STATUS_RESOLVED) PErr.invalidStatus
    check (← same (Portfolio.q.dex pfl) (Market.q.dex mkt)) PErr.dexMismatch
    check ((← Leg.qAt.active pfl base) != 0) PErr.nonzeroState
    check (← same (Leg.qAt.market pfl base) (.account mkt)) PErr.marketMismatch
    check ((← Leg.qAt.side pfl base) == SIDE_FLAT && (← Leg.qAt.rawBasis pfl base) == 0 &&
      (← Leg.qAt.lockedMm pfl base) == 0) PErr.nonzeroState
    return ⟨base, ← Leg.qAt.posPnl pfl base, ← Market.q.resolvedNum mkt, ← Market.q.resolvedDen mkt,
      ← Market.q.realizedPool mkt, ← Market.q.totalPosPnl mkt, ← Portfolio.q.capital pfl,
      ← Market.q.insurance mkt, ← Market.q.buffer mkt, ← Market.q.rewardAccrued mkt,
      ← keyIsZero (Market.q.insuranceAuth mkt), ← keyIsZero (Market.q.bufferAuth mkt)⟩
  compute := fun v _ => do
    let pay ← Scalar.mulDiv v.gain (if v.den == 0 then 0 else v.num) (if v.den == 0 then 1 else v.den)
    Scalar.require (pay <= v.pool) PErr.insufficientFunds
    let gains ← Scalar.sub v.gains v.gain
    let capital ← Scalar.add v.capital pay
    let home ← handOn gains (v.pool - pay) v.insurance v.buffer v.rewards (!v.noInsuranceKey) v.noBufferKey
    return ⟨gains, capital, home⟩
  fields := fun i v _ n =>
    if i = 0 then
      Market.set [.realizedPool n.home.pool, .totalPosPnl n.gains, .insurance n.home.insurance,
        .buffer n.home.buffer, .rewardAccrued n.home.rewards]
    else Portfolio.Put.writes (.capital n.capital)
      (Leg.initAt v.base ⟨0, 0, 0, 0, 0, 0, Pubkey.zero, 0, 0, 0, 0, 0, 0, 0⟩)
  event := fun v slot _ => ⟨17, slot, v.gain, 0, 0⟩

def claimEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly claim LeanSVM.getClockSlot 1 input

end Percolator.Core.Impl.Claim
