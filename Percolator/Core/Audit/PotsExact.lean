import Percolator.Core.Audit.Pots

/-!
# Core Ops 9 and 25: the payment exactly

What the two instructions promise is in `Pots.lean`. This file adds the exact statement that the proofs give, also for
Token-2022: when the payment succeeds, and every account after it. It names handlers and offsets.
-/
namespace Percolator.Core.Audit.Pots
open LeanSVM LeanSVM.Svm.DeclExt LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslCpiEffect
open Percolator Percolator.Core Percolator.Core.Impl

/-- The payment exactly, in SPL Token and in Token-2022: when it succeeds, and the whole chain after it. -/
def ExactPayout : Prop :=
  PayoutSplV1Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
    false false ∧
  PayoutSplV1Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false ∧
  PayoutSplDyn2022Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
    false false ∧
  PayoutSplDyn2022Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false

/-- On the chain `c`: one successful payment in SPL Token, under the conditions of `ExactPayout`. -/
def PaidClassic (c : Chain) (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) : Prop :=
  ∃ pid ms sg ix, ∃ hLen : 7 ≤ ms.length,
    let x := Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op ∧ 0 < byteArrayReadU64 ix 1 ∧
    (∀ v res fs₁ fs₂, (payoutV1Handler authOff stateBucketOff dexBucketOff false).eval x 0 =
      .ok (v, res, fs₁, fs₂) → SplChainPreV1SelfAuth payoutSplCall x v pid) ∧ coreOk c pid ms sg ix = true

/-- On the chain `c`: one successful payment in Token-2022 to an account of 170 bytes, under the
    conditions of `ExactPayout`. -/
def Paid2022 (c : Chain) (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64) : Prop :=
  ∃ pid ms sg ix, ∃ hLen : 7 ≤ ms.length,
    let x := Query.inputs c ms sg ix pid (payoutSlotIdx false hLen)
    LocalTxSetup c ms sg ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = op ∧ 0 < byteArrayReadU64 ix 1 ∧
    x.key .tokProg = splToken2022ProgId ∧ (x.acct .tok).data.size = 170 ∧
    (∀ v res fs₁ fs₂, (payoutEffHandler authOff stateBucketOff dexBucketOff false false).eval x 0 =
      .ok (v, res, fs₁, fs₂) → SplChainPreDynSelfAuth payoutSplCall false x v pid) ∧
    Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid token2022CpiHandler)) = true

end Percolator.Core.Audit.Pots

namespace Percolator.Core.Audit

def PotsExact : Prop := Pots.ExactPayout

/-- For each pot one payment in SPL Token and one in Token-2022 under these conditions. -/
def PotsExactNV : Prop := ∃ c c22,
  Pots.PaidClassic c IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff ∧
  Pots.Paid2022 c22 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff ∧
  Pots.PaidClassic c IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff ∧
  Pots.Paid2022 c22 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff

end Percolator.Core.Audit
