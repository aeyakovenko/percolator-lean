import Percolator.Insurance.Proofs.RequestPromises
import Percolator.Insurance.Proofs.WithdrawExamples

/-!
# Percolator.Insurance.Proofs.WithdrawAfterRequest

Op 2 and Op 8 `Withdraw`: sentence 9 of `Audit/InsuranceWithdraw.lean`, and its example.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.WithdrawAfterRequest

open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi Percolator.Core.Abi
open WithdrawExamples

theorem leadsOut : Withdraw.ARequestLeadsOut := fun {kind} r w asked follows formed lives accepts some_ few held cool
    least enough => by
  obtain ⟨_, _, _, le, _, _, waits, _⟩ := (RequestPromises.only_and_always.2 r).mp asked
  obtain ⟨queued, unlock, _⟩ := RequestPromises.is_queued r asked
  obtain ⟨_, same, wait, over⟩ := follows
  have requested : w.receipt.before.pendingWithdrawShares = r.amount := by
    rw [same, queued]
  have shares : w.receipt.before.shares = r.receipt.before.shares := by
    rw [same, queued]
  refine WithdrawPromises.works_if w ⟨formed, lives, ⟨some_, ?_, held, cool, fun _ => ⟨?_, ?_⟩⟩, least, enough⟩ accepts
  · rw [shares]
    exact Nat.le_trans few (UInt64.le_iff_toNat_le.mp le)
  · unfold Audit.Withdraw.requested
    rw [requested]
    exact few
  · rw [UInt64.le_iff_toNat_le, same, unlock]
    exact over

/-! ### The request before the second example of `WithdrawExamples` -/

/-- The same receipt before the request. -/
def noRequest : ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000, LeanSVM.Svm.WitnessKit.patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes (address .insurance true).1),
     (Receipt.ownerOff.toNat, pubkeyToBytes insOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20)], false⟩

/-- At slot 50 the owner requests 400 shares. 2,000 are lent out, and count here. -/
def request : Request where
  c := mkInsChain 50 [poolAccount .insurance true 2_000, noRequest, mkSysAcct insOwnerKey 500_000,
    marketAccount (address .insurance true).1 2_000]
  pid := insPid
  sg := [insOwnerKey]
  ix := ⟨(4 :: u64ToLeBytes 400).toArray⟩
  metas := [⟨(address .insurance true).1, false⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨abiWMktKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem requested : request.ok := by
  refine (RequestPromises.only_and_always.2 request).mpr ?_
  unfold Request.Allowed Request.WellFormed Attempt.Distinct IsRecord IsMarketOf
  refine ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

theorem follows : (attempt .insurance true false).Follows request := by
  obtain ⟨queued, unlock, limit⟩ := RequestPromises.is_queued request requested
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have unlock' : request.receipt.after.withdrawUnlockSlot = 150 :=
    UInt64.toNat_inj.mp (unlock.trans (by decide +kernel))
  have limit' : request.receipt.after.exitCapPayout = 2_400 :=
    UInt64.toNat_inj.mp (limit.trans (by decide +kernel))
  rw [queued, unlock', limit']
  decide +kernel

theorem example_ : ∃ (r : Request) (w : Audit.Withdraw .insurance), r.ok ∧ w.Follows r ∧ w.CoreAccepts ∧ w.ok :=
  ⟨request, attempt .insurance true false, requested, follows, accepts .., works ..⟩

end Percolator.Insurance.Proofs.WithdrawAfterRequest

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.WithdrawAfterRequest."
