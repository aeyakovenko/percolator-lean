import Percolator.Insurance.Audit.InsuranceHistory

/-! `Insurance/Audit/InsuranceCpi.ShareLedgerGenesis`: `receipts_fit`. Today it is said of every history, the old one of
single calls that start from a sound chain. The old statement also said that a list of all receipts exists. -/
set_option autoImplicit false

namespace OldFromNewKeptPages
open LeanSVM LeanSVM.Verify

section Shares
open Percolator.Insurance.Audit Percolator.InsuranceModule

/-- Over any history all receipts of a pool together hold at most its shares. -/
theorem receipts_fit (covered : SharesAreCovered) {dep : Deployment} {c : Chain} {pool : Pubkey}
    {receipts : List Pubkey} (reached : Reached dispatch dep c) (is : IsPool c dep.progId pool) (once : receipts.Nodup)
    (all : ∀ k ∈ receipts, IsReceipt c dep.progId k ∧ (receiptAt c k).pool = pool) :
    (receipts.map fun k => (receiptAt c k).shares.toNat).sum ≤ (poolAt c pool).totalShares.toNat := by
  have := (covered dep c pool receipts reached is once all).1
  omega
end Shares

end OldFromNewKeptPages
