import Percolator.Insurance.Audit.InsuranceRequest

/-! The cap of a request made again (`Audit/ExitStepQueueChains`), from `Request.IsQueued`: the cap is what the
shares are worth when the request is made.

- insCapGrows: cap_grows (a request again is a second `Request`, after a `Cancel`; both caps are `worth`) -/
set_option autoImplicit false

namespace WmainOldCap
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-- The cap of the later request is at least the cap of the earlier one, if the money behind the pool did not fall; and
it is larger once that money rose by a whole unit of payout. -/
theorem cap_grows (queued : Request.IsQueued) (first again : Request) (ok : first.ok) (ok' : again.ok)
    (amount : again.amount = first.amount)
    (total : again.pool.before.totalShares = first.pool.before.totalShares)
    (more : moneyBehind first.pool.before first.mkt.before ≤ moneyBehind again.pool.before again.mkt.before) :
    first.receipt.after.exitCapPayout.toNat ≤ again.receipt.after.exitCapPayout.toNat ∧
    (0 < first.pool.before.totalShares.toNat →
      first.amount.toNat * moneyBehind first.pool.before first.mkt.before + first.pool.before.totalShares.toNat ≤
        first.amount.toNat * moneyBehind again.pool.before again.mkt.before →
      first.receipt.after.exitCapPayout.toNat < again.receipt.after.exitCapPayout.toNat) := by
  rw [(queued first ok).2.2, (queued again ok').2.2]
  unfold Request.worth
  rw [amount, total]
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_left _ more), fun positive step => ?_⟩
  refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ?_
  have := Nat.div_le_div_right (c := first.pool.before.totalShares.toNat) step
  rw [Nat.add_div_right _ positive] at this
  exact this

#print axioms cap_grows
end WmainOldCap
