import Percolator.Insurance.Audit.InsuranceAll

/-! `insCancelRequeue_compose` and `ins_cancel_requeue_cap_growth` (Audit/ExitStepQueueChains at e5372d76) from the
promises of Request and Cancel alone. The old text also spoke of the request slot, a field that is gone. -/
set_option autoImplicit false
namespace DeriveRequeue
open LeanSVM LeanSVM.Verify Percolator.InsuranceModule Percolator.Insurance.Audit

/-- After a cancel the owner can ask again as soon as the other conditions hold: "no other request is open" does. The
    new request holds the new shares and what they are worth then. `r` comes at any later time: the receipt is as the
    cancel left it. -/
theorem requeue (all : InsurancePromises) (d : Cancel) (ok : d.ok) (r : Request)
    (kept : r.receipt.before = d.receipt.after) :
    d.receipt.after = { d.receipt.before with
      pendingWithdrawShares := 0, withdrawUnlockSlot := 0, exitCapPayout := 0, startSlot := d.c.slot } ∧
    r.receipt.before.pendingWithdrawShares = 0 ∧
    (r.Allowed → r.ok ∧ r.receipt.after.pendingWithdrawShares = r.amount ∧
      r.receipt.after.withdrawUnlockSlot.toNat = r.c.slot.toNat + r.pool.before.withdrawDelaySlots.toNat ∧
      r.receipt.after.exitCapPayout.toNat = r.worth) := by
  obtain ⟨_, _, _, _, request, cancel, _⟩ := all
  have gone := cancel.2.1 d ok
  refine ⟨gone, by rw [kept, gone], fun may => ?_⟩
  have works := (request.1.2 r).mpr may
  obtain ⟨new, wait, limit⟩ := request.2.1 r works
  exact ⟨works, by rw [new], wait, limit⟩

/-- The limit of a later request for the same shares is not lower, if the pool has as many shares and no less money
    behind it. It is higher as soon as the gain is worth one unit to these shares. -/
theorem limit_grows (all : InsurancePromises) (first later : Request) (ok : first.ok) (ok' : later.ok)
    (shares : later.amount = first.amount) (total : later.pool.before.totalShares = first.pool.before.totalShares)
    (more : moneyBehind first.pool.before first.mkt.before ≤ moneyBehind later.pool.before later.mkt.before) :
    first.receipt.after.exitCapPayout ≤ later.receipt.after.exitCapPayout ∧
    (first.amount.toNat * moneyBehind first.pool.before first.mkt.before + first.pool.before.totalShares.toNat ≤
        first.amount.toNat * moneyBehind later.pool.before later.mkt.before →
      first.receipt.after.exitCapPayout < later.receipt.after.exitCapPayout) := by
  obtain ⟨_, _, _, _, request, _⟩ := all
  have a := (request.2.1 first ok).2.2
  have b := (request.2.1 later ok').2.2
  have some_ := ((request.1.2 first).mp ok).2.2.2.2.1
  unfold Request.worth at a b
  rw [shares, total] at b
  have positive : 0 < first.pool.before.totalShares.toNat :=
    Nat.pos_of_ne_zero fun zero => some_ (UInt64.toNat_inj.mp zero)
  refine ⟨UInt64.le_iff_toNat_le.mpr ?_, fun gain => UInt64.lt_iff_toNat_lt.mpr ?_⟩
  · rw [a, b]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ more)
  · rw [a, b]
    have := Nat.div_le_div_right (c := first.pool.before.totalShares.toNat) gain
    rw [Nat.add_div_right _ positive] at this
    exact this

#print axioms requeue
#print axioms limit_grows
end DeriveRequeue
