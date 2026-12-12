import Percolator.Verify.TypedVaultAuditSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import LeanSVM.Verify.Hygiene

/-!
Checked prerequisites and obstructions for vault exit liveness.

This module does not claim a refinement from compiled vault executions to an
abstract receipt ledger. In particular, the unconditional conservation and
capped-payout statements are false at initialization and at zero delay.
The redemption model below excludes deposits, trading gains, and other equity
changes during the sequence. The unwind result requires continued progress.
Neither result establishes compiled Core execution or SPL token credit.
-/

namespace Percolator.Verify.TypedVaultExitLiveness

open LeanSVM Percolator Percolator.PercolatorVault

theorem pv_dead_shares_value : DEAD_PV_SHARES.toNat = 1000 := rfl

/-- Init zeroes the supply. The dead-share reserve is created at first deposit. -/
theorem pv_init_requires_distinct_conservation :
    ¬ ((0 : Nat) + DEAD_PV_SHARES.toNat = 0) := by
  decide

/-- These are exactly the first-deposit supply and mint expressions over naturals. -/
theorem pv_bootstrap_conservation_iff (nav amount : Nat) (large : 1000 ≤ amount) :
    amount - 1000 + 1000 = nav + amount ↔ nav = 0 := by
  omega

/-- Nonzero preexisting NAV requires an additional unallocated-share term. -/
theorem pv_bootstrap_with_preexisting_nav :
    (2000 : Nat) - 1000 + 1000 ≠ 1 + 2000 := by
  decide

/-- Construct the actual compiled payout result when the configured delay is zero. -/
theorem pv_queued_zero_delay_constructive (rData : Ptr) (burn live now : UInt64)
    (s : SvmState) :
    pvQueuedPayout rData 0 burn live now s = .ok live s := by
  rfl

/-- The queue snapshot is deliberately not consulted in the zero-delay branch. -/
theorem pv_zero_delay_does_not_enforce_snapshot (rData : Ptr) (s : SvmState) :
    pvQueuedPayout rData 0 1 2 0 s = .ok 2 s ∧
      (2 : Nat) ≠ min (1 * 2002 / 1001) (1 * 1 / 1) := by
  constructor
  · rfl
  · decide

/-- Constructive execution of the cap helper from its local checks and arithmetic call.
    This does not assume successful execution of the enclosing withdrawal handler. -/
theorem pv_exit_cap_constructive {rData : Ptr} {burn live now limit : UInt64}
    {s t : SvmState}
    (pending : s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
    (bounded : burn ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares))
    (mature : s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ now)
    (arithmetic : Math.mulDiv64 burn (s.readU64 (rData + PvRecOff.exitCapPayout))
      (s.readU64 (rData + PvRecOff.pendingWithdrawShares)) s = .ok limit t) :
    pvExitCapLimit rData burn live now s = .ok (min live limit) t := by
  have first : SolanaM.require
      (s.readU64 (rData + PvRecOff.pendingWithdrawShares) > 0)
      VErr.withdrawNotRequested s = .ok () s :=
    LeanSVM.Verify.require_succeeds _ _ _ (by simpa using pending)
  have second : SolanaM.require
      (burn <= s.readU64 (rData + PvRecOff.pendingWithdrawShares))
      VErr.withdrawExceedsRequest s = .ok () s :=
    LeanSVM.Verify.require_succeeds _ _ _ (by simpa using bounded)
  have third : SolanaM.require
      (now >= s.readU64 (rData + PvRecOff.withdrawUnlockSlot))
      VErr.withdrawTimerActive s = .ok () s :=
    LeanSVM.Verify.require_succeeds _ _ _ (by simpa using mature)
  unfold pvExitCapLimit
  change SolanaM.bind _ _ s = _
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, first, second, third, arithmetic]
  rfl

/-- The same-slot guard is separate from both withdrawal and deposit maturity. -/
theorem pv_maturity_does_not_imply_same_slot_guard :
    (10 : Nat) ≥ 10 ∧ (10 : Nat) ≥ 10 ∧ ¬ ((1 : Nat) = 0 ∨ 10 > 10) := by
  decide

/-- Pro-rata rounding cannot overdraw current equity. -/
theorem pv_pro_rata_le_equity (burn equity supply : Nat) (bounded : burn ≤ supply) :
    burn * equity / supply ≤ equity := by
  by_cases zero : supply = 0
  · simp [zero]
  · apply (Nat.div_le_iff_le_mul (by omega)).mpr
    have h := Nat.mul_le_mul_right equity bounded
    rw [Nat.mul_comm supply equity] at h
    omega

def redemptionPayout (burn equity supply cap pending : Nat) : Nat :=
  min (burn * equity / supply) (burn * cap / pending)

theorem pv_capped_redemption_le_equity (burn equity supply cap pending : Nat)
    (bounded : burn ≤ supply) :
    redemptionPayout burn equity supply cap pending ≤ equity := by
  exact Nat.le_trans (Nat.min_le_left _ _) (pv_pro_rata_le_equity _ _ _ bounded)

/-- An arithmetic redemption trace with supply and equity recomputed after each burn.
    Its constructors are not assertions about successful compiled transactions. -/
inductive PvRedemptions : Nat → Nat → Nat → Nat → Nat → Prop
  | start (equity supply : Nat) (reserve : 1000 ≤ supply) :
      PvRedemptions equity supply equity supply 0
  | burn {initial initialSupply equity supply paid : Nat}
      (history : PvRedemptions initial initialSupply equity supply paid)
      (burn cap pending : Nat) (reserve : 1000 + burn ≤ supply) :
      PvRedemptions initial initialSupply
        (equity - redemptionPayout burn equity supply cap pending)
        (supply - burn) (paid + redemptionPayout burn equity supply cap pending)

/-- Every finite arithmetic redemption sequence retains the reserve and its budget. -/
theorem pv_trace_sequential_redemptions_solvent
    {initial initialSupply equity supply paid : Nat}
    (history : PvRedemptions initial initialSupply equity supply paid) :
    1000 ≤ supply ∧ paid + equity = initial ∧ paid ≤ initial := by
  induction history with
  | start reserve =>
    exact ⟨reserve, by omega, by omega⟩
  | @burn equity supply paid history burn cap pending reserve ih =>
    have budget := pv_capped_redemption_le_equity burn equity supply cap pending (by omega)
    obtain ⟨_, balance, _⟩ := ih
    exact ⟨by omega, by omega, by omega⟩

/-- Strictly decreasing prefixes need not end at zero: one fill can leave inventory. -/
theorem pv_reducing_prefix_can_stop_nonzero :
    (1 : Nat) < 2 ∧ (1 : Nat) ≠ 0 := by
  decide

/-- Once flat, keep the measure at zero. Before flat, every scheduled step must decrease it.
    The measure must count all open inventory, not a single leg of a multi-market portfolio. -/
def UnwindProgress (inventory : Nat → Nat) : Prop :=
  ∀ k, (inventory k = 0 → inventory (k + 1) = 0) ∧
    (inventory k ≠ 0 → inventory (k + 1) < inventory k)

theorem pv_unwind_step_budget {inventory : Nat → Nat}
    (progress : UnwindProgress inventory) (k : Nat) :
    inventory k + k ≤ inventory 0 ∨ inventory k = 0 := by
  induction k with
  | zero =>
    exact Or.inl (by omega)
  | succ k ih =>
    obtain ⟨flat, decrease⟩ := progress k
    rcases ih with budget | zero
    · by_cases h : inventory k = 0
      · exact Or.inr (flat h)
      · have smaller := decrease h
        exact Or.inl (by omega)
    · exact Or.inr (flat zero)

/-- With progress, at most the initial natural inventory measure many fills suffice.
    `flatIm` is an explicit settlement premise, not a consequence of quoting a fill. -/
theorem pv_amm_unwind_reaches_zero_im (inventory totalIm : Nat → Nat)
    (progress : UnwindProgress inventory)
    (flatIm : ∀ k, inventory k = 0 → totalIm k = 0) :
    ∃ k, k ≤ inventory 0 ∧ inventory k = 0 ∧ totalIm k = 0 := by
  have zero : inventory (inventory 0) = 0 := by
    rcases pv_unwind_step_budget progress (inventory 0) with budget | flat
    · omega
    · exact flat
  exact ⟨inventory 0, Nat.le_refl _, zero, flatIm _ zero⟩

/-- Zero IM removes the ratio restriction, even for an exit leaving zero equity. -/
theorem pv_flat_im_passes_ratio (remainingEquity : Nat) :
    (0 : Nat) = 0 ∨ 0 ≤ remainingEquity / 5 := by
  exact Or.inl rfl

/-- Checked addition can still fail when zero IM makes the Boolean ratio gate true. -/
theorem pv_flat_im_still_requires_equity_no_overflow :
    ¬ ((2 ^ 64 - 1 : Nat) + 1 < 2 ^ 64) := by
  decide

/-- The post-withdrawal exit gate includes checked equity addition before its Boolean test. -/
theorem pv_exit_gate_zero_im {fData : Ptr} {payout equity : UInt64} {s t : SvmState}
    (im : s.readU64 (fData + PflOff.totalIm) = 0)
    (add : checkedAdd64 (s.readU64 (fData + PflOff.capital))
      (s.readU64 (fData + PflOff.totalLockedMm)) s = .ok equity t) :
    pvRequireExitGate fData payout s = .ok () t := by
  unfold pvRequireExitGate
  change (checkedAdd64 (s.readU64 (fData + PflOff.capital))
    (s.readU64 (fData + PflOff.totalLockedMm)) >>= fun postEq =>
      SolanaM.require (payout == 0 || s.readU64 (fData + PflOff.totalIm) == 0 ||
        s.readU64 (fData + PflOff.totalIm) <= postEq / 5) VErr.imCapExceeded) s = .ok () t
  rw [LeanSVM.Verify.bind_ok_iff]
  refine ⟨equity, t, add, ?_⟩
  apply LeanSVM.Verify.require_succeeds
  simp [im]


-- This dependency exposes the audit function but does not define command syntax.
open Lean Elab Command in
elab "#audit_namespace " ns:str : command =>
  liftTermElabM do
    LeanSVM.Verify.Hygiene.auditNamespace ns.getString

#audit_namespace "Percolator.Verify.TypedVaultExitLiveness."

end Percolator.Verify.TypedVaultExitLiveness
