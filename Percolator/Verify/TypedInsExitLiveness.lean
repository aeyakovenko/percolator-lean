import Percolator.Verify.TypedModuleMathAndIns
import Percolator.Verify.TypedPnlSolvent

/-!
Insurance exit arithmetic and derived fronting bridges.

The compiled first-deposit rule locks initial NAV in addition to the fixed seed.
Consequently conservation with exactly 1000 unowned shares requires zero initial NAV.
Pending totals are ghost accounting: InsPoolOff has no total-pending field.
This module does not assert compiled withdrawal existence from a successful-run premise.
-/
namespace Percolator.Verify.TypedInsExitLiveness
open LeanSVM Percolator InsuranceModule
open TypedInsuranceSpecs TypedPnlSolvent TypedChainComposition

/-- The fixed seed does not account for pre-existing NAV. -/
theorem ins_first_deposit_conservation_counterexample :
    insDepositMintNat 0 1 1001 + DEAD_INS_SHARES.toNat ≠ 1 + 1001 := by
  decide

/-- Exact first-deposit accounting, including all permanently locked shares. -/
theorem ins_first_deposit_locked_conservation (initialNAV amount : Nat)
    (eligible : DEAD_INS_SHARES.toNat ≤ amount) :
    insDepositMintNat 0 initialNAV amount + (DEAD_INS_SHARES.toNat + initialNAV) =
      initialNAV + amount := by
  change amount - DEAD_INS_SHARES.toNat + (DEAD_INS_SHARES.toNat + initialNAV) = _
  omega

/-- The requested equality characterizes the zero-initial-NAV special case. -/
theorem ins_first_deposit_fixed_seed_iff (initialNAV amount : Nat)
    (eligible : DEAD_INS_SHARES.toNat ≤ amount) :
    insDepositMintNat 0 initialNAV amount + DEAD_INS_SHARES.toNat = initialNAV + amount ↔
      initialNAV = 0 := by
  change amount - DEAD_INS_SHARES.toNat + DEAD_INS_SHARES.toNat = initialNAV + amount ↔ _
  omega

/-- A single burn variable prices both the live redemption and queued cap. -/
def cappedPayout (I total burn cap pending : Nat) : Nat :=
  min (burn * I / total) (burn * cap / pending)

/-- Integer rounding and a cap can increase the remaining price. Preservation means monotonicity. -/
theorem ins_capped_redemption (I F total burn cap pending : Nat)
    (live : DEAD_INS_SHARES.toNat + burn ≤ total) :
    let paid := cappedPayout I total burn cap pending
    DEAD_INS_SHARES.toNat ≤ total - burn ∧ paid ≤ I ∧
      I * (total - burn) ≤ (I - paid) * total ∧
      (I + F) * (total - burn) ≤ (I - paid + F) * total := by
  have seed : DEAD_INS_SHARES.toNat = 1000 := rfl
  have h := withdraw_capped_preserves_both I F total burn (cappedPayout I total burn cap pending)
    (by omega) (by omega) (Nat.min_le_left _ (burn * cap / pending))
  exact ⟨by omega, h⟩

/-- Only redemptions occur in this trace. Deposits and repayments replenish the cash budget. -/
inductive InsRedemptionTrace : Nat → Nat → Nat → Nat → Nat → Prop
  | nil (I total : Nat) : InsRedemptionTrace I total I total 0
  | snoc {I total cash shares paid : Nat}
      (prior : InsRedemptionTrace I total cash shares paid)
      (burn cap pending : Nat) (live : DEAD_INS_SHARES.toNat + burn ≤ shares) :
      InsRedemptionTrace I total
        (cash - cappedPayout cash shares burn cap pending) (shares - burn)
        (paid + cappedPayout cash shares burn cap pending)

/-- Arbitrarily many LPs can redeem, with rounding and caps applied at each current price. -/
theorem ins_trace_sequential_redemptions_solvent {I total cash shares paid : Nat}
    (trace : InsRedemptionTrace I total cash shares paid) (fronted : Nat)
    (seed : DEAD_INS_SHARES.toNat ≤ total) :
    DEAD_INS_SHARES.toNat ≤ shares ∧ cash + paid = I ∧ paid ≤ I ∧
      I * shares ≤ cash * total ∧ (I + fronted) * shares ≤ (cash + fronted) * total := by
  induction trace with
  | nil => exact ⟨seed, by omega, by omega, Nat.le_refl _, Nat.le_refl _⟩
  | @snoc cash shares paid prior burn cap pending live ih =>
    obtain ⟨_, hbudget, _, hnav, hcombined⟩ := ih
    obtain ⟨hdead, hcash, hprice, hboth⟩ :=
      ins_capped_redemption cash fronted shares burn cap pending live
    have positive : 0 < shares := by
      have : DEAD_INS_SHARES.toNat = 1000 := rfl
      omega
    have composed := LeanSVM.Verify.SharePool.nav_monotone_trans hnav hprice positive
    exact ⟨hdead, by omega, by omega, composed,
      LeanSVM.Verify.SharePool.nav_monotone_trans hcombined hboth positive⟩

/-- Instant withdrawals leave queue accounting untouched, even when old pending shares are nonzero. -/
theorem ins_instant_exit_queue_unchanged (receipt : Ptr) (burn limit : UInt64) (s : SvmState) :
    commitExitQueue receipt 0 burn limit s = .ok () s := by
  rfl

/-- Resolved CombinedInsTrace states have no outstanding insurance fronting. -/
theorem ins_resolved_front_zero {core pool : LeanSVM.Verify.Pubkey} {bps I F S J G T : Nat} {r : Bool}
    (trace : CombinedInsTrace core pool bps (I, F, S, r) (J, G, T, true))
    (initial : r = true → F = 0) : G = 0 :=
  insPoolTrace_res_implies_f_zero (combinedInsTrace_refines_insPoolTrace trace initial) initial rfl

/-- The resolved bridge gives the cash NAV bound for any eligible capped redemption. -/
theorem ins_resolved_redemption_nav {core pool : LeanSVM.Verify.Pubkey} {bps I F S J G T : Nat} {r : Bool}
    (trace : CombinedInsTrace core pool bps (I, F, S, r) (J, G, T, true))
    (initial : r = true → F = 0) (burn cap pending : Nat)
    (live : DEAD_INS_SHARES.toNat + burn ≤ T) :
    G = 0 ∧ J * (T - burn) ≤ (J - cappedPayout J T burn cap pending) * T :=
  ⟨ins_resolved_front_zero trace initial, (ins_capped_redemption J G T burn cap pending live).2.2.1⟩

/-- Settled active legs force fronting to zero without any restriction to a 50 percent cap. -/
theorem ins_settled_active_front_zero {m : Market} {legs : List Leg}
    (global : MktGlobalInv m) (solvent : MarketPnlSolvent m legs)
    (long : ∀ l ∈ legs, l.side = SIDE_LONG → l.entryK = m.kLong)
    (short : ∀ l ∈ legs, l.side = SIDE_SHORT → l.entryK = m.kShort) :
    m.insFronted = 0 := by
  rcases global.2.2.2.1 with empty | zero
  · exact (settled_zero_of_empty_pool solvent empty long short).1
  · exact zero


open Lean Elab Command in
local elab "#audit_namespace " ns:str : command =>
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace ns.getString)

#audit_namespace "Percolator.Verify.TypedInsExitLiveness."

end Percolator.Verify.TypedInsExitLiveness
