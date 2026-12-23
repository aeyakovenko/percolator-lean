import Percolator.Reward.Proofs.ScalarFacts
import Percolator.Reward.Proofs.SettleEpochCall

/-!
# Percolator.Reward.Proofs.SettleEpochChecks

Op 3 `SettleEpoch`: what the checks of a successful run say about the accounts, and the arithmetic of its plan.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Proofs.Scalar (add_ok mulDiv_ok)

/-- What the read of a successful run checked, and what it returned. -/
structure Checked (x : Query.Inputs (Fin 6)) (a : SettleRead) : Prop where
  burnMode : byteArrayRead (x.acct Settle.config).data Rec.Reward.burnModeOff.toNat = 0
  open_ : 0 < byteArrayReadU64 (x.acct Settle.config).data Rec.Reward.activeQuoteOff.toNat
  current : x.key Settle.epoch = rewActiveEpochAcc (x.acct Settle.config).data
  parent : epCfg (x.acct Settle.epoch).data = x.key Settle.config
  unsettled : epSettled (x.acct Settle.epoch).data = 0
  escrow : x.key Settle.escrow = rewTargetEscrow (x.acct Settle.config).data
  mint : x.key Settle.mint = rewTargetMint (x.acct Settle.config).data
  token : x.key Settle.token = splTokenProgId
  mintLive : epTotalBids (x.acct Settle.epoch).data = 0 ∨ (x.acct Settle.mint).lamports ≠ 0
  read : a = { pot := epQuotePot (x.acct Settle.epoch).data,
               virtBids := epVirtBids (x.acct Settle.epoch).data,
               total := epTotalBids (x.acct Settle.epoch).data,
               endSlot := epEndSlot (x.acct Settle.epoch).data,
               rate := rewRate (x.acct Settle.config).data,
               rollover := rewRollover (x.acct Settle.config).data,
               pending := rewPending (x.acct Settle.config).data,
               epochId := epEpochId (x.acct Settle.epoch).data }

theorem checked {x : Query.Inputs (Fin 6)} {a : SettleRead} (h : settleRead.eval x = .ok a) : Checked x a := by
  dsl_unpack settleRead at h
  obtain ⟨burnMode, open_, current, parent, unsettled, escrow, mint, token, _, held, live, rfl⟩ := h
  cases held
  refine ⟨burnMode, open_, current, parent, unsettled, escrow, mint, (DslArith.pubkeyEq4_eq_true_iff _ _).mp token, ?_,
    rfl⟩
  rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at live
  exact live

/-- The rate the handler computes is the one of the promises. -/
def newRate (pot virtBids total rate : Nat) : Nat :=
  if virtBids ≤ total ∧ 0 < total ∧ 0 < pot then
    Nat.min (Nat.min MAX_RATE_E6.toNat (2 * rate)) (Nat.max MIN_RATE_E6.toNat (total * 1000000 / pot))
  else if 0 < total ∧ (virtBids + 3) / 4 ≤ total then
    Nat.min MAX_RATE_E6.toNat (Nat.max MIN_RATE_E6.toNat rate)
  else Nat.max MIN_RATE_E6.toNat (rate / 2)

theorem rate_ok {a : SettleRead} {r : UInt64} (h : (nextRate a).eval = .ok r) :
    r.toNat = newRate a.pot.toNat a.virtBids.toNat a.total.toNat a.rate.toNat := by
  have most : MAX_RATE_E6.toNat = 1000000000000 := by decide
  have least : MIN_RATE_E6.toNat = 1000 := by decide
  have million : (1000000 : UInt64).toNat = 1000000 := rfl
  have two : (2 : UInt64).toNat = 2 := rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have capNat : (if a.rate ≥ MAX_RATE_E6 / 2 then MAX_RATE_E6 else a.rate * 2).toNat =
      Nat.min MAX_RATE_E6.toNat (2 * a.rate.toNat) := by
    have half : (MAX_RATE_E6 / 2).toNat = 500000000000 := by decide
    split
    · next high =>
      have le := UInt64.le_iff_toNat_le.mp high
      rw [half] at le
      exact (Nat.min_eq_left (by omega)).symm
    · next low =>
      have lt : a.rate.toNat < 500000000000 := Nat.lt_of_not_le fun le =>
        low (UInt64.le_iff_toNat_le.mpr (half ▸ le))
      rw [UInt64.toNat_mul, two, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      exact (Nat.min_eq_right (by omega)).symm
  generalize hCap : (if a.rate ≥ MAX_RATE_E6 / 2 then MAX_RATE_E6 else a.rate * 2) = cap at capNat
  have covers : (a.total ≥ a.virtBids && a.total > 0 && a.pot > 0) = true ↔
      a.virtBids.toNat ≤ a.total.toNat ∧ 0 < a.total.toNat ∧ 0 < a.pot.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, zero, and_assoc]
  unfold nextRate at h
  rw [hCap, Query.Scalar.eval_ok_ite] at h
  unfold newRate
  rcases h with ⟨yes, h⟩ | ⟨no, h⟩
  · have enough := covers.mp yes
    rw [ite_eq_left enough]
    rw [Query.Scalar.eval_ok_ite] at h
    rcases h with ⟨big, h⟩ | ⟨small_, h⟩
    · change Except.ok cap = Except.ok r at h
      cases h
      have many := UInt64.le_iff_toNat_le.mp (of_decide_eq_true big)
      rw [UInt64.toNat_div, million] at many
      have times := Nat.le_trans (Nat.mul_le_mul_right a.pot.toNat many) (Nat.div_mul_le_self _ _)
      have over : 1000000000000 ≤ a.total.toNat * 1000000 / a.pot.toNat :=
        (Nat.le_div_iff_mul_le enough.2.2).mpr (by
          have step := Nat.mul_le_mul_right 1000000 times
          omega)
      rw [capNat, most]
      have atLeast : 1000000000000 ≤ Nat.max MIN_RATE_E6.toNat (a.total.toNat * 1000000 / a.pot.toNat) :=
        Nat.le_trans over (Nat.le_max_right _ _)
      exact ((Nat.min_eq_left (Nat.le_trans (Nat.min_le_left _ _) atLeast))).symm
    · rw [Query.Scalar.eval_ok_bind] at h
      obtain ⟨cleared, hc, h⟩ := h
      have c := mulDiv_ok hc
      rw [million] at c
      change Except.ok (if cap ≤ _ then cap else _) = .ok r at h
      cases h
      have floor : (if cleared < MIN_RATE_E6 then MIN_RATE_E6 else cleared).toNat =
          Nat.max MIN_RATE_E6.toNat cleared.toNat := by
        split
        · next low => exact (Nat.max_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp low))).symm
        · next high =>
          exact (Nat.max_eq_right (Nat.le_of_not_lt fun lt => high (UInt64.lt_iff_toNat_lt.mpr lt))).symm
      rw [← capNat, ← c, ← floor]
      by_cases le : cap ≤ (if cleared < MIN_RATE_E6 then MIN_RATE_E6 else cleared)
      · rw [ite_eq_left le]
        exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
      · rw [ite_eq_right le]
        exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))).symm
  · have short : ¬ (a.virtBids.toNat ≤ a.total.toNat ∧ 0 < a.total.toNat ∧ 0 < a.pot.toNat) := fun h =>
      Bool.false_ne_true (no.symm.trans (covers.mpr h))
    rw [ite_eq_right short]
    change Except.ok _ = Except.ok r at h
    cases h
    have quarter : (a.total > 0 && a.total ≥ a.virtBids / 4 + (a.virtBids % 4 + 3) / 4) = true ↔
        0 < a.total.toNat ∧ (a.virtBids.toNat + 3) / 4 ≤ a.total.toNat := by
      have four : (4 : UInt64).toNat = 4 := rfl
      have three : (3 : UInt64).toNat = 3 := rfl
      have q : (a.virtBids / 4 + (a.virtBids % 4 + 3) / 4).toNat = (a.virtBids.toNat + 3) / 4 := by
        have bound := a.virtBids.toNat_lt
        have low : (a.virtBids % 4 + 3).toNat = a.virtBids.toNat % 4 + 3 := by
          rw [UInt64.toNat_add, UInt64.toNat_mod, four, three, Nat.mod_eq_of_lt (by omega)]
        rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_div, low, four]
        omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, gt_iff_lt, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt, zero, q]
    by_cases part : (a.total > 0 && a.total ≥ a.virtBids / 4 + (a.virtBids % 4 + 3) / 4) = true
    · rw [ite_eq_left part, ite_eq_left (quarter.mp part)]
      simp only [Nat.min_def, Nat.max_def]
      by_cases low : a.rate < MIN_RATE_E6
      · have lt := UInt64.lt_iff_toNat_lt.mp low
        rw [ite_eq_left low]
        split <;> split <;> omega
      · have ge : MIN_RATE_E6.toNat ≤ a.rate.toNat := Nat.le_of_not_lt fun lt => low (UInt64.lt_iff_toNat_lt.mpr lt)
        rw [ite_eq_right low]
        by_cases high : a.rate > MAX_RATE_E6
        · have gt := UInt64.lt_iff_toNat_lt.mp high
          rw [ite_eq_left high]
          split <;> split <;> omega
        · have le : a.rate.toNat ≤ MAX_RATE_E6.toNat :=
            Nat.le_of_not_lt fun lt => high (UInt64.lt_iff_toNat_lt.mpr lt)
          rw [ite_eq_right high]
          split <;> split <;> omega
    · rw [ite_eq_right part, ite_eq_right (fun h => part (quarter.mpr h))]
      have halved : (a.rate / 2).toNat = a.rate.toNat / 2 := by rw [UInt64.toNat_div, two]
      simp only [Nat.max_def, ← halved]
      by_cases low : a.rate / 2 < MIN_RATE_E6
      · have lt := UInt64.lt_iff_toNat_lt.mp low
        rw [ite_eq_left low]
        split <;> omega
      · have ge : MIN_RATE_E6.toNat ≤ (a.rate / 2).toNat :=
          Nat.le_of_not_lt fun lt => low (UInt64.lt_iff_toNat_lt.mpr lt)
        rw [ite_eq_right low]
        split <;> omega

/-- The plan of a successful run. -/
structure Priced (a : SettleRead) (slot : UInt64) (b : SettlePlan) : Prop where
  ended : a.endSlot.toNat ≤ slot.toNat
  paid : b.paid.toNat = a.pot.toNat * a.total.toNat / (a.total.toNat + a.virtBids.toNat)
  share : b.paid.toNat ≤ a.pot.toNat
  rollover : b.rollover.toNat + b.paid.toNat = a.rollover.toNat + a.pot.toNat
  pending : b.pending.toNat = a.pending.toNat + b.paid.toNat
  rate : (nextRate a).eval = .ok b.rate
  sum : a.total.toNat + a.virtBids.toNat < 2 ^ 64

theorem priced {a : SettleRead} {slot : UInt64} {b : SettlePlan} (h : (settlePlan a slot).eval = .ok b) :
    Priced a slot b := by
  dsl_unpack settlePlan at h
  obtain ⟨ended, bids, hBids, paid, hPaid, rest, ⟨least, rfl⟩, rollover, hRoll, pending, hPend, rate, hRate, rfl⟩ := h
  have hB := add_ok hBids
  have hR := add_ok hRoll
  have hP := add_ok hPend
  have zero : (0 : UInt64).toNat = 0 := rfl
  have share : paid.toNat = a.pot.toNat * a.total.toNat / (a.total.toNat + a.virtBids.toNat) := by
    split at hPaid
    · next none =>
      cases hPaid
      rw [none, zero, Nat.mul_zero, Nat.zero_div]
    · rw [mulDiv_ok hPaid, hB.1]
  have le := UInt64.le_iff_toNat_le.mp least
  refine ⟨UInt64.le_iff_toNat_le.mp ended, share, le, ?_, hP.1, hRate, hB.2⟩
  have r := hR.1
  rw [UInt64.toNat_sub_of_le _ _ least] at r
  dsimp only
  omega

end Percolator.Reward.Proofs.SettleEpoch
