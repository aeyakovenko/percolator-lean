import WdAuditS
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawConditions
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CallRecord LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)

theorem add_ok {a b c : UInt64} : (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

theorem mulDiv_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

/-- The shares' part of the cash, and the same part of the limit of the request. -/
def part (v : WithdrawV) : Nat := v.shares.toNat * v.cash.toNat / v.total.toNat
def most (v : WithdrawV) : Nat := v.shares.toNat * v.limit.toNat / v.requested.toNat
def pay (v : WithdrawV) : Nat := if v.delay = 0 then part v else min (part v) (most v)

/-- What the calculation asks. -/
def Fine (v : WithdrawV) (slot : UInt64) : Prop :=
  0 < v.shares.toNat ∧ 0 < v.least.toNat ∧ v.shares.toNat ≤ v.held.toNat ∧ v.held.toNat ≤ v.total.toNat ∧
  (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat) ∧
  (v.delay ≠ 0 → v.shares.toNat ≤ v.requested.toNat ∧ v.unlockSlot ≤ slot) ∧ v.least.toNat ≤ pay v

/-- What it gives. -/
def outOf (v : WithdrawV) : WithdrawOut :=
  let left := if v.delay = 0 then v.requested else v.requested - v.shares
  let gone := v.delay ≠ 0 ∧ left = 0
  { payout := UInt64.ofNat (pay v), requested := left
    requestSlot := if gone then 0 else v.requestSlot, unlockSlot := if gone then 0 else v.unlockSlot
    limit := if v.delay = 0 then v.limit else if gone then 0 else v.limit - UInt64.ofNat (most v) }

theorem nat {n : Nat} (lt : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]

theorem share_le {a b k : Nat} (le : a ≤ k) : a * b / k ≤ b := by
  refine Nat.div_le_of_le_mul ?_
  exact Nat.mul_le_mul_right b le

theorem pos_iff (x : UInt64) : 0 < x ↔ 0 < x.toNat := UInt64.lt_iff_toNat_lt

theorem compute_iff (kind : PoolKind) (now slot : UInt64) (v : WithdrawV) (out : WithdrawOut) :
    ((withdraw kind now).compute v slot).eval = .ok out ↔ Fine v slot ∧ outOf v = out := by
  have cool : (Scalar.when (v.cooldown != 0) (do
      let free ← Scalar.add v.lastDeposit v.cooldown
      Scalar.require (free <= slot) IErr.cooldownActive)).eval = .ok () ↔
      (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat) := by
    simp only [Scalar.eval_ok_when, Scalar.eval_ok_bind, Scalar.eval_ok_require, bne_iff_ne, decide_eq_true_eq]
    refine imp_congr_right fun _ => ⟨?_, fun late => ?_⟩
    · rintro ⟨free, added, late⟩
      obtain ⟨fits, rfl⟩ := add_ok.mp added
      rwa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits] at late
    · have fits := Nat.lt_of_le_of_lt late slot.toNat_lt
      refine ⟨_, add_ok.mpr ⟨fits, rfl⟩, ?_⟩
      rwa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  have some_ (few : 0 < v.shares.toNat) {b : UInt64} (le : v.shares.toNat ≤ b.toNat) : b ≠ 0 := by
    rintro rfl
    exact absurd (Nat.lt_of_lt_of_le few le) (by decide)
  -- What both kinds of pool share.
  have shape (rest : UInt64 → Scalar WithdrawOut) : ((do
      Scalar.require (0 < v.shares && 0 < v.least) PErr.invalidParams
      Scalar.require (v.shares <= v.held) PErr.insufficientFunds
      Scalar.require (v.held <= v.total) PErr.nonzeroState
      Scalar.when (v.cooldown != 0) do
        let free ← Scalar.add v.lastDeposit v.cooldown
        Scalar.require (free <= slot) IErr.cooldownActive
      let part ← Scalar.mulDiv v.shares v.cash v.total
      rest part) : Scalar WithdrawOut).eval = .ok out ↔
      (0 < v.shares.toNat ∧ 0 < v.least.toNat ∧ v.shares.toNat ≤ v.held.toNat ∧ v.held.toNat ≤ v.total.toNat ∧
        (v.cooldown ≠ 0 → v.lastDeposit.toNat + v.cooldown.toNat ≤ slot.toNat)) ∧
        (rest (UInt64.ofNat (part v))).eval = .ok out := by
    rw [← cool]
    simp only [Scalar.eval_ok_bind, Scalar.eval_ok_require, Bool.and_eq_true, decide_eq_true_eq, pos_iff,
      UInt64.le_iff_toNat_le]
    constructor
    · rintro ⟨_, ⟨few, least⟩, _, held, _, total, _, over, p, divided, more⟩
      obtain ⟨_, _, rfl⟩ := mulDiv_ok.mp divided
      exact ⟨⟨few, least, held, total, over⟩, more⟩
    · rintro ⟨⟨few, least, held, total, over⟩, more⟩
      have le := Nat.le_trans held total
      exact ⟨(), ⟨few, least⟩, (), held, (), total, (), over, _,
        mulDiv_ok.mpr ⟨some_ few le, Nat.lt_of_le_of_lt (share_le le) v.cash.toNat_lt, rfl⟩, more⟩
  refine (shape _).trans ?_
  have partFits (few : v.shares.toNat ≤ v.held.toNat) (held : v.held.toNat ≤ v.total.toNat) : part v < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (share_le (Nat.le_trans few held)) v.cash.toNat_lt
  by_cases none : v.delay = 0
  · have flag : (v.delay == 0) = true := by rw [none]; rfl
    have flag' : (v.delay != 0) = false := by rw [none]; rfl
    simp only [Scalar.eval_ok_bind, Scalar.eval_ite, flag, flag', ite_true, Scalar.eval_pure, Except.ok.injEq,
      Scalar.eval_ok_require, decide_eq_true_eq, Bool.false_and, Bool.false_eq_true, ite_false]
    unfold Fine outOf pay
    simp only [none, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, false_implies, true_and]
    constructor
    · rintro ⟨⟨few, least, held, total, over⟩, _, rfl, _, enough, rfl⟩
      rw [ite_self, UInt64.le_iff_toNat_le, nat (partFits held total)] at enough
      exact ⟨⟨few, least, held, total, over, enough⟩, by rw [ite_self]⟩
    · rintro ⟨⟨few, least, held, total, over, enough⟩, rfl⟩
      refine ⟨⟨few, least, held, total, over⟩, _, rfl, (), ?_, by rw [ite_self]⟩
      rwa [ite_self, UInt64.le_iff_toNat_le, nat (partFits held total)]
  · have flag : (v.delay == 0) = false := beq_eq_false_iff_ne.mpr none
    have flag' : (v.delay != 0) = true := bne_iff_ne.mpr none
    have small (held : v.shares.toNat ≤ v.held.toNat) (total : v.held.toNat ≤ v.total.toNat)
        (asked : v.shares.toNat ≤ v.requested.toNat) :
        (if UInt64.ofNat (part v) ≤ UInt64.ofNat (most v) then UInt64.ofNat (part v) else UInt64.ofNat (most v)) =
          UInt64.ofNat (pay v) ∧ (UInt64.ofNat (pay v)).toNat = pay v := by
      have a := partFits held total
      have b : most v < 2 ^ 64 := Nat.lt_of_le_of_lt (share_le asked) v.limit.toNat_lt
      have le : UInt64.ofNat (part v) ≤ UInt64.ofNat (most v) ↔ part v ≤ most v := by
        rw [UInt64.le_iff_toNat_le, nat a, nat b]
      unfold pay
      rw [ite_eq_right none]
      refine ⟨?_, nat (by omega)⟩
      by_cases less : part v ≤ most v
      · rw [ite_eq_left (le.mpr less), Nat.min_eq_left less]
      · rw [ite_eq_right (fun h => less (le.mp h)), Nat.min_eq_right (by omega)]
    simp only [Scalar.eval_ok_bind, Scalar.eval_ite, flag, flag', Bool.false_eq_true, ite_false, Scalar.eval_pure,
      Except.ok.injEq, Scalar.eval_ok_require, decide_eq_true_eq, Bool.true_and, beq_iff_eq]
    unfold Fine outOf
    simp only [none, ite_false, ne_eq, not_false_eq_true, true_and, true_implies]
    constructor
    · rintro ⟨⟨few, least, held, total, over⟩, _, ⟨_, asked, _, due, divided⟩, _, enough, rfl⟩
      obtain ⟨_, _, limited⟩ := mulDiv_ok.mp divided
      obtain rfl : _ = UInt64.ofNat (most v) := limited
      rw [UInt64.le_iff_toNat_le] at asked
      obtain ⟨same, is⟩ := small held total asked
      rw [same, UInt64.le_iff_toNat_le, is] at enough
      exact ⟨⟨few, least, held, total, over, ⟨asked, due⟩, enough⟩, by rw [← same]⟩
    · rintro ⟨⟨few, least, held, total, over, ⟨asked, due⟩, enough⟩, rfl⟩
      obtain ⟨same, is⟩ := small held total asked
      refine ⟨⟨few, least, held, total, over⟩, UInt64.ofNat (most v), ⟨(), UInt64.le_iff_toNat_le.mpr asked, (), due,
        mulDiv_ok.mpr ⟨some_ few asked, Nat.lt_of_le_of_lt (share_le asked) v.limit.toNat_lt, rfl⟩⟩, (), ?_, ?_⟩
      · rwa [same, UInt64.le_iff_toNat_le, is]
      · rw [← same]
end Percolator.Insurance.Proofs.WithdrawConditions
