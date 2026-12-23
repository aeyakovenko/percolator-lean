import WdSentS
import Percolator.Insurance.Proofs.ForfeitPromises
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.WithdrawPromises
open LeanSVM LeanSVM.Verify
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Rec (Market)

theorem exactly : Withdraw.ExactlyThisManyAccounts := fun kind =>
  Attempt.exactlyOf (inner := Handler.signedEntry (withdrawGate kind) (withdraw kind) (withdrawCpi kind)
    (dupErr := PErr.aliasedAccounts)) (tooMany := Err.invalidArgument)
    fun d ok => d.row table (WithdrawConditions.row kind) ok (by cases kind <;> decide)

theorem satAdd_zero (x : UInt64) : InsuranceModule.satAdd64 x 0 = x := by
  unfold InsuranceModule.satAdd64
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64) - 0 = 0xFFFFFFFFFFFFFFFF by decide]
  refine (ite_eq_right fun more => ?_).trans (UInt64.add_zero x)
  have := UInt64.lt_iff_toNat_lt.mp more
  have := x.toNat_lt
  have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  omega

/-- The market is the pool's, in the words of `Forfeit`. -/
theorem lives_iff {kind : PoolKind} (w : Audit.Withdraw kind) (core : w.pool.before.percolatorProg = w.core.key)
    (live : LiveChain w.c) :
    insMktMatchesPool w.c w.pool.key w.mkt.key = true ↔ w.MarketLives := by
  unfold insMktMatchesPool Audit.Withdraw.MarketLives IsRecordOf
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
  have empty (none : w.mkt.old.lamports = 0) : w.mkt.old.data.size = 0 := by
    change (w.c.acctOrEmpty w.mkt.key).lamports = 0 at none
    change (w.c.acctOrEmpty w.mkt.key).data.size = 0
    unfold Chain.acctOrEmpty at none ⊢
    cases get : w.c.accts w.mkt.key with
    | none => rfl
    | some a => exact absurd (by rwa [get] at none) (live _ a get)
  constructor
  · rintro ⟨owner, size, magic, id⟩
    refine ⟨fun none => ?_, owner.trans core, size, magic, id⟩
    exact absurd (Nat.lt_of_lt_of_le (by decide : 0 < Market.size.toNat) (Nat.le_trans size (Nat.le_of_eq (empty none))))
      (Nat.lt_irrefl _)
  · rintro ⟨_, owner, size, magic, id⟩
    exact ⟨owner.trans core.symm, size, magic, id⟩

theorem nobodyIsStuck : Withdraw.NobodyIsStuck := by
  intro kind w f same well due free all least accepts empty signed different writable
  obtain ⟨c, pid, pool, receipt, owner, mkt⟩ : w.c = f.c ∧ w.pid = f.pid ∧ w.pool.key = f.pool.key ∧
      w.receipt.key = f.receipt.key ∧ w.owner.key = f.owner.key ∧ w.mkt.key = f.mkt.key := by
    unfold Audit.Withdraw.SameAs at same
    simpa only [Prod.mk.injEq] using same
  obtain ⟨_, _, _, _, ⟨isReceipt, ofPool, ofOwner, isPool, market, dex, mint, core, other, kinds, _⟩, _⟩ := id well
  obtain ⟨some_, held, total, _, _⟩ := id due
  have poolIs : f.poolAt f.c = InsPoolView.readBytes w.pool.old.data := by
    unfold Forfeit.poolAt
    rw [← c, ← pool]
    rfl
  have receiptIs : f.receiptAt f.c = InsReceiptView.readBytes w.receipt.old.data := by
    unfold Forfeit.receiptAt
    rw [← c, ← receipt]
    rfl
  have forfeits (worthless : w.shares * (insPoolNav w.c w.pool.key w.mkt.key).toNat / w.total = 0) : f.ok := by
    refine ForfeitPromises.owner_can_forfeit f signed ⟨?_, ?_⟩ different ?_ ?_ ?_ ?_
    · rw [← c, ← pid, ← pool, ← receipt, ← owner]
      exact ⟨isReceipt.2.1, isReceipt.2.2.1, isReceipt.2.2.2, ofPool, ofOwner⟩
    · dsimp only
      rw [poolIs, ← c, ← pid, ← pool, ← mkt]
      exact ⟨isPool.2.1, Nat.le_of_eq isPool.2.2.1.symm, isPool.2.2.2, rfl, rfl, market, rfl⟩
    · intro a listed
      refine ⟨writable a listed, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · rw [← c, ← pool]
        exact isPool.1
      · rw [← c, ← receipt]
        exact isReceipt.1
    · rw [receiptIs, UInt64.lt_iff_toNat_lt]
      exact Nat.lt_of_lt_of_le some_ held
    · rw [receiptIs, poolIs]
      exact UInt64.le_iff_toNat_le.mpr total
    · unfold Forfeit.worth
      rw [receiptIs, poolIs, ← c, ← pool, ← mkt]
      rw [all] at worthless
      exact worthless
  by_cases lives : w.MarketLives
  · have matches_ := (lives_iff w core empty).mpr lives
    by_cases pays : 0 < w.payout
    · exact .inl (works_if w ⟨well, lives, due, by rw [least]; decide, by rw [least]; exact pays⟩ (accepts pays))
    have zero : w.payout = 0 := Nat.eq_zero_of_not_pos pays
    have part_ : w.shares * w.cash / w.total = 0 := by
      unfold Audit.Withdraw.payout at zero
      dsimp only at zero
      rwa [ite_eq_right free] at zero
    by_cases lent : kind = .insurance ∧ w.mkt.before.insFronted ≠ 0
    · exact .inr (.inr ⟨lives, zero, lent.1, lent.2⟩)
    refine .inr (.inl (forfeits ?_))
    rw [show insPoolNav w.c w.pool.key w.mkt.key = if w.pool.before.poolKind == 0 then
      InsuranceModule.satAdd64 w.mkt.before.insurance w.mkt.before.insFronted else w.mkt.before.buffer by
      unfold insPoolNav
      rw [matches_]
      rfl, kinds]
    cases kind with
    | insurance =>
      have none : w.mkt.before.insFronted = 0 := Classical.not_not.mp fun some_ => lent ⟨rfl, some_⟩
      rw [none, satAdd_zero]
      exact part_
    | buffer => exact part_
  · refine .inr (.inl (forfeits ?_))
    rw [show insPoolNav w.c w.pool.key w.mkt.key = 0 by
      unfold insPoolNav
      rw [ite_eq_right fun yes => lives ((lives_iff w core empty).mp yes)]]
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_div]

end Percolator.Insurance.Proofs.WithdrawPromises
