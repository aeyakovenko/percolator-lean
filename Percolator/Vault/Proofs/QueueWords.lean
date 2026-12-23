import Percolator.Vault.Audit.Queue
import Percolator.Vault.Proofs.VaultQueueRecord
import LeanSVM.Verify.HandlerCpiWriteback

/-!
# Percolator.Vault.Proofs.QueueWords

Reading a record's words after an operation wrote some of them, and what `accrued` adds up to.
-/
namespace Percolator.Vault.Audit.Queue

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.PercolatorVault
open Percolator.PercolatorVault.Queue

/-! ## Reading words after writing words -/

theorem after_cons (a : ChainAcct) (off v : UInt64) (rest : Contract.Words) :
    afterWrites a ((off, v) :: rest) = afterWrites { a with data := patch a.data off.toNat (u64ToLeBytes v) } rest := by
  refine congrArg ChainAcct.data (words_apply_at _ _ rest _ _ ?_)
  simp [Contract.apply]

theorem after_size (ws : Contract.Words) (a : ChainAcct) : (afterWrites a ws).size = a.data.size := by
  induction ws generalizing a with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    rw [after_cons, ih]
    exact patch_size ..

/-- A word that no write overlaps is as before. -/
theorem read_outside (ws : Contract.Words) (a : ChainAcct) (p : Nat) (fit : p + 8 ≤ a.data.size)
    (apart : ∀ w ∈ ws, p + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ p) :
    byteArrayReadU64 (afterWrites a ws) p = byteArrayReadU64 a.data p := by
  induction ws generalizing a with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    rw [after_cons, ih _ (by rwa [patch_size]) fun w hw => apart w (List.mem_cons_of_mem _ hw)]
    exact HandlerCpiWriteback.byteArrayReadU64_patch_disjoint fit (apart (off, v) List.mem_cons_self)

/-- A written word that no later write overlaps holds its value. -/
theorem read_written (before rest : Contract.Words) (off v : UInt64) (a : ChainAcct)
    (fit : off.toNat + 8 ≤ a.data.size)
    (apart : ∀ w ∈ rest, off.toNat + 8 ≤ w.1.toNat ∨ w.1.toNat + 8 ≤ off.toNat) :
    byteArrayReadU64 (afterWrites a (before ++ (off, v) :: rest)) off.toNat = v := by
  induction before generalizing a with
  | nil =>
    rw [List.nil_append, after_cons, read_outside rest _ _ (by rwa [patch_size]) apart]
    exact Contract.byteArrayReadU64_patch_u64 fit
  | cons w more ih =>
    obtain ⟨o, u⟩ := w
    rw [List.cons_append, after_cons]
    exact ih _ (by rwa [patch_size])

theorem accrued_toNat (cum shares pending slot last : UInt64) :
    (accrued cum shares pending slot last).toNat =
      min (2 ^ 64 - 1) (cum.toNat + (shares.toNat - pending.toNat) * (slot.toNat - last.toNat)) := by
  have diff : ∀ x y : UInt64, (if x >= y then x - y else 0).toNat = x.toNat - y.toNat := by
    intro x y
    split
    next h => exact UInt64.toNat_sub_of_le _ _ h
    next h =>
      have : x.toNat < y.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
      simp
      omega
  have gap : (if slot > last then slot - last else 0).toNat = slot.toNat - last.toNat := by
    split
    next h => exact UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
    next h =>
      have : slot.toNat ≤ last.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
      simp
      omega
  have times : ∀ x y : UInt64, (PercolatorVault.satMul64 x y).toNat = min (2 ^ 64 - 1) (x.toNat * y.toNat) := by
    intro x y
    have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
    unfold PercolatorVault.satMul64
    split
    next zero =>
      have : x = 0 := by simpa using zero
      simp [this]
    next nonzero =>
      have pos : 0 < x.toNat := by
        refine Nat.pos_of_ne_zero fun z => nonzero ?_
        have : x = 0 := UInt64.toNat_inj.mp z
        simp [this]
      have bound : (y ≤ 0xFFFFFFFFFFFFFFFF / x) ↔ x.toNat * y.toNat ≤ 2 ^ 64 - 1 := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, top, Nat.le_div_iff_mul_le pos, Nat.mul_comm]
      split
      next fits =>
        have le := bound.mp fits
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
        omega
      next over =>
        have : ¬ x.toNat * y.toNat ≤ 2 ^ 64 - 1 := fun le => over (bound.mpr le)
        rw [top]
        omega
  have plus : ∀ x y : UInt64, (PercolatorVault.satAdd64 x y).toNat = min (2 ^ 64 - 1) (x.toNat + y.toNat) := by
    intro x y
    have top : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
    have small := y.toNat_lt
    have rest : (0xFFFFFFFFFFFFFFFF - y : UInt64).toNat = 2 ^ 64 - 1 - y.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), top]
    unfold PercolatorVault.satAdd64
    split
    next fits =>
      have := UInt64.le_iff_toNat_le.mp fits
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    next over =>
      have : ¬ x.toNat ≤ 2 ^ 64 - 1 - y.toNat := fun le => over (UInt64.le_iff_toNat_le.mpr (by omega))
      rw [top]
      omega
  unfold accrued
  rw [plus, times, diff, gap]
  omega

end Percolator.Vault.Audit.Queue
