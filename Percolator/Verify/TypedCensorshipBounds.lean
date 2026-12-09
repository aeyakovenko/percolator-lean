/-
  Percolator.Verify.TypedCensorshipBounds
  PDD proofs for Issues #44, #45 and #42/#46 `ADL_MIN` invariant.
  Strictly `[propext, Classical.choice, Quot.sound]`; no placeholders, no custom axioms.
-/
import Percolator.Layout
import Percolator.Core.SimpleOps
import Percolator.Core.Kernels
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedAdlSafety
import LeanSVM.Verify.Specs
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedCensorshipBounds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator

/-! ## A.1  Model of the compiled speed limit -/

def D : Nat := 10000
theorem D_eq : BPS_DEN.toNat = D := rfl
theorem D_pos : 0 < D := by decide

def effMove (m cur last : Nat) : Nat := if cur = last + 1 ∧ 1 < m then m / 2 else m
def absd (p q : Nat) : Nat := if q ≥ p then q - p else p - q
def Within (p q e : Nat) : Prop := absd p q ≤ p * e / D

theorem Within.up {p q e : Nat} (h : Within p q e) : q * D ≤ p * (D + e) := by
  unfold Within absd at h; rw [Nat.mul_add]
  by_cases hq : q ≥ p
  · simp only [hq, ↓reduceIte] at h
    have := (Nat.le_div_iff_mul_le D_pos).mp h; have := Nat.sub_mul q p D; omega
  · have := Nat.mul_le_mul_right D (by omega : q ≤ p); omega

theorem Within.dn {p q e : Nat} (h : Within p q e) (he : e ≤ D) : p * (D - e) ≤ q * D := by
  unfold Within absd at h; by_cases hq : q ≥ p
  · have := Nat.mul_le_mul_right D hq; have := Nat.mul_le_mul_left p (Nat.sub_le D e); omega
  · simp only [hq, ↓reduceIte] at h
    have := (Nat.le_div_iff_mul_le D_pos).mp h
    have := Nat.sub_mul p q D; have := Nat.mul_sub p D e; have := he; omega

inductive Reach (m E : Nat) : Nat → Nat → Nat → Prop
  | done (s p : Nat) : Reach m E s p p
  | step (s s' p p' q : Nat) : s < s' → s' ≤ E → Within p p' (effMove m s' s) →
      Reach m E s' p' q → Reach m E s p q

def LegalWindow (m last t K p q : Nat) : Prop :=
  q = p ∨ ∃ s₀ p₁, t ≤ s₀ ∧ s₀ < t + K ∧ Within p p₁ (effMove m s₀ last) ∧ Reach m (t + K - 1) s₀ p₁ q

/-! ## A.2  Optimal-schedule dynamic programs -/

def hMove (m : Nat) : Nat := effMove m 1 0
theorem effMove_dt1 (m s : Nat) : effMove m (s + 1) s = hMove m := by unfold hMove effMove; simp
theorem effMove_ge2 (m s s' : Nat) (h : s + 2 ≤ s') : effMove m s' s = m := by
  unfold effMove; have : ¬ (s' = s + 1 ∧ 1 < m) := by omega
  simp [this]

def pairN (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D + hMove m)
  | r + 1 => ((pairN m r).2, max ((pairN m r).2 * (D + hMove m)) ((pairN m r).1 * (D + m) * D))
def Nb (m r : Nat) : Nat := (pairN m r).1

def pairL (m : Nat) : Nat → Nat × Nat
  | 0 => (1, D - hMove m)
  | r + 1 => ((pairL m r).2, min ((pairL m r).2 * (D - hMove m)) ((pairL m r).1 * (D - m) * D))
def Lo (m r : Nat) : Nat := (pairL m r).1

theorem Nb_zero (m : Nat) : Nb m 0 = 1 := rfl
theorem Nb_one (m : Nat) : Nb m 1 = D + hMove m := rfl
theorem Nb_add2 (m r : Nat) : Nb m (r + 2) = max (Nb m (r + 1) * (D + hMove m)) (Nb m r * (D + m) * D) := rfl
theorem Lo_zero (m : Nat) : Lo m 0 = 1 := rfl
theorem Lo_one (m : Nat) : Lo m 1 = D - hMove m := rfl
theorem Lo_add2 (m r : Nat) : Lo m (r + 2) = min (Lo m (r + 1) * (D - hMove m)) (Lo m r * (D - m) * D) := rfl

theorem Nb_step1 (m : Nat) : ∀ r, Nb m r * (D + hMove m) ≤ Nb m (r + 1)
  | 0 => by rw [Nb_zero, Nb_one]; omega
  | _ + 1 => by rw [Nb_add2]; exact Nat.le_max_left _ _
theorem Nb_stepD (m r : Nat) : Nb m r * D ≤ Nb m (r + 1) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nb_step1 m r)
theorem Nb_step2 (m r : Nat) : Nb m r * (D + m) * D ≤ Nb m (r + 2) := by rw [Nb_add2]; exact Nat.le_max_right _ _

theorem Nb_pad (m a : Nat) : ∀ k, Nb m a * D ^ k ≤ Nb m (a + k)
  | 0 => by simp
  | k + 1 =>
    Nat.le_trans (by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nb_pad m a k)) (Nb_stepD m _)
theorem Nb_ge_pow (m r : Nat) : D ^ r ≤ Nb m r := by simpa [Nb_zero] using Nb_pad m 0 r

theorem Lo_step1 (m : Nat) : ∀ r, Lo m (r + 1) ≤ Lo m r * (D - hMove m)
  | 0 => by rw [Lo_zero, Lo_one]; omega
  | _ + 1 => by rw [Lo_add2]; exact Nat.min_le_left _ _
theorem Lo_stepD (m r : Nat) : Lo m (r + 1) ≤ Lo m r * D :=
  Nat.le_trans (Lo_step1 m r) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
theorem Lo_step2 (m r : Nat) : Lo m (r + 2) ≤ Lo m r * (D - m) * D := by rw [Lo_add2]; exact Nat.min_le_right _ _

theorem Lo_pad (m a : Nat) : ∀ k, Lo m (a + k) ≤ Lo m a * D ^ k
  | 0 => by simp
  | k + 1 =>
    Nat.le_trans (Lo_stepD m _) (by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Lo_pad m a k))
theorem Lo_le_pow (m r : Nat) : Lo m r ≤ D ^ r := by simpa [Lo_zero] using Lo_pad m 0 r

private theorem pow_add2 (r k : Nat) : D ^ (r + k + 2) = D ^ r * D ^ k * D * D := by
  rw [show r + k + 2 = r + k + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ, Nat.pow_add]

/-! ## A.3  Universal upper/lower bounds over EVERY legal schedule -/

theorem reach_up {m E s p q : Nat} (h : Reach m E s p q) : ∀ r, E = s + r → q * D ^ r ≤ p * Nb m r := by
  induction h with
  | done _ _ => intro r _; exact Nat.mul_le_mul_left _ (Nb_ge_pow m r)
  | step s s' p p' q _ _ hw _ ih =>
    intro r hr; have hih := ih (E - s') (by omega)
    by_cases h1 : s' = s + 1
    · subst h1; rw [effMove_dt1] at hw; obtain rfl : r = E - (s + 1) + 1 := by omega
      have hA : q * D ^ (E - (s + 1) + 1) ≤ (p' * D) * Nb m (E - (s + 1)) := by
        rw [Nat.pow_succ]; have := Nat.mul_le_mul_right D hih; simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hB := Nat.mul_le_mul_right (Nb m (E - (s + 1))) hw.up
      exact Nat.le_trans hA (Nat.le_trans (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hB)
        (Nat.mul_le_mul_left _ (Nb_step1 m _)))
    · rw [effMove_ge2 m s s' (by omega)] at hw
      obtain ⟨k, hk⟩ : ∃ k, r = (E - s') + 2 + k := ⟨r - (E - s') - 2, by omega⟩
      rw [hk, show (E - s') + 2 + k = (E - s') + k + 2 by omega, pow_add2]
      have hA : q * (D ^ (E - s') * D ^ k * D * D) ≤ (p' * D) * (Nb m (E - s') * D ^ k) * D := by
        have := Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (D ^ k) hih))
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hB := Nat.mul_le_mul_right D (Nat.mul_le_mul hw.up (Nb_pad m (E - s') k))
      have hC := Nat.mul_le_mul_left p (Nb_step2 m (E - s' + k))
      calc q * (D ^ (E - s') * D ^ k * D * D) ≤ _ := hA
        _ ≤ (p * (D + m)) * Nb m (E - s' + k) * D := hB
        _ = p * (Nb m (E - s' + k) * (D + m) * D) := by ac_rfl
        _ ≤ _ := hC

theorem reach_dn {m E s p q : Nat} (hm : m ≤ D) (h : Reach m E s p q) :
    ∀ r, E = s + r → p * Lo m r ≤ q * D ^ r := by
  induction h with
  | done _ _ => intro r _; exact Nat.mul_le_mul_left _ (Lo_le_pow m r)
  | step s s' p p' q _ _ hw _ ih =>
    intro r hr; have hih := ih (E - s') (by omega)
    by_cases h1 : s' = s + 1
    · subst h1; rw [effMove_dt1] at hw; obtain rfl : r = E - (s + 1) + 1 := by omega
      have hh : hMove m ≤ D := by unfold hMove effMove; simp only; split <;> omega
      have hA : p * Lo m (E - (s + 1) + 1) ≤ (p * (D - hMove m)) * Lo m (E - (s + 1)) := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left p (Lo_step1 m _)
      have hB : (p * (D - hMove m)) * Lo m (E - (s + 1)) ≤ D * (p' * Lo m (E - (s + 1))) := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_right (Lo m _) (hw.dn hh)
      rw [Nat.pow_succ, show q * (D ^ (E - (s + 1)) * D) = D * (q * D ^ (E - (s + 1))) by ac_rfl]
      exact Nat.le_trans hA (Nat.le_trans hB (Nat.mul_le_mul_left _ hih))
    · rw [effMove_ge2 m s s' (by omega)] at hw
      obtain ⟨k, hk⟩ : ∃ k, r = (E - s') + 2 + k := ⟨r - (E - s') - 2, by omega⟩
      rw [hk, show (E - s') + 2 + k = (E - s') + k + 2 by omega, pow_add2]
      calc p * Lo m ((E - s') + k + 2) ≤ (p * (D - m)) * Lo m ((E - s') + k) * D := by
            simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left p (Lo_step2 m _)
        _ ≤ (p' * D) * (Lo m (E - s') * D ^ k) * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hw.dn hm) (Lo_pad m _ k))
        _ = D * (p' * Lo m (E - s')) * D ^ k * D := by ac_rfl
        _ ≤ D * (q * D ^ (E - s')) * D ^ k * D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hih))
        _ = q * (D ^ (E - s') * D ^ k * D * D) := by ac_rfl

theorem window_up {m last t K p q : Nat} (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (h : LegalWindow m last t K p q) : q * D ^ K ≤ p * ((D + m) * Nb m (K - 1)) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩; simp only [Nat.add_sub_cancel]
  rcases h with hqp | ⟨s₀, p₁, _, _, hw, hr⟩
  · rw [hqp, Nat.pow_succ, show p * ((D + m) * Nb m K') = p * (Nb m K' * (D + m)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nb_ge_pow m K') (by omega))
  · rw [effMove_ge2 m last s₀ (by omega)] at hw
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, t + (K' + 1) - 1 = s₀ + r₁ := ⟨t + K' - s₀, by omega⟩
    obtain ⟨o, ho⟩ : ∃ o, K' = r₁ + o := ⟨K' - r₁, by omega⟩; rw [ho, Nat.pow_succ, Nat.pow_add]
    have hA : q * (D ^ r₁ * D ^ o * D) ≤ (p₁ * D) * (Nb m r₁ * D ^ o) := by
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.mul_le_mul_right D (Nat.mul_le_mul_right (D ^ o) (reach_up hr r₁ hr₁))
    have hB : (p₁ * D) * (Nb m r₁ * D ^ o) ≤ p * ((D + m) * Nb m (r₁ + o)) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul hw.up (Nb_pad m r₁ o)
    exact Nat.le_trans hA hB

theorem window_dn {m last t K p q : Nat} (hm : m ≤ D) (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (h : LegalWindow m last t K p q) : p * ((D - m) * Lo m (K - 1)) ≤ q * D ^ K := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩; simp only [Nat.add_sub_cancel]
  rcases h with hqp | ⟨s₀, p₁, _, _, hw, hr⟩
  · rw [hqp, Nat.pow_succ, Nat.mul_comm (D ^ K') D]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Lo_le_pow m K'))
  · rw [effMove_ge2 m last s₀ (by omega)] at hw
    obtain ⟨r₁, hr₁⟩ : ∃ r₁, t + (K' + 1) - 1 = s₀ + r₁ := ⟨t + K' - s₀, by omega⟩
    obtain ⟨o, ho⟩ : ∃ o, K' = r₁ + o := ⟨K' - r₁, by omega⟩; rw [ho, Nat.pow_succ, Nat.pow_add]
    have h1 := Nat.mul_le_mul_left (p * (D - m)) (Lo_pad m r₁ o)
    have h2 := Nat.mul_le_mul_right (Lo m r₁ * D ^ o) (hw.dn hm)
    have h3 := Nat.mul_le_mul_right (D ^ o) (Nat.mul_le_mul_left D (reach_dn hm hr r₁ hr₁))
    calc p * ((D - m) * Lo m (r₁ + o)) ≤ (p * (D - m)) * (Lo m r₁ * D ^ o) := by
            rw [← Nat.mul_assoc]; exact h1
      _ ≤ D * (p₁ * Lo m r₁) * D ^ o := by
          rwa [show p₁ * D * (Lo m r₁ * D ^ o) = D * (p₁ * Lo m r₁) * D ^ o by ac_rfl] at h2
      _ ≤ q * (D ^ r₁ * D ^ o * D) := by
          rwa [show D * (q * D ^ r₁) * D ^ o = q * (D ^ r₁ * D ^ o * D) by ac_rfl] at h3

/-! ## A.4  From the compound-ratio bounds to `loss + liqFee ≤ eq₀` -/

open Percolator.Verify.TypedAdlSafety (ceilDivN le_ceilDivN_mul)

theorem surv_arith {PS qty p q eq₀ liqFee mm liq X R Lw : Nat}
    (hPS : 0 < PS) (hX : 0 < X) (hmm : mm ≤ D) (hliq : liq ≤ D)
    (hUpW : q * X ≤ p * R) (hDnW : p * Lw ≤ q * X)
    (hUp : R * (D + liq) ≤ X * (D + mm)) (hDn : X * (D - mm) ≤ Lw * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ := by
  have hloss : qty * absd p q / PS * PS ≤ qty * absd p q := Nat.div_mul_le_self _ _
  have hfee2 : liqFee * D * PS ≤ qty * q * liq := Nat.le_trans (Nat.mul_le_mul_right PS
    ((Nat.le_div_iff_mul_le D_pos).mp hFee))
      (by rw [Nat.mul_right_comm _ liq PS]; exact Nat.mul_le_mul_right liq (Nat.div_mul_le_self _ _))
  have hT : (qty * absd p q / PS + liqFee) * D * PS ≤ qty * absd p q * D + qty * q * liq := by
    have := Nat.mul_le_mul_right D hloss
    have : (qty * absd p q / PS + liqFee) * D * PS = qty * absd p q / PS * PS * D + liqFee * D * PS := by
      rw [Nat.add_mul, Nat.add_mul]; ac_rfl
    omega
  have hkey : (qty * absd p q / PS + liqFee) * D * PS ≤ qty * p * mm := by
    generalize (qty * absd p q / PS + liqFee) * D * PS = T at hT ⊢
    by_cases hqp : q ≥ p
    · rw [show absd p q = q - p by simp [absd, hqp]] at hT
      have : qty * (q - p) * D + qty * p * D = qty * q * D := by rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
      have h1 : (T + qty * p * D) * X ≤ qty * q * (D + liq) * X := by
        rw [Nat.mul_add (qty * q)]; exact Nat.mul_le_mul_right _ (by omega)
      have h5 : qty * q * (D + liq) * X ≤ qty * p * (X * (D + mm)) :=
        Nat.le_trans (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
            Nat.mul_le_mul_right (D + liq) (Nat.mul_le_mul_left qty hUpW)) (Nat.mul_le_mul_left _ hUp)
      have : qty * p * (X * (D + mm)) = qty * p * D * X + qty * p * mm * X := by
        rw [Nat.mul_add X, Nat.mul_add (qty * p)]; ac_rfl
      have : (T + qty * p * D) * X = T * X + qty * p * D * X := Nat.add_mul _ _ _
      exact Nat.le_of_mul_le_mul_right (by omega : T * X ≤ qty * p * mm * X) hX
    · rw [show absd p q = p - q by simp [absd, hqp]] at hT
      have : qty * (p - q) * D + qty * q * D = qty * p * D := by rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
      have : qty * q * liq + qty * q * (D - liq) = qty * q * D := by rw [← Nat.mul_add]; congr 1; omega
      have h2 : (T + qty * q * (D - liq)) * X ≤ qty * p * D * X := Nat.mul_le_mul_right _ (by omega)
      have h3 : qty * p * (X * (D - mm)) ≤ qty * q * (X * (D - liq)) := Nat.le_trans
        (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left (qty * p) hDn)
        (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.mul_le_mul_right (D - liq) (Nat.mul_le_mul_left qty hDnW))
      have : (T + qty * q * (D - liq)) * X = T * X + qty * q * (X * (D - liq)) := by rw [Nat.add_mul]; ac_rfl
      have : qty * p * (X * (D - mm)) + qty * p * mm * X = qty * p * D * X := by
        rw [Nat.mul_sub X, Nat.mul_sub (qty * p)]; have := Nat.mul_le_mul_left (qty * p * X) hmm
        simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at *; omega
      exact Nat.le_of_mul_le_mul_right (by omega : T * X ≤ qty * p * mm * X) hX
  have h1 : (qty * absd p q / PS + liqFee) * D * PS ≤ ceilDivN (qty * p) PS * mm * PS :=
    Nat.le_trans hkey (by rw [Nat.mul_right_comm _ mm PS]; exact Nat.mul_le_mul_right _ (le_ceilDivN_mul hPS))
  exact Nat.le_trans ((Nat.le_div_iff_mul_le D_pos).mpr (Nat.le_of_mul_le_mul_right h1 hPS)) hMm

theorem window_survival {m last t K p q qty PS eq₀ liqFee mm liq : Nat}
    (hm : m ≤ D) (hPS : 0 < PS) (hmm : mm ≤ D) (hliq : liq ≤ D) (hl : last + 2 ≤ t) (hK : 1 ≤ K)
    (hW : LegalWindow m last t K p q) (hUp : (D + m) * Nb m (K - 1) * (D + liq) ≤ D ^ K * (D + mm))
    (hDn : D ^ K * (D - mm) ≤ (D - m) * Lo m (K - 1) * (D - liq))
    (hMm : ceilDivN (qty * p) PS * mm / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * liq) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  surv_arith (R := (D + m) * Nb m (K - 1)) (Lw := (D - m) * Lo m (K - 1)) hPS
    (Nat.pow_pos D_pos) hmm hliq (window_up hl hK hW) (window_dn hm hl hK hW) hUp hDn hMm hFee

/-! ## A.5  Concrete exact-`K` theorems for `mmBps = 1000`, `liqFeeBps = 50` -/

private theorem sched_exact {m K last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS) (hl : last + 2 ≤ t)
    (hW : LegalWindow m last t K p q) (hm : m ≤ D) (hK : 1 ≤ K)
    (hU : (D + m) * Nb m (K - 1) * (D + 50) ≤ D ^ K * (D + 1000))
    (hD : D ^ K * (D - 1000) ≤ (D - m) * Lo m (K - 1) * (D - 50))
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  window_survival hm hPS (by decide) (by decide) hl hK hW hU hD hMm hFee

theorem censorship_schedule_m25_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 25 last t 71 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  sched_exact hPS hl hW (by decide) (by decide) (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m20_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 20 last t 89 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  sched_exact hPS hl hW (by decide) (by decide) (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m12_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 12 last t 149 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  sched_exact hPS hl hW (by decide) (by decide) (by decide +kernel) (by decide +kernel) hMm hFee

theorem censorship_schedule_m8_exact {last t p q qty PS eq₀ liqFee : Nat} (hPS : 0 < PS)
    (hl : last + 2 ≤ t) (hW : LegalWindow 8 last t 224 p q)
    (hMm : ceilDivN (qty * p) PS * 1000 / D ≤ eq₀) (hFee : liqFee ≤ (qty * q / PS * 50) / D) :
    qty * absd p q / PS + liqFee ≤ eq₀ :=
  sched_exact hPS hl hW (by decide) (by decide) (by decide +kernel) (by decide +kernel) hMm hFee

theorem dp_eq_closed_form :
    Nb 25 70 = ((D + 25) * D) ^ 35 ∧ Nb 25 71 = ((D + 25) * D) ^ 35 * (D + 12) ∧
    Nb 20 88 = (D + 10) ^ 88 ∧ Nb 12 148 = (D + 6) ^ 148 ∧ Nb 8 223 = (D + 4) ^ 223 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## A.6  Tightness: an explicit legal schedule breaking `K + 1` -/

def climbE (m g : Nat) : Nat := effMove m g 0
def climb (m : Nat) : List Nat → Nat → Nat
  | [], p => p | g :: gs, p => climb m gs (p + p * climbE m g / D)

theorem reach_climb (m E : Nat) : ∀ (gs : List Nat) (s p : Nat), (∀ g ∈ gs, 1 ≤ g) →
    s + gs.sum ≤ E → Reach m E s p (climb m gs p)
  | [], s, p, _, _ => Reach.done s p
  | g :: gs, s, p, hg, hs => by
    have hg1 := hg g (List.mem_cons_self ..); have hsum : (g :: gs).sum = g + gs.sum := List.sum_cons
    refine Reach.step s (s + g) p (p + p * climbE m g / D) _ (by omega) (by omega) ?_
      (reach_climb m E gs (s + g) _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (by omega))
    have : (s + g = s + 1) ↔ (g = 0 + 1) := by omega
    simp only [climbE, effMove, this, Within, absd]; simp

theorem window_of_climb {m last t K p : Nat} (gs : List Nat) (hgs : ∀ g ∈ gs, 1 ≤ g)
    (hsum : gs.sum + 1 ≤ K) (hl : last + 2 ≤ t) : LegalWindow m last t K p (climb m (2 :: gs) p) := by
  refine Or.inr ⟨t, p + p * climbE m 2 / D, Nat.le_refl _, by omega, ?_,
    reach_climb m (t + K - 1) gs t _ hgs (by omega)⟩
  have : ¬ (t = last + 1 ∧ 1 < m) := by omega
  simp [climbE, effMove, this, Within, absd]

theorem censorship_schedule_m25_tight :
    LegalWindow 25 0 2 72 100000000000 (climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000) / 1 +
      (1 * climb 25 (2 :: (List.replicate 35 2 ++ [1])) 100000000000 / 1 * 50) / D :=
  ⟨window_of_climb _ (by simp only [List.mem_append, List.mem_replicate, List.mem_singleton]; omega)
    (by decide +kernel) (by omega), by decide +kernel⟩

theorem censorship_schedule_m20_tight :
    LegalWindow 20 0 2 90 100000000000 (climb 20 (2 :: List.replicate 89 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 20 (2 :: List.replicate 89 1) 100000000000) / 1 +
      (1 * climb 20 (2 :: List.replicate 89 1) 100000000000 / 1 * 50) / D :=
  ⟨window_of_climb _ (by simp only [List.mem_replicate]; omega) (by decide +kernel) (by omega), by decide +kernel⟩

theorem censorship_schedule_m12_tight :
    LegalWindow 12 0 2 150 100000000000 (climb 12 (2 :: List.replicate 149 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 12 (2 :: List.replicate 149 1) 100000000000) / 1 +
      (1 * climb 12 (2 :: List.replicate 149 1) 100000000000 / 1 * 50) / D :=
  ⟨window_of_climb _ (by simp only [List.mem_replicate]; omega) (by decide +kernel) (by omega), by decide +kernel⟩

theorem censorship_schedule_m8_tight :
    LegalWindow 8 0 2 225 100000000000 (climb 8 (2 :: List.replicate 224 1) 100000000000) ∧
    ceilDivN (1 * 100000000000) 1 * 1000 / D <
      1 * absd 100000000000 (climb 8 (2 :: List.replicate 224 1) 100000000000) / 1 +
      (1 * climb 8 (2 :: List.replicate 224 1) 100000000000 / 1 * 50) / D :=
  ⟨window_of_climb _ (by simp only [List.mem_replicate]; omega) (by decide +kernel) (by omega), by decide +kernel⟩

/-! ## A.7  Link to the compiled `Core.SimpleOps.handleUpdateOracle` -/

theorem effU64_toNat (slot l m eff : UInt64) (hlt : l < slot)
    (hEff : eff = if (slot == l + 1) = true ∧ m > 1 then m >>> 1 else m) :
    eff.toNat = effMove m.toNat slot.toNat l.toNat := by
  have h1 : (l + 1).toNat = l.toNat + 1 :=
    toNat_add_eq (by have := slot.toNat_lt; have := lt_iff_toNat.mp hlt; have : (1 : UInt64).toNat = 1 := rfl; omega)
  unfold effMove; rw [hEff]; by_cases hc : (slot == l + 1) = true ∧ m > 1
  · have hm1 := lt_iff_toNat.mp hc.2; have hsl : slot.toNat = l.toNat + 1 := by rw [beq_iff_eq.mp hc.1, h1]
    have h1n : (1 : UInt64).toNat = 1 := rfl; rw [h1n] at hm1
    simp only [hc, hsl, hm1, and_self, ↓reduceIte, UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, h1n]
  · have hc' : ¬ (slot.toNat = l.toNat + 1 ∧ 1 < m.toNat) := fun ⟨a, b⟩ =>
      hc ⟨beq_iff_eq.mpr (eq_iff_toNat.mpr (by rw [h1, a])), lt_iff_toNat.mpr (by simpa using b)⟩
    simp only [hc, hc', ↓reduceIte]

theorem diffU64_toNat (new old : UInt64) :
    (if new ≥ old then new - old else old - new).toNat = absd old.toNat new.toNat := by
  unfold absd; by_cases hge : new ≥ old
  · have hn := le_iff_toNat.mp hge; simp only [hge, hn, ↓reduceIte, toNat_sub_eq hn]
  · have hn : new.toNat < old.toNat := Nat.lt_of_not_le fun hl => hge (le_iff_toNat.mpr hl)
    simp only [hge, show ¬ old.toNat ≤ new.toNat by omega, ↓reduceIte, toNat_sub_eq (Nat.le_of_lt hn)]

open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_effMaxMove_matches
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size →
        (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat < s.slot.toNat ∧
        (Market.read s' (AccountView.dataPtr mkt)).lastOracleSlot = s.slot ∧
        (¬ ((Market.read s (AccountView.dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).oiShort = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisShort = 0) →
          Within (Market.read s (AccountView.dataPtr mkt)).markPrice.toNat
            (Market.read s' (AccountView.dataPtr mkt)).markPrice.toNat
            (effMove (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat s.slot.toNat
              (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, _, _, hspec⟩ :=
    TypedOracleAdapterSpecs.core_op4_oracle_auth_and_clamp input s s' hLo hHi hNe h
  refine ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv => ?_⟩
  obtain ⟨_, _, hLast, hGt, hMark, _, _, _, hEff, hClamp, -⟩ := hspec hv
  refine ⟨UInt64.lt_iff_toNat_lt.mp hGt, hLast, fun hne => ?_⟩
  rcases hClamp with hEmpty | hDiff
  · exact absurd hEmpty hne
  · rw [Within, ← effU64_toNat _ _ _ _ hGt hEff, hMark, ← diffU64_toNat]; exact hDiff

open Percolator.TypedAccounts in
theorem compiled_handleUpdateOracle_is_reach_step
    (input : Ptr) (s s' : SvmState)
    (hLo : 400 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hNe : s.stackSp - 40 ≠ 0)
    (h : Core.SimpleOps.handleUpdateOracle input s = .ok () s') (E q : Nat) :
    ∃ mkt oracleAuth ix progId,
      Lifecycle.UpdateOracleAccs.unpack input s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (SpanValid (AccountView.dataPtr mkt) Market.size → s.slot.toNat ≤ E →
        (¬ ((Market.read s (AccountView.dataPtr mkt)).oiLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).oiShort = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = 0 ∧
            (Market.read s (AccountView.dataPtr mkt)).rawBasisShort = 0)) →
        Reach (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat E s.slot.toNat
          (Market.read s' (AccountView.dataPtr mkt)).markPrice.toNat q →
        Reach (Market.read s (AccountView.dataPtr mkt)).maxMoveBps.toNat E
          (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot.toNat
          (Market.read s (AccountView.dataPtr mkt)).markPrice.toNat q) := by
  obtain ⟨mkt, oracleAuth, ix, progId, hUnpack, hm⟩ :=
    compiled_handleUpdateOracle_effMaxMove_matches input s s' hLo hHi hNe h
  exact ⟨mkt, oracleAuth, ix, progId, hUnpack, fun hv hE hne hr =>
    let ⟨hGt, _, hW⟩ := hm hv; Reach.step _ _ _ _ _ hGt hE (hW hne) hr⟩

/-! ## B.1  `ADL_MIN` preservation on opens -/

theorem ratio_preserved_open (a b oi raw qty r : Nat) (hoi : 0 < oi)
    (h0 : a * raw ≤ b * oi) (hr : r * oi ≤ qty * raw) : a * (raw + r) ≤ b * (oi + qty) :=
  Nat.le_of_mul_le_mul_right (c := oi) (calc
    a * (raw + r) * oi = a * raw * oi + a * (r * oi) := by rw [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ ≤ b * oi * oi + qty * (a * raw) := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.add_le_add (Nat.mul_le_mul_right oi h0) (Nat.mul_le_mul_left a hr)
    _ ≤ b * (oi + qty) * oi := by
        simpa [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
          Nat.add_le_add_left (Nat.mul_le_mul_left qty h0) (b * oi * oi)) hoi

theorem postAdl_open_preserves_adl_min {qty oi raw add : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : Core.Kernels.postAdlRawAddU64 qty oi raw s = .ok add s') :
    (raw = 0 → add.toNat = qty.toNat) ∧
    (raw ≠ 0 → 0 < oi.toNat ∧ oi.toNat ≤ raw.toNat ∧ qty.toNat ≤ add.toNat ∧
      oi.toNat * (raw.toNat + add.toNat) ≤ (oi.toNat + qty.toNat) * raw.toNat ∧
      (ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
        ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat + qty.toNat) / (raw.toNat + add.toNat))) := by
  obtain ⟨hv, hpos, -⟩ := Core.Kernels.Specs.postAdlRawAddU64_spec hSp h
  refine ⟨fun h0 => by simp [hv, h0], fun hne => ?_⟩; obtain ⟨hoi, hle⟩ := hpos hne
  have hq : qty.toNat ≤ add.toNat ∧ add.toNat * oi.toNat ≤ qty.toNat * raw.toNat := by
    rw [hv]; simp only [hne, ↓reduceIte]; by_cases hEq : oi = raw
    · simp only [hEq, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [hEq, ↓reduceIte]; refine ⟨Nat.le_max_left _ _, ?_⟩
      rcases Nat.le_total qty.toNat (qty.toNat * raw.toNat / oi.toNat) with hc | hc
      · rw [Nat.max_eq_right hc]; exact Nat.div_mul_le_self _ _
      · rw [Nat.max_eq_left hc]; exact Nat.mul_le_mul_left _ hle
  refine ⟨hoi, hle, hq.1, by rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm oi.toNat add.toNat]; omega, fun hadl =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (ratio_preserved_open _ _ _ _ _ _ hoi
      ((Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le hoi hle)).mp hadl) hq.2)⟩

/-! ## B.2  `ADL_MIN` preservation on closes -/

private theorem min_u64_toNat_l (a b : UInt64) : (if a < b then a else b).toNat ≤ a.toNat := by
  by_cases h : a < b <;> simp only [h, ↓reduceIte] <;> u64_arith

theorem sideCapAndRedU64_spec {oi rMkt rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi rMkt rLeg qty s = .ok red s') :
    qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
    red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
  unfold Core.Kernels.sideCapAndRedU64 at h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  have hTail (cap : UInt64) (s1 : SvmState) (hs1 : Core.Kernels.Specs.StepOK s s1 8)
      (hC1 : cap.toNat * rMkt.toNat ≤ rLeg.toNat * oi.toNat) (hC2 : oi = rMkt → cap.toNat ≤ rLeg.toNat)
      (hk : (do SolanaM.require (qty ≤ cap) PErr.invalidParams
                let red0 ← Core.Kernels.proportionalRawRedU64 qty rLeg rMkt oi
                let red := if qty == cap then rLeg else red0
                SolanaM.require (red > 0 && rLeg >= red && rMkt >= red) PErr.invalidParams; pure red) s1 = .ok red s') :
      qty.toNat ≤ oi.toNat ∧ 0 < rMkt.toNat ∧ 0 < red.toNat ∧ red.toNat ≤ rLeg.toNat ∧
      red.toNat ≤ rMkt.toNat ∧ qty.toNat * rMkt.toNat ≤ red.toNat * oi.toNat := by
    obtain ⟨hqc, hk⟩ := SvmPeel.bind_require_ok hk; obtain ⟨red0, s2, h4, hk⟩ := (bind_ok_iff ..).mp hk
    obtain ⟨hr0, _⟩ := Core.Kernels.Specs.proportionalRawRedU64_spec
      (StackStep.room_after (need := 8) (k := 8) hSp hs1.1) h4
    obtain ⟨hrq, hk⟩ := SvmPeel.bind_require_ok hk; obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqc hrq
    refine ⟨by have := hreq.1.1; u64_arith, by have := hreq.2; u64_arith,
      lt_iff_toNat.mp hrq.1.1, le_iff_toNat.mp hrq.1.2, le_iff_toNat.mp hrq.2, ?_⟩
    by_cases hqeq : qty == cap
    · rw [ite_eq_left hqeq, beq_iff_eq.mp hqeq]; exact hC1
    · rw [ite_eq_right hqeq, hr0]; by_cases hz : oi = 0 ∨ rMkt = 0
      · rcases hz with rfl | rfl <;> simp [show qty.toNat = 0 by have := hreq.1.1; u64_arith]
      · rw [ite_eq_right hz]; by_cases hoe : oi = rMkt
        · rw [ite_eq_left hoe, show oi.toNat = rMkt.toNat from congrArg UInt64.toNat hoe]
          exact Nat.mul_le_mul_right _ (Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_trans (le_iff_toNat.mp hqc) (hC2 hoe)⟩)
        · rw [ite_eq_right hoe]; unfold Core.Kernels.Specs.propClampNat
          have hoiN : 0 < oi.toNat := Nat.pos_of_ne_zero fun h0 => hz (Or.inl (eq_iff_toNat.mpr h0))
          have hc := le_ceilDiv_mul (qty.toNat * rMkt.toNat) oi.toNat hoiN; rw [ceilDiv_eq] at hc
          rcases Nat.le_total (max 1 ((qty.toNat * rMkt.toNat + oi.toNat - 1) / oi.toNat)) rLeg.toNat with hm | hm
          · rw [Nat.min_eq_left hm]; exact Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
          · rw [Nat.min_eq_right hm]; exact Nat.le_trans (Nat.mul_le_mul_right _ (le_iff_toNat.mp hqc)) hC1
  by_cases hc : (oi == rMkt) = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨cap, s1, h2, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨hcap, hsEq⟩ := (pure_ok_iff ..).mp h2
    have hcN : cap.toNat ≤ rLeg.toNat := hcap ▸ min_u64_toNat_l rLeg oi; rw [hsEq] at h
    exact hTail cap s (Core.Kernels.Specs.StepOK.refl _ _)
      ((congrArg UInt64.toNat (beq_iff_eq.mp hc)) ▸ Nat.mul_le_mul_right _ hcN) (fun _ => hcN) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨q, s1, hq, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hqv, hs1⟩ := Core.Kernels.Specs.mulDiv64_step (hSp.mono (by omega)) hq
    obtain ⟨cap, s2, h2, h⟩ := (bind_ok_iff ..).mp h; obtain ⟨hcap, hsEq⟩ := (pure_ok_iff ..).mp h2; rw [hsEq] at h
    exact hTail cap s1 hs1 (Nat.le_trans (Nat.mul_le_mul_right _ (hcap ▸ min_u64_toNat_l q oi))
      (hqv ▸ Nat.div_mul_le_self _ _)) (fun he => absurd (beq_iff_eq.mpr he) hc) h

theorem ratio_preserved_close (a b oi rm qq rr : Nat) (hoi : 0 < oi)
    (h0 : a * rm ≤ b * oi) (hc : oi * rr ≤ qq * rm) : a * rr ≤ b * qq :=
  Nat.le_of_mul_le_mul_right (c := oi) (calc a * rr * oi = a * (oi * rr) := by ac_rfl
    _ ≤ qq * (a * rm) := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left a hc
    _ ≤ b * qq * oi := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left qq h0) hoi

theorem postAdl_close_preserves_adl_min {oi raw rLeg qty red : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : Core.Kernels.sideCapAndRedU64 oi raw rLeg qty s = .ok red s') :
    oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat ∧
    (0 < raw.toNat - red.toNat → ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat →
      ADL_MIN.toNat ≤ ADL_ONE.toNat * (oi.toNat - qty.toNat) / (raw.toNat - red.toNat)) := by
  obtain ⟨hqo, hraw, -, -, hrr, hmul⟩ := sideCapAndRedU64_spec hSp h
  obtain ⟨qq, hqq⟩ : ∃ qq, oi.toNat = qq + qty.toNat := ⟨oi.toNat - qty.toNat, by omega⟩
  obtain ⟨rr, hrr'⟩ : ∃ rr, raw.toNat = rr + red.toNat := ⟨raw.toNat - red.toNat, by omega⟩
  have hc : oi.toNat * (raw.toNat - red.toNat) ≤ (oi.toNat - qty.toNat) * raw.toNat := by
    rw [show raw.toNat - red.toNat = rr by omega, show oi.toNat - qty.toNat = qq by omega]
    rw [hqq, hrr'] at hmul ⊢
    simp only [Nat.mul_add, Nat.add_mul] at hmul ⊢
    have := Nat.mul_comm red.toNat qty.toNat; have := Nat.mul_comm red.toNat qq; have := Nat.mul_comm qq rr; omega
  refine ⟨hc, fun hpos hadl => ?_⟩
  have h0 := (Nat.le_div_iff_mul_le hraw).mp hadl
  have hoi : 0 < oi.toNat := Nat.pos_of_ne_zero fun h1 => by
    have hmin : ADL_MIN.toNat = 1000000 := rfl; rw [h1, hmin] at h0; omega
  exact (Nat.le_div_iff_mul_le hpos).mpr (ratio_preserved_close _ _ _ _ _ _ hoi h0 hc)

/-! ## B.3  Issue #45 — loser-funding ceiling overcharge -/

open Percolator.Verify.TypedAdlSafety (effQtyCeilNat rawB_le_thousand_eff raw_le_thousand_oi_of_adl_min) in
theorem active_funding_overcharge_bounded {oi raw fundE6 dK r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hdK : dK.toNat = fundE6.toNat * K_SCALE.toNat)
    (h : Math.mulDiv64Ceil oi dK raw s = .ok r s')
    (hraw : 0 < raw.toNat) (hadl : ADL_MIN.toNat ≤ ADL_ONE.toNat * oi.toNat / raw.toNat)
    (hf : 1 ≤ fundE6.toNat) (rawB : Nat) :
    oi.toNat * dK.toNat ≤ r.toNat * raw.toNat ∧ r.toNat ≤ oi.toNat * dK.toNat / raw.toNat + 1 ∧
    10 * fundE6.toNat ≤ oi.toNat * dK.toNat / raw.toNat ∧ 10 * r.toNat ≤ 11 * (oi.toNat * dK.toNat / raw.toNat) ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB ∧
    rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)
      ≤ effQtyCeilNat rawB oi.toNat raw.toNat / 10000000 := by
  obtain ⟨-, hr, -⟩ := Core.Kernels.Specs.mulDiv64Ceil_step hSp h
  have hr1000 := raw_le_thousand_oi_of_adl_min _ _ hraw hadl
  have hK : K_SCALE.toNat = 10000 := rfl; have hPS : POS_SCALE.toNat = 1000000 := rfl
  have hc1 : oi.toNat * dK.toNat ≤ r.toNat * raw.toNat := by
    simpa [ceilDiv_eq, hr] using le_ceilDiv_mul (oi.toNat * dK.toNat) raw.toNat hraw
  have hc2 : r.toNat ≤ oi.toNat * dK.toNat / raw.toNat + 1 := by
    simpa [ceilDiv_eq, hr] using ceilDiv_le_floorDiv_add_one (oi.toNat * dK.toNat) raw.toNat hraw
  have hid : 10 * fundE6.toNat ≤ oi.toNat * dK.toNat / raw.toNat := (Nat.le_div_iff_mul_le hraw).mpr (calc
    10 * fundE6.toNat * raw.toNat ≤ 10 * fundE6.toNat * (1000 * oi.toNat) := Nat.mul_le_mul_left _ hr1000
    _ = oi.toNat * dK.toNat := by rw [hdK, hK]; ac_rfl)
  have hge := Nat.div_le_of_le_mul (by rw [Nat.mul_comm raw.toNat r.toNat]; exact hc1)
  have hB : rawB * (r.toNat - oi.toNat * dK.toNat / raw.toNat) ≤ rawB := by
    simpa using Nat.mul_le_mul_left rawB (by omega : r.toNat - oi.toNat * dK.toNat / raw.toNat ≤ 1)
  refine ⟨hc1, hc2, hid, by omega, hB, ?_⟩
  rw [hPS, hK, show (1000000 * 10000 : Nat) = 1000 * 10000000 by decide,
    ← Nat.mul_div_mul_left (effQtyCeilNat rawB oi.toNat raw.toNat) 10000000 (by decide : 0 < 1000)]
  exact Nat.div_le_div_right (Nat.le_trans hB (rawB_le_thousand_eff rawB oi.toNat raw.toNat hraw hr1000))

end Percolator.Verify.TypedCensorshipBounds

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedCensorshipBounds."

section AxiomReport
open Percolator.Verify.TypedCensorshipBounds
#print axioms window_up
#print axioms window_dn
#print axioms window_survival
#print axioms censorship_schedule_m25_exact
#print axioms censorship_schedule_m20_exact
#print axioms censorship_schedule_m12_exact
#print axioms censorship_schedule_m8_exact
#print axioms censorship_schedule_m25_tight
#print axioms censorship_schedule_m20_tight
#print axioms censorship_schedule_m12_tight
#print axioms censorship_schedule_m8_tight
#print axioms dp_eq_closed_form
#print axioms compiled_handleUpdateOracle_effMaxMove_matches
#print axioms compiled_handleUpdateOracle_is_reach_step
#print axioms postAdl_open_preserves_adl_min
#print axioms postAdl_close_preserves_adl_min
#print axioms active_funding_overcharge_bounded
end AxiomReport
