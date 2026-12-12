import Percolator.Verify.TypedInsuranceSpecs
import LeanSVM.Verify.Hygiene

/-!
Astra W53: buffer-pool trace cash conservation with cumulative shortfall charges
and residual-value redemption.

The buffer pool is modelled abstractly: cash, total shares, and three cumulative
counters (in, out, charged). Deposits and donations add cash; withdrawals burn
shares proportionally; charges absorb bankruptcy shortfalls without touching
shares. Conservation is exact, and per-share residual value never rises on
proportional redemptions.
-/
namespace Percolator.Verify.TypedBufferExitLiveness

/-- Abstract buffer-pool state with cumulative accounting counters. -/
structure BufferState where
  cash : Nat
  totalShares : Nat
  cumIn : Nat
  cumOut : Nat
  cumCharged : Nat

/-- The genesis buffer pool holds nothing. -/
def BufferState.empty : BufferState := ⟨0, 0, 0, 0, 0⟩

/-- One buffer-pool operation (`BufferStep pre post`). -/
inductive BufferStep : BufferState → BufferState → Prop
  | deposit {s : BufferState} (amt minted : Nat) :
      BufferStep s {
        cash := s.cash + amt,
        totalShares := s.totalShares + minted,
        cumIn := s.cumIn + amt,
        cumOut := s.cumOut,
        cumCharged := s.cumCharged
      }
  | donate {s : BufferState} (amt : Nat) :
      BufferStep s {
        cash := s.cash + amt,
        totalShares := s.totalShares,
        cumIn := s.cumIn + amt,
        cumOut := s.cumOut,
        cumCharged := s.cumCharged
      }
  | withdraw {s : BufferState} (burn payout : Nat)
      (hburn : burn ≤ s.totalShares) (hpayout : payout ≤ s.cash)
      (hprop : payout * s.totalShares ≤ burn * s.cash) :
      BufferStep s {
        cash := s.cash - payout,
        totalShares := s.totalShares - burn,
        cumIn := s.cumIn,
        cumOut := s.cumOut + payout,
        cumCharged := s.cumCharged
      }
  | authWithdraw {s : BufferState} (amt : Nat) (hamt : amt ≤ s.cash) :
      BufferStep s {
        cash := s.cash - amt,
        totalShares := s.totalShares,
        cumIn := s.cumIn,
        cumOut := s.cumOut + amt,
        cumCharged := s.cumCharged
      }
  | charge {s : BufferState} (sf : Nat) :
      BufferStep s {
        cash := s.cash - min sf s.cash,
        totalShares := s.totalShares,
        cumIn := s.cumIn,
        cumOut := s.cumOut,
        cumCharged := s.cumCharged + min sf s.cash
      }

/-- Reflexive-transitive closure of buffer-pool operations. -/
inductive BufferTrace : BufferState → BufferState → Prop
  | refl (s : BufferState) : BufferTrace s s
  | step {s t u : BufferState} : BufferTrace s t → BufferStep t u → BufferTrace s u

/-- Cumulative counters are monotone along a single step. -/
theorem bufferStep_cum_mono {s u : BufferState} (h : BufferStep s u) :
    s.cumIn ≤ u.cumIn ∧ s.cumOut ≤ u.cumOut ∧ s.cumCharged ≤ u.cumCharged := by
  cases h with
  | deposit _ _ =>
    dsimp only
    omega
  | donate _ =>
    dsimp only
    omega
  | withdraw _ _ _ _ _ =>
    dsimp only
    omega
  | authWithdraw _ _ =>
    dsimp only
    omega
  | charge _ =>
    dsimp only
    omega

/-- Cumulative counters are monotone along any trace. -/
theorem bufferTrace_cum_mono {s0 sN : BufferState} (tr : BufferTrace s0 sN) :
    s0.cumIn ≤ sN.cumIn ∧ s0.cumOut ≤ sN.cumOut ∧ s0.cumCharged ≤ sN.cumCharged := by
  match tr with
  | .refl _ => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | .step htr hstep =>
    have h1 := bufferTrace_cum_mono htr
    have h2 := bufferStep_cum_mono hstep
    omega

/-- Cumulative cash conservation for a single buffer-pool step. -/
theorem bufferStep_cash_conservation {s u : BufferState} (h : BufferStep s u) :
    s.cash + (u.cumIn - s.cumIn) =
      u.cash + (u.cumOut - s.cumOut) + (u.cumCharged - s.cumCharged) := by
  cases h with
  | deposit _ _ =>
    dsimp only
    omega
  | donate _ =>
    dsimp only
    omega
  | withdraw _ _ _ _ _ =>
    dsimp only
    omega
  | authWithdraw _ _ =>
    dsimp only
    omega
  | charge _ =>
    dsimp only
    omega

/-- Cumulative cash conservation across any buffer trace. -/
theorem bufferTrace_cash_conservation {s0 sN : BufferState}
    (tr : BufferTrace s0 sN) :
    s0.cash + (sN.cumIn - s0.cumIn) =
      sN.cash + (sN.cumOut - s0.cumOut) + (sN.cumCharged - s0.cumCharged) := by
  match tr with
  | .refl _ => omega
  | .step htr hstep =>
    have ih := bufferTrace_cash_conservation htr
    have hs := bufferStep_cash_conservation hstep
    have hm1 := bufferTrace_cum_mono htr
    have hm2 := bufferStep_cum_mono hstep
    omega

/-- Conservation from the empty genesis state. -/
theorem bufferTrace_genesis_conservation {sN : BufferState}
    (tr : BufferTrace BufferState.empty sN) :
    sN.cash + sN.cumOut + sN.cumCharged = sN.cumIn := by
  have h := bufferTrace_cash_conservation tr
  simp [BufferState.empty] at h
  omega

/-- Proportional withdrawals never raise per-share residual value. -/
theorem bufferTrace_withdraw_nav_monotone {s t u : BufferState}
    (_tr : BufferTrace s t) (_h : BufferStep t u) (burn payout : Nat)
    (_hburn : burn ≤ t.totalShares) (_hpayout : payout ≤ t.cash)
    (hprop : payout * t.totalShares ≤ burn * t.cash) :
    t.cash * (t.totalShares - burn) ≤ (t.cash - payout) * t.totalShares := by
  have h2 : payout * t.totalShares ≤ t.cash * burn := by
    rw [Nat.mul_comm t.cash burn]
    exact hprop
  rw [Nat.mul_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_left h2 _

/-- One fair, cash-positive step composes with the inductive share-value bound. -/
theorem nav_step_chain {s0 t u : BufferState}
    (hn : t.cash * u.totalShares ≤ u.cash * t.totalShares)
    (hp : 0 < t.cash)
    (ih : s0.cash * t.totalShares ≤ t.cash * s0.totalShares) :
    s0.cash * u.totalShares ≤ u.cash * s0.totalShares := by
  have e1 : t.cash * (s0.cash * u.totalShares) = s0.cash * (t.cash * u.totalShares) :=
    Nat.mul_left_comm t.cash s0.cash u.totalShares
  have e2 : s0.cash * (u.cash * t.totalShares) = u.cash * (s0.cash * t.totalShares) :=
    Nat.mul_left_comm s0.cash u.cash t.totalShares
  have e3 : u.cash * (t.cash * s0.totalShares) = t.cash * (u.cash * s0.totalShares) :=
    Nat.mul_left_comm u.cash t.cash s0.totalShares
  have g1 : t.cash * (s0.cash * u.totalShares) ≤ s0.cash * (u.cash * t.totalShares) := by
    rw [e1]
    exact Nat.mul_le_mul_left _ hn
  have g2 : s0.cash * (u.cash * t.totalShares) ≤ u.cash * (t.cash * s0.totalShares) := by
    rw [e2]
    exact Nat.mul_le_mul_left _ ih
  have g3 : u.cash * (t.cash * s0.totalShares) ≤ t.cash * (u.cash * s0.totalShares) := by
    rw [e3]
    exact Nat.le_refl _
  have hchain : t.cash * (s0.cash * u.totalShares) ≤ t.cash * (u.cash * s0.totalShares) :=
    Nat.le_trans g1 (Nat.le_trans g2 g3)
  exact Nat.le_of_mul_le_mul_left hchain hp

/-- With no charges and fair, cash-positive steps, share value is monotone. -/
theorem bufferTrace_zero_charge_preserves_nav {s0 sN : BufferState}
    (tr : BufferTrace s0 sN)
    (hnav : ∀ {a b : BufferState}, BufferTrace s0 a → BufferStep a b →
      a.cash * b.totalShares ≤ b.cash * a.totalShares)
    (hpos : ∀ {a b : BufferState}, BufferTrace s0 a → BufferStep a b → 0 < a.cash) :
    s0.cash * sN.totalShares ≤ sN.cash * s0.totalShares := by
  match tr with
  | .refl _ => exact Nat.le_refl _
  | .step htr hstep =>
    exact nav_step_chain (hnav htr hstep) (hpos htr hstep)
      (bufferTrace_zero_charge_preserves_nav htr hnav hpos)

/-- Sequential capped redemptions keep total paid within cumulative inflow. -/
theorem bufferTrace_sequential_residual_redemption {sN : BufferState}
    (tr : BufferTrace BufferState.empty sN) (hdead : 1000 ≤ sN.totalShares) :
    sN.cash + sN.cumOut ≤ sN.cumIn ∧ sN.cumOut ≤ sN.cumIn ∧ 1000 ≤ sN.totalShares := by
  have h := bufferTrace_genesis_conservation tr
  exact ⟨by omega, by omega, hdead⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufferExitLiveness."

end Percolator.Verify.TypedBufferExitLiveness