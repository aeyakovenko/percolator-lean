import Percolator.Insurance.Proofs.InsuranceAll

/-! The four last generated files about the pool's arithmetic (Verify/InsPoolNav, InsPoolRuns, InsMinShares and
InsFirstDeposit, deleted in ad29c408) from the pages of the insurance program.

* `InsPoolNav.insPoolTrace_nav_nondecreasing` is `conserved`.
* `payout_never_shrinks`, `buffer_payout_never_shrinks`: `InsPoolRuns.protected_payout_never_shrinks`, over real
  histories. The old one left out lending and bad debt. Here lending may happen between, as long as nothing is lent at
  the end.
* `min_shares`: `InsMinShares.ins_deposit_min_shares_bound`. A deposit is refused while insurance is lent, so its case
  with half of the insurance lent has the better bound too.
* `first_deposit`: `InsFirstDeposit.first_ins_deposit_locks_donation`. -/
set_option autoImplicit false
namespace DerivePoolRows
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Core.Audit Percolator.Core.Audit.Headline Percolator.Insurance.Audit.ShareValue

variable {ins core : Deployment} {k : Pubkey} {c c' : Chain} {es : List TxEntry}

/-- `(I₀ + F₀) * S ≤ (I + F) * S₀`, and `S > 0`: from any state to any later one that is not resolved. -/
theorem conserved (page : ShareValue.Promises) (was : Pooled ins core c k) (kind : (poolAt c k).poolKind = 0)
    (path : HistoryPath (AnyStep ins core) c es c') (before : Paired core c k) (after : Paired core c' k)
    (live : (marketOf c' k).status ≠ STATUS_RESOLVED) :
    0 < shares c' k ∧ insurers (marketOf c k) * shares c' k ≤ insurers (marketOf c' k) * shares c k := by
  obtain ⟨some_, value⟩ := page.1 ins core k c c' es was kind path after live
  have rules := (Insurance.Proofs.History.poolRulesStay ins c c' _ k was.1
    (Insurance.Proofs.ShareLoan.forUs_all path).choose_spec was.2.2.2.1).2.1
  have kind' : (poolAt c' k).poolKind = 0 := by
    rw [rules]
    exact kind
  unfold behind at value
  rw [Insurance.Proofs.ShareCore.backing_paired before, Insurance.Proofs.ShareCore.backing_paired after,
    ite_eq_left kind, ite_eq_left kind'] at value
  exact ⟨some_, value⟩

/-! ### Buffer over a history -/

/-- One step of both programs in which no position of the calls lost more than its own money. -/
def NoBadDebt (ins core : Deployment) (k : Pubkey) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  ∃ runs, ShareValue.Step ins core a e runs b ∧ (runs.map (lostBeyond core (poolAt a k))).sum = 0

theorem rules_kind {p q : Pool} {n : UInt64} (rules : q = { p with totalShares := n }) (kind : p.poolKind ≠ 0) :
    q.poolKind ≠ 0 := by
  rw [rules]
  exact kind

open Insurance.Proofs.ShareBuffer Insurance.Proofs.ShareCore Core.Proofs.Never in
theorem buffer_conserved (page : ShareValue.Promises) (was : Pooled ins core c k) (kind : (poolAt c k).poolKind ≠ 0)
    (path : HistoryPath (NoBadDebt ins core k) c es c') : NoLess core c c' k := by
  induction path with
  | nil => exact noLess_refl was.2.2.2.2.2.2
  | entry one _ ih =>
    obtain ⟨runs, step, none_⟩ := one
    obtain ⟨_, ours⟩ := forUs step
    obtain ⟨now, rules⟩ := pooled_then was ours (core_reached was.2.1 (forCore step))
    refine noLess_trans ?_ (ih now (rules_kind rules kind))
    rcases page.2.2.2.1 ins core k _ _ _ runs was kind step with fine | ⟨fewer, paid⟩
    · exact fine
    · rw [none_] at paid
      exact noLess_of now.2.2.2.2.2.2 fewer paid
  | reap _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.reap (.nil _)) (reached_then was.2.1 (.reap (.nil _)))
    exact noLess_trans (noLess_quiet was (.reap (.nil _)) (quiet_reap was.2.1.2.1))
      (ih now (rules_kind rules kind))
  | time slot accts _ ih =>
    obtain ⟨now, rules⟩ := pooled_then was (.time slot accts (.nil _))
      (reached_then was.2.1 (.time slot accts (.nil _)))
    exact noLess_trans (noLess_quiet was (.time slot accts (.nil _)) (quiet_time accts))
      (ih now (rules_kind rules kind))

/-! ### The four files -/

/-- What `n` shares get does not fall, if the cash for one share does not. -/
theorem part_mono {n x y s t cap : Nat} (pos : 0 < t) (more : x * t ≤ y * s) :
    min (n * x / s) cap ≤ min (n * y / t) cap := by
  rcases Nat.eq_zero_or_pos s with rfl | some_
  · simp
  · have part : n * x / s ≤ n * y / t := by
      refine (Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_mul_le_mul_right ?_ some_)
      calc n * x / s * t * s = n * x / s * s * t := Nat.mul_right_comm ..
        _ ≤ n * x * t := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ = n * (x * t) := Nat.mul_assoc ..
        _ ≤ n * (y * s) := Nat.mul_le_mul_left _ more
        _ = n * y * s := (Nat.mul_assoc ..).symm
    omega

/-- Whatever anybody does: what `n` waiting shares of an insurance pool get, at most `cap`, is not lower later, if the
    market is not resolved then and no insurance is lent then. -/
theorem payout_never_shrinks (page : ShareValue.Promises) (was : Pooled ins core c k)
    (kind : (poolAt c k).poolKind = 0) (path : HistoryPath (AnyStep ins core) c es c') (before : Paired core c k)
    (after : Paired core c' k) (live : (marketOf c' k).status ≠ STATUS_RESOLVED) (none_ : (marketOf c' k).insFronted = 0)
    (n cap : Nat) :
    min (n * (marketOf c k).insurance.toNat / shares c k) cap ≤
      min (n * (marketOf c' k).insurance.toNat / shares c' k) cap := by
  obtain ⟨some_, value⟩ := conserved page was kind path before after live
  refine part_mono some_ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_trans value ?_))
  unfold insurers
  rw [none_]
  exact Nat.le_refl _

/-- The same for a buffer pool, if no position lost more than its own money. -/
theorem buffer_payout_never_shrinks (page : ShareValue.Promises) (was : Pooled ins core c k)
    (kind : (poolAt c k).poolKind ≠ 0) (path : HistoryPath (NoBadDebt ins core k) c es c')
    (n cap : Nat) : min (n * behind core c k / shares c k) cap ≤ min (n * behind core c' k / shares c' k) cap := by
  obtain ⟨some_, value⟩ := buffer_conserved page was kind path
  exact part_mono some_ value

/-- `N` new shares or more are worth all but one part in `N + 1` of the deposit. -/
theorem min_shares_any (N A T C : Nat) (pos : 0 < A * T / C) (many : N ≤ A * T / C) :
    N * A / (N + 1) ≤ A * T / C * (C + A) / (T + A * T / C) := by
  have cash : 0 < C := Nat.pos_of_ne_zero fun z => by simp [z] at pos
  have up : A * T < (A * T / C + 1) * C := by
    rw [Nat.mul_comm]
    exact Nat.mul_comm A T ▸ Nat.mul_comm C _ ▸ Nat.lt_mul_div_succ (A * T) cash
  generalize A * T / C = M at *
  have low : N * A / (N + 1) * (N + 1) ≤ N * A := Nat.div_mul_le_self _ _
  have small : N * A / (N + 1) ≤ A := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ N))
  generalize N * A / (N + 1) = x at *
  refine (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le pos (Nat.le_add_left _ _))).mpr ?_
  have old : x * T ≤ M * C := by
    refine Nat.le_of_mul_le_mul_right (c := N + 1) ?_ (Nat.succ_pos _)
    calc x * T * (N + 1) = x * (N + 1) * T := Nat.mul_right_comm ..
      _ ≤ N * A * T := Nat.mul_le_mul_right _ low
      _ = N * (A * T) := Nat.mul_assoc ..
      _ ≤ N * ((M + 1) * C) := Nat.mul_le_mul_left _ (Nat.le_of_lt up)
      _ = N * (M + 1) * C := (Nat.mul_assoc ..).symm
      _ ≤ M * (N + 1) * C := Nat.mul_le_mul_right _ (by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm N M, Nat.mul_one, Nat.mul_one]
        exact Nat.add_le_add_left many _)
      _ = M * C * (N + 1) := Nat.mul_right_comm ..
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm M A]
  exact Nat.add_le_add old (Nat.mul_le_mul_right _ small)

/-- A deposit that gives 1000 shares or more is worth all but 1/1001 of what was paid, and with 10000 all but 1/10001. -/
theorem min_shares (d : Deposit) (ok : d.ok) (later : d.total ≠ 0) (only : Deposit.OnlyAndAlwaysIfAllowed) :
    (1000 ≤ d.minted → 1000 * d.amount / 1001 ≤ d.worth) ∧
    (10000 ≤ d.minted → 10000 * d.amount / 10001 ≤ d.worth) := by
  have pos := ((only.2 d).1 ok).2.2.1
  unfold Deposit.worth Deposit.newTotal
  rw [ite_eq_right later]
  unfold Deposit.minted at pos ⊢
  rw [ite_eq_right later] at pos ⊢
  exact ⟨min_shares_any 1000 _ _ _ pos, min_shares_any 10000 _ _ _ pos⟩

/-- The first deposit gives shares, each worth exactly one unit, and leaves 1000 more than was there before locked. So
    nobody can take out what lay there before. -/
theorem first_deposit (d : Deposit) (ok : d.ok) (first : d.total = 0) (only : Deposit.OnlyAndAlwaysIfAllowed)
    (page : Deposit.OnlyRoundingIsLost) :
    0 < d.minted ∧ d.newTotal - d.minted = d.cash + 1000 ∧ d.worth = d.minted := by
  have pos := ((only.2 d).1 ok).2.2.1
  have lost := (page d ok).2.1 first
  have total : d.newTotal = d.cash + d.amount := ite_eq_left first
  have minted : d.minted = d.amount - 1000 := ite_eq_left first
  omega

#print axioms conserved
#print axioms buffer_conserved
#print axioms payout_never_shrinks
#print axioms buffer_payout_never_shrinks
#print axioms min_shares
#print axioms first_deposit
end DerivePoolRows
