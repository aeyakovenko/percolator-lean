import Percolator.Vault.Audit.Payout

/-!
# Percolator.Vault.Proofs.PayoutPromises

The promises of `Audit/Payout`.
-/
namespace Percolator.Vault.Audit.Payout

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.PercolatorVault Percolator.PercolatorVault.Payout

private theorem checked_ok {c : Prop} [Decidable c] {v r err : UInt64} :
    (if c then (Except.ok v : Except UInt64 UInt64) else .error err) = .ok r ↔ c ∧ r = v := by
  by_cases h : c
  · rw [ite_eq_left h]
    exact ⟨fun e => ⟨h, (Except.ok.inj e).symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => (nomatch e), fun ⟨h', _⟩ => absurd h' h⟩

private theorem add_ok {a b r : UInt64} :
    (Scalar.add a b).eval = .ok r ↔ a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b := checked_ok

private theorem sub_ok {a b r : UInt64} : (Scalar.sub a b).eval = .ok r ↔ b ≤ a ∧ r = a - b := checked_ok

private theorem mulDiv_ok {a b d r : UInt64} :
    (Scalar.mulDiv a b d).eval = .ok r ↔
      (d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64) ∧ r = UInt64.ofNat (a.toNat * b.toNat / d.toNat) := checked_ok

/-- Everything an accepted withdrawal did, in numbers. -/
private structure Facts (a : Accepted) where
  (part used : Nat)
  burn : 0 < a.s.burn.toNat
  held : a.s.burn.toNat ≤ a.s.shares.toNat
  all : a.s.shares.toNat ≤ a.s.total.toNat
  dead : DEAD_PV_SHARES.toNat ≤ a.s.total.toNat - a.s.burn.toNat
  lockup : a.s.deposited.toNat + a.s.lockup.toNat ≤ a.now.toNat
  sameSlot : a.s.positions = true → a.s.deposited < a.now
  due : a.s.delay ≠ 0 → a.s.burn ≤ a.s.pending ∧ a.s.unlock ≤ a.now
  isPart : part = a.s.burn.toNat * value a.s / a.s.total.toNat
  isUsed : used = if a.s.pending = 0 then 0 else taken a.s * a.s.cap.toNat / a.s.pending.toNat
  paid : a.p.payout.toNat = if a.s.delay = 0 then part else min part used
  free : a.p.payout.toNat ≤ a.s.free.toNat
  margin : a.p.payout ≠ 0 → a.s.margin.toNat * 5 ≤ value a.s - a.p.payout.toNat
  least : a.s.least.toNat ≤ a.p.payout.toNat
  closing : 0 < a.s.least.toNat ∨ a.s.burn = a.s.shares
  queued : taken a.s ≤ a.s.queued.toNat
  capped : used ≤ a.s.cap.toNat
  shares : a.p.shares.toNat = a.s.shares.toNat - a.s.burn.toNat
  total : a.p.total.toNat = a.s.total.toNat - a.s.burn.toNat
  pending : a.p.pending.toNat = a.s.pending.toNat - taken a.s
  newQueued : a.p.queued.toNat = a.s.queued.toNat - taken a.s
  cap : a.p.cap.toNat = a.s.cap.toNat - used

private theorem facts (a : Accepted) : Nonempty (Facts a) := by
  obtain ⟨s, now, p, ok⟩ := a
  simp only [pay, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Scalar.eval_ok_ite,
    add_ok, sub_ok, mulDiv_ok] at ok
  obtain ⟨_, c1, l, ⟨fitL, rfl⟩, _, c2, _, c3, v, ⟨fitV, rfl⟩, part, ⟨⟨-, fitP⟩, rfl⟩, used, usedIs, _, c4, _,
    c5, _, c6, q, ⟨hq, rfl⟩, cap, ⟨hc, rfl⟩, rfl⟩ := ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at c1 c2 c3 c4 c5 c6
  obtain ⟨⟨⟨b0, held⟩, all⟩, dead⟩ := c1
  have held' := UInt64.le_iff_toNat_le.mp held
  have all' := UInt64.le_iff_toNat_le.mp all
  have total : (s.total - s.burn).toNat = s.total.toNat - s.burn.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have value_ : (s.free + s.locked).toNat = value s := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt fitV]; rfl
  have lockup_ : (s.deposited + s.lockup).toNat = s.deposited.toNat + s.lockup.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fitL]
  have taken_ : (if s.burn ≤ s.pending then s.burn else s.pending).toNat = taken s := by
    unfold taken
    split
    next h =>
      have := UInt64.le_iff_toNat_le.mp h
      omega
    next h =>
      have := mt UInt64.le_iff_toNat_le.mpr h
      omega
  have part_ : (UInt64.ofNat (s.burn.toNat * (s.free + s.locked).toNat / s.total.toNat)).toNat =
      s.burn.toNat * value s / s.total.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fitP, value_]
  have used_ : used.toNat = if s.pending = 0 then 0 else taken s * s.cap.toNat / s.pending.toNat := by
    rcases usedIs with ⟨zero, is⟩ | ⟨some_, ⟨-, fit⟩, is⟩
    · rw [ite_eq_left (by simpa using zero), ← is]
      rfl
    · rw [ite_eq_right (by simpa using some_), is, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit, taken_]
  generalize partIs : UInt64.ofNat (s.burn.toNat * (s.free + s.locked).toNat / s.total.toNat) = part at *
  generalize payIs : (if (s.delay == 0 || decide (part ≤ used)) = true then part else used) = payout at *
  have payProp : (if s.delay = 0 ∨ part ≤ used then part else used) = payout := by
    rw [← payIs]
    simp
  rw [payProp] at c4 c5 c6
  have paid : payout.toNat = if s.delay = 0 then part.toNat else min part.toNat used.toNat := by
    rw [← payIs]
    by_cases d : s.delay = 0
    · simp [d]
    by_cases h : part ≤ used
    · have := UInt64.le_iff_toNat_le.mp h
      simp [d, h]
      omega
    · have := mt UInt64.le_iff_toNat_le.mpr h
      simp [d, h]
      omega
  have free := UInt64.le_iff_toNat_le.mp c4
  have valueFree : payout.toNat ≤ (s.free + s.locked).toNat := by
    rw [value_]
    unfold value
    omega
  have margin : payout ≠ 0 → s.margin.toNat * 5 ≤ value s - payout.toNat := by
    intro some_
    have := UInt64.le_iff_toNat_le.mp (c5.resolve_left some_)
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr valueFree), value_] at this
    change _ ≤ _ / 5 at this
    omega
  have takenQ := UInt64.le_iff_toNat_le.mp hq
  have capped := UInt64.le_iff_toNat_le.mp hc
  refine ⟨⟨part.toNat, used.toNat, UInt64.lt_iff_toNat_lt.mp b0, held', all', ?_, ?_, ?_, ?_, part_, used_, paid,
    free, margin, UInt64.le_iff_toNat_le.mp c6.1, ?_, taken_ ▸ takenQ, capped, ?_, total, ?_, ?_, ?_⟩⟩
  · have := UInt64.le_iff_toNat_le.mp dead
    change DEAD_PV_SHARES.toNat ≤ (s.total - s.burn).toNat at this
    rw [total] at this
    exact this
  · have := UInt64.le_iff_toNat_le.mp c2.1
    change (s.deposited + s.lockup).toNat ≤ now.toNat at this
    rw [lockup_] at this
    exact this
  · intro positions
    rcases c2.2 with none | later
    · exact absurd positions (by simp [show s.positions = false from none])
    · exact later
  · intro delayed
    rcases c3 with zero | due
    · exact absurd zero delayed
    · exact due
  · rcases c6.2 with some_ | last
    · exact .inl (UInt64.lt_iff_toNat_lt.mp some_)
    · exact .inr last
  · exact UInt64.toNat_sub_of_le _ _ held
  · change (s.pending - _).toNat = _
    rw [UInt64.toNat_sub_of_le, taken_]
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [taken_]
    unfold taken
    omega
  · change (s.queued - _).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ hq, taken_]
  · exact UInt64.toNat_sub_of_le _ _ hc

theorem onlyWhatIsDue : OnlyWhatIsDue := fun a => by
  obtain ⟨f⟩ := facts a
  exact ⟨UInt64.lt_iff_toNat_lt.mpr f.burn, UInt64.le_iff_toNat_le.mpr f.held, f.dead, f.lockup, f.sameSlot, f.due⟩

private theorem share_kept (value total burn payout : Nat) (h : payout ≤ burn * value / total)
    (_ : burn ≤ total) : value * (total - burn) ≤ (value - payout) * total := by
  have low : payout * total ≤ burn * value :=
    Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.div_mul_le_self _ _)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm value burn]
  omega

theorem paysExactly : PaysExactly := fun a => by
  obtain ⟨f⟩ := facts a
  unfold payout
  dsimp only
  rw [f.paid, f.isPart]
  split
  next => rfl
  next delayed =>
    have due := UInt64.le_iff_toNat_le.mp (f.due delayed).1
    have some_ : a.s.pending ≠ 0 := by
      intro zero
      have := f.burn
      simp [zero] at due
      omega
    have all : taken a.s = a.s.burn.toNat := Nat.min_eq_left due
    rw [f.isUsed, ite_eq_right some_, all]

theorem stayersKeep : StayersKeep := fun a => by
  obtain ⟨f⟩ := facts a
  have most : a.p.payout.toNat ≤ a.s.burn.toNat * value a.s / a.s.total.toNat := by
    rw [f.paid, ← f.isPart]
    split <;> omega
  rw [f.total]
  exact share_kept _ _ _ _ most (Nat.le_trans f.held f.all)

theorem affordable : Affordable := fun a => by
  obtain ⟨f⟩ := facts a
  exact ⟨UInt64.le_iff_toNat_le.mpr f.free, f.margin⟩

theorem atLeastWhatYouNamed : AtLeastWhatYouNamed := fun a => by
  obtain ⟨f⟩ := facts a
  refine ⟨UInt64.le_iff_toNat_le.mpr f.least, fun notLast => UInt64.lt_iff_toNat_lt.mpr ?_⟩
  rcases f.closing with some_ | last
  · exact Nat.lt_of_lt_of_le some_ f.least
  · exact absurd last notLast

theorem books : Books := fun a => by
  obtain ⟨f⟩ := facts a
  exact ⟨f.shares, f.total, f.pending, f.newQueued, f.queued, by rw [f.cap, f.isUsed]; rfl⟩

theorem queuedRefusedOnlyWhenShort : QueuedRefusedOnlyWhenShort := by
  intro s due queued refused waiting
  have most : payout s ≤ s.burn.toNat * value s / s.total.toNat := by
    unfold payout
    dsimp only
    split <;> omega
  have more : s.burn.toNat * value s / s.total.toNat ≤ waiting :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp due) (UInt64.le_iff_toNat_le.mp queued)))
  rcases refused with cash | ⟨-, margin⟩
  · exact .inl (by omega)
  · exact .inr (by omega)

theorem earningNeverGrows : EarningNeverGrows := fun a => by
  obtain ⟨f⟩ := facts a
  rw [f.shares, f.pending]
  have : taken a.s ≤ a.s.burn.toNat := Nat.min_le_left _ _
  omega

theorem works : Works := by
  intro s now b0 held all dead lockup sameSlot due pendingQueued fits free margin least closing
  have held' := UInt64.le_iff_toNat_le.mp held
  have all' := UInt64.le_iff_toNat_le.mp all
  have b0' : 0 < s.burn.toNat := UInt64.lt_iff_toNat_lt.mp b0
  have total : (s.total - s.burn).toNat = s.total.toNat - s.burn.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have fitL : s.deposited.toNat + s.lockup.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt lockup now.toNat_lt
  have value_ : (s.free + s.locked).toNat = value s :=
    (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt fits)
  have fitP : s.burn.toNat * value s / s.total.toNat < 2 ^ 64 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul ?_) fits
    exact Nat.mul_le_mul_right _ (Nat.le_trans held' all')
  let taken_ := if s.burn ≤ s.pending then s.burn else s.pending
  have takenNat : taken_.toNat = taken s := by
    unfold taken_ taken
    split
    next h =>
      have := UInt64.le_iff_toNat_le.mp h
      omega
    next h =>
      have := mt UInt64.le_iff_toNat_le.mpr h
      omega
  have takenPending : taken s ≤ s.pending.toNat := Nat.min_le_right _ _
  have usedFit : taken s * s.cap.toNat / s.pending.toNat ≤ s.cap.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ takenPending)
  obtain ⟨used, usedEval, usedNat⟩ : ∃ used : UInt64,
      (Scalar.ite (s.pending == 0) (Pure.pure 0) (Scalar.mulDiv taken_ s.cap s.pending)).eval = .ok used ∧
      used.toNat = taken s * s.cap.toNat / s.pending.toNat := by
    by_cases zero : s.pending = 0
    · refine ⟨0, Scalar.eval_ok_ite.mpr (.inl ⟨by simpa using zero, rfl⟩), ?_⟩
      simp [zero]
    have fit : taken_.toNat * s.cap.toNat / s.pending.toNat < 2 ^ 64 := by
      rw [takenNat]
      exact Nat.lt_of_le_of_lt usedFit s.cap.toNat_lt
    refine ⟨UInt64.ofNat (taken_.toNat * s.cap.toNat / s.pending.toNat),
      Scalar.eval_ok_ite.mpr (.inr ⟨by simpa using zero, mulDiv_ok.mpr ⟨⟨zero, fit⟩, rfl⟩⟩), ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit, takenNat]
  let part_ := UInt64.ofNat (s.burn.toNat * (s.free + s.locked).toNat / s.total.toNat)
  have partNat : part_.toNat = s.burn.toNat * value s / s.total.toNat := by
    unfold part_
    rw [value_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fitP]
  let pay_ := if (s.delay == 0 || decide (part_ ≤ used)) = true then part_ else used
  have payNat : pay_.toNat = payout s := by
    unfold pay_ payout
    dsimp only
    by_cases d : s.delay = 0
    · simp [d, partNat]
    have all_ : taken s = s.burn.toNat := Nat.min_eq_left (UInt64.le_iff_toNat_le.mp (due d).1)
    rw [ite_eq_right d, ← partNat, ← all_, ← usedNat]
    by_cases h : part_ ≤ used
    · have := UInt64.le_iff_toNat_le.mp h
      simp [h]
      omega
    · have := mt UInt64.le_iff_toNat_le.mpr h
      simp [d, h]
      omega
  have valueFree : pay_ ≤ s.free + s.locked := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [value_, payNat]
    unfold value
    omega
  have hq : taken_ ≤ s.queued := UInt64.le_iff_toNat_le.mpr (by omega)
  have hc : used ≤ s.cap := UInt64.le_iff_toNat_le.mpr (by omega)
  refine ⟨⟨pay_, s.shares - s.burn, s.pending - taken_, s.cap - used, s.total - s.burn, s.queued - taken_⟩, ?_⟩
  unfold pay
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨b0, held⟩, all⟩, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  refine Scalar.eval_ok_bind.mpr ⟨_, add_ok.mpr ⟨fitL, rfl⟩, ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨UInt64.le_iff_toNat_le.mpr ?_, ?_⟩
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt fitL]
      exact lockup
    cases h : s.positions
    · exact .inl rfl
    · exact .inr (sameSlot h)
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    by_cases d : s.delay = 0
    · exact .inl d
    · exact .inr (due d)
  refine Scalar.eval_ok_bind.mpr ⟨_, add_ok.mpr ⟨fits, rfl⟩, ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨part_, mulDiv_ok.mpr ⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
  · intro zero
    simp [zero] at all'
    omega
  · rw [value_]
    exact fitP
  refine Scalar.eval_ok_bind.mpr ⟨used, usedEval, ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (by change pay_.toNat ≤ s.free.toNat; omega))
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    change pay_ = 0 ∨ s.margin ≤ (s.free + s.locked - pay_) / 5
    by_cases none_ : pay_ = 0
    · exact .inl none_
    have some_ : payout s ≠ 0 := fun zero => none_ (UInt64.toNat_inj.mp (payNat.trans zero))
    have := margin some_
    refine .inr (UInt64.le_iff_toNat_le.mpr ?_)
    change _ ≤ ((s.free + s.locked - pay_) / 5).toNat
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ valueFree, value_, payNat]
    change _ ≤ _ / 5
    omega
  refine Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr ?_, ?_⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨UInt64.le_iff_toNat_le.mpr (by
      have same : pay_ = if s.delay = 0 ∨ part_ ≤ used then part_ else used := by simp [pay_]
      rw [← same]
      omega), closing⟩
  refine Scalar.eval_ok_bind.mpr ⟨_, sub_ok.mpr ⟨hq, rfl⟩, ?_⟩
  refine Scalar.eval_ok_bind.mpr ⟨_, sub_ok.mpr ⟨hc, rfl⟩, ?_⟩
  rfl

end Percolator.Vault.Audit.Payout

