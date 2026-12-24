import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Cranks
/-! The old censorship theorems (AbstractCensorshipBounds, and the censorship window of PromiseCoreOutageWindDown; its exit game is
not here) from the new 4d alone.
wfull's file, with the exact windows (`_tight`) added.

Old theorems of AbstractCensorshipBounds. A name without a file is in this one, `X.y` is in `X.lean`.
- censorship_schedule_m25_exact: m25
- censorship_schedule_m20_exact: m20
- censorship_schedule_m12_exact: m12
- censorship_schedule_m8_exact: m8
- censorship_schedule_m25_tight: tight
- censorship_schedule_m20_tight: tight
- censorship_schedule_m12_tight: tight
- censorship_schedule_m8_tight: tight
- window_survival: old_of_covers (from `MarginCoversMoves`, for the margin and fee of every market)
- dp_eq_closed_form: gone: internal, approved; nobody uses it; five equations between numbers of the old table
- compiled_handleUpdateOracle_effMaxMove_matches: update_within
- compiled_handleUpdateOracle_is_reach_step: update_is_step
- postAdl_open_preserves_adl_min: Shares.op11, Shares.op23 and Shares.Kept.least
- postAdl_close_preserves_adl_min: Shares.op11, Shares.op23, Shares.op15 and Shares.Kept.least
- active_funding_overcharge_bounded: CutSide.rounding, CutSide.small_in_proportion
- D_pos: helper: used only by stepRatio, surv_arith, window_survival
- effMove_dt1: helper: used only by reachBand
- effMove_ge2: helper: used only by reachBand, windowBand
- ratio_preserved_close: helper: used only by the two postAdl theorems, ratio_preserved_open, surv_arith
- ratio_preserved_open: helper: used only by postAdl_open_preserves_adl_min
- surv_arith: helper: used only by window_survival
- reach_climb: helper: used only by window_of_climb
- window_of_climb: helper: used only by brk, for the tight theorems
- effU64_toNat: helper: used only by compiled_handleUpdateOracle_effMaxMove_matches
- sideCapAndRedU64_spec: Shares.op11, Shares.op23, Shares.op15 (for a pure close, Shares.Kept is its inequality)
-/
set_option autoImplicit false
open Percolator Percolator.Core.Audit.Headline
namespace DeriveCensorship

/-! Old definitions, copied from main. -/
def D : Nat := 10000
def ceilDivN (x d : Nat) : Nat := (x + d - 1) / d
def effMove (m cur last : Nat) : Nat := if cur = last + 1 ∧ 1 < m then m / 2 else m
def absd (p q : Nat) : Nat := if q ≥ p then q - p else p - q
def Within (p q e : Nat) : Prop := absd p q ≤ p * e / D
inductive Reach (m E : Nat) : Nat → Nat → Nat → Prop
  | done (s p : Nat) : Reach m E s p p
  | step (s s' p p' q : Nat) : s < s' → s' ≤ E → Within p p' (effMove m s' s) → Reach m E s' p' q → Reach m E s p q
def LegalWindow (m last t K p q : Nat) : Prop :=
  q = p ∨ ∃ s₀ p₁, t ≤ s₀ ∧ s₀ < t + K ∧ Within p p₁ (effMove m s₀ last) ∧ Reach m (t + K - 1) s₀ p₁ q
/-- What each old theorem says of a move limit `m` and a window `K`, with the program's scale. -/
def Old (m K : Nat) : Prop := ∀ last t p q qty eq₀ liqFee : Nat, last + 2 ≤ t → LegalWindow m last t K p q →
  ceilDivN (qty * p) POS_SCALE.toNat * 1000 / D ≤ eq₀ → liqFee ≤ (qty * q / POS_SCALE.toNat * 50) / D →
  qty * absd p q / POS_SCALE.toNat + liqFee ≤ eq₀

/-- A price path: every update moves the price at most `e` parts in 10000. -/
def Path : List Nat → Nat → Nat → Prop
  | [], p, q => q = p
  | e :: es, p, q => ∃ p', (p' - p) + (p - p') ≤ p * e / 10000 ∧ Path es p' q
/-- 4d speaks of what price and funding take together. A price path alone is a case of it. -/
theorem takes_of_path (es : List Nat) : ∀ p q : Nat, Path es p q →
    ∃ loss, Takes es p q loss ∧ (q - p) + (p - q) ≤ loss := by
  induction es with
  | nil =>
    intro p q same
    have same : q = p := same
    exact ⟨0, ⟨same, rfl⟩, by omega⟩
  | cons e es ih =>
    rintro p q ⟨p', near, path⟩
    obtain ⟨rest, takes, le⟩ := ih p' q path
    exact ⟨(p' - p) + (p - p') + rest, ⟨p', _, rest, near, near, rfl, takes⟩, by omega⟩

theorem absd_eq (p q : Nat) : absd p q = (q - p) + (p - q) := by unfold absd; split <;> omega

theorem gaps_of_reach (k : Rec.Market) {E s p q : Nat} (run : Reach k.maxMoveBps.toNat E s p q) (inside : s ≤ E) :
    ∃ gaps : List Nat, (∀ g ∈ gaps, 0 < g) ∧ gaps.sum ≤ E - s ∧ Path (gaps.map (limit k)) p q := by
  induction run with
  | done s p => exact ⟨[], by simp, by simp, rfl⟩
  | step s s' p p' q lt le near _ ih =>
    obtain ⟨gaps, pos, sum, path⟩ := ih le
    refine ⟨(s' - s) :: gaps, ?_, ?_, p', ?_, path⟩
    · intro g mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · exact pos g mem
    · simp only [List.sum_cons]; omega
    · have same : limit k (s' - s) = effMove k.maxMoveBps.toNat s' s := by
        unfold limit effMove
        have : (s' - s = 1) ↔ (s' = s + 1) := by omega
        simp only [this]
      rw [same, ← absd_eq]
      exact near

theorem old_of_covers (k : Rec.Market) (K : Nat) (mm : k.mmBps = 1000) (liq : k.liqFeeBps = 50) (some : 1 ≤ K)
    (covers : Covers k K) : Old k.maxMoveBps.toNat K := by
  intro last t p q qty eq₀ fee gap window margin paid
  have use : ∀ gaps : List Nat, (∀ g ∈ gaps, 0 < g) → gaps.sum < K →
      Path (k.maxMoveBps.toNat :: gaps.map (limit k)) p q → qty * absd p q / POS_SCALE.toNat + fee ≤ eq₀ := by
    intro gaps pos sum path
    obtain ⟨loss, takes, le⟩ := takes_of_path _ p q path
    have := covers gaps pos sum p q loss qty fee takes (by rw [liq]; exact paid)
    rw [mm] at this
    rw [absd_eq]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ le)) _) ?_
    exact Nat.le_trans this margin
  rcases window with rfl | ⟨s₀, p₁, lo, hi, first, rest⟩
  · exact use [] (by simp) (by rw [List.sum_nil]; omega) ⟨q, by simp, rfl⟩
  · obtain ⟨gaps, pos, sum, path⟩ := gaps_of_reach k rest (by omega)
    refine use gaps pos (by omega) ⟨p₁, ?_, path⟩
    have full : effMove k.maxMoveBps.toNat s₀ last = k.maxMoveBps.toNat := by
      unfold effMove; rw [ite_eq_right_iff]; omega
    rw [← absd_eq, ← full]
    exact first

/-- A market with the settings of the old theorems. -/
def mk (z : Rec.Market) (m : UInt64) : Rec.Market := { z with mmBps := 1000, liqFeeBps := 50, maxMoveBps := m }

theorem m25 (new : MarginCoversMoves) (z : Rec.Market) : Old 25 71 :=
  old_of_covers (mk z 25) 71 rfl rfl (by decide) ((((new (mk z 25)).2.2 rfl rfl).1 rfl).1)
theorem m20 (new : MarginCoversMoves) (z : Rec.Market) : Old 20 89 :=
  old_of_covers (mk z 20) 89 rfl rfl (by decide) ((((new (mk z 20)).2.2 rfl rfl).2.1 rfl).1)
theorem m12 (new : MarginCoversMoves) (z : Rec.Market) : Old 12 149 :=
  old_of_covers (mk z 12) 149 rfl rfl (by decide) ((((new (mk z 12)).2.2 rfl rfl).2.2.1 rfl).1)
theorem m8 (new : MarginCoversMoves) (z : Rec.Market) : Old 8 224 :=
  old_of_covers (mk z 8) 224 rfl rfl (by decide) ((((new (mk z 8)).2.2 rfl rfl).2.2.2 rfl).1)

/-- `censorship_window_health_preservation`: four slots for every limit up to 200. A limit of 1 is outside the simple
    condition of 4d (b); there the window of 71 slots of a limit of 25 is larger. -/
theorem upTo200 (new : MarginCoversMoves) (z : Rec.Market) (m : Nat) (small : m ≤ 200) (not1 : m ≠ 1) : Old m 4 := by
  have val : (UInt64.ofNat m).toNat = m := by
    rw [UInt64.toNat_ofNat']; omega
  have covers : Covers (mk z (UInt64.ofNat m)) 4 := by
    refine (new (mk z (UInt64.ofNat m))).2.1 4 945 ?_ ?_ ?_
    · change (UInt64.ofNat m).toNat ≠ 1; omega
    · change (10000 + 945) * (10000 + 50) ≤ (10000 + 1000) * 10000; decide
    · change (4 + 1) * (UInt64.ofNat m).toNat * (10000 + 945) ≤ 945 * 20000; omega
  have := old_of_covers (mk z (UInt64.ofNat m)) 4 rfl rfl (by decide) covers
  change Old (UInt64.ofNat m).toNat 4 at this
  rwa [val] at this

/-- Limit 1: each move of at most 1 is also one of at most 12 = 25 / 2. -/
theorem one (new : MarginCoversMoves) (z : Rec.Market) : Old 1 4 := by
  intro last t p q qty eq₀ fee gap window
  refine m25 new z last t p q qty eq₀ fee gap ?_
  have wider : ∀ {p q a b : Nat}, a ≤ b → Within p q a → Within p q b := fun le h =>
    Nat.le_trans h (Nat.div_le_div_right (Nat.mul_le_mul_left _ le))
  have le : ∀ a b, effMove 1 a b ≤ effMove 25 a b := by intro a b; unfold effMove; split <;> split <;> omega
  have run : ∀ {s p q : Nat}, Reach 1 (t + 4 - 1) s p q → Reach 25 (t + 71 - 1) s p q := by
    intro s p q h
    induction h with
    | done s p => exact .done s p
    | step s s' p p' q lt inside near _ ih => exact .step s s' p p' q lt (by omega) (wider (le ..) near) ih
  rcases window with same | ⟨s₀, p₁, lo, hi, first, rest⟩
  · exact .inl same
  · exact .inr ⟨s₀, p₁, lo, by omega, wider (le ..) first, run rest⟩

/-! ### One slot more is too many (`_tight`)

4d says that with one slot more there is a path of price and funding that takes more than the margin. The old sentence
speaks of the price alone. So: whatever these updates take, a price that only climbs, as fast as it may, takes at least
as much and ends at least as high. -/

def top : List Nat → Nat → Nat
  | [], p => p
  | e :: es, p => top es (p + p * e / 10000)

theorem top_ge (es : List Nat) : ∀ p, p ≤ top es p := by
  induction es with
  | nil => exact fun p => Nat.le_refl p
  | cons e es ih => exact fun p => Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem takes_le_top (es : List Nat) : ∀ p P q loss : Nat, p ≤ P → Takes es p q loss →
    q ≤ top es P ∧ P + loss ≤ top es P := by
  induction es with
  | nil =>
    rintro p P q loss le ⟨rfl, rfl⟩
    exact ⟨le, Nat.le_refl _⟩
  | cons e es ih =>
    rintro p P q loss le ⟨p', now, rest, move, cost, rfl, more⟩
    have wide : p * e / 10000 ≤ P * e / 10000 := Nat.div_le_div_right (Nat.mul_le_mul_right e le)
    obtain ⟨high, sum⟩ := ih p' (P + P * e / 10000) q rest (by omega) more
    exact ⟨high, by change P + (now + rest) ≤ top es (P + P * e / 10000); omega⟩

theorem reach_top (m E : Nat) (k : Rec.Market) (is : k.maxMoveBps.toNat = m) : ∀ (gaps : List Nat) (s p : Nat),
    (∀ g ∈ gaps, 0 < g) → s + gaps.sum ≤ E → Reach m E s p (top (gaps.map (limit k)) p) := by
  intro gaps
  induction gaps with
  | nil => exact fun s p _ _ => .done s p
  | cons g gs ih =>
    intro s p pos sum
    have g0 := pos g List.mem_cons_self
    rw [List.sum_cons] at sum
    have same : effMove m (s + g) s = limit k g := by
      unfold effMove limit
      rw [is]
      have : (s + g = s + 1) ↔ (g = 1) := by omega
      simp only [this]
    refine .step s (s + g) p (p + p * limit k g / 10000) _ (by omega) (by omega) ?_ ?_
    · rw [same, Within, absd_eq]
      change (p + p * limit k g / 10000 - p) + (p - (p + p * limit k g / 10000)) ≤ p * limit k g / 10000
      omega
    · exact ih (s + g) _ (fun x h => pos x (List.mem_cons_of_mem _ h)) (by omega)

theorem not_old (k : Rec.Market) (K : Nat) (mm : k.mmBps = 1000) (liq : k.liqFeeBps = 50) (some : 1 ≤ K)
    (over : ¬ Covers k K) : ¬ Old k.maxMoveBps.toNat K := by
  intro old
  refine over fun gaps pos sum p q loss qty fee takes paid => ?_
  obtain ⟨high, total⟩ := takes_le_top _ p p q loss (Nat.le_refl p) takes
  have window : LegalWindow k.maxMoveBps.toNat 0 2 K p (top (k.maxMoveBps.toNat :: gaps.map (limit k)) p) := by
    refine .inr ⟨2, p + p * k.maxMoveBps.toNat / 10000, Nat.le_refl _, by omega, ?_,
      reach_top _ _ k rfl gaps 2 _ pos (by omega)⟩
    rw [Within, absd_eq]
    have : effMove k.maxMoveBps.toNat 2 0 = k.maxMoveBps.toNat := by simp [effMove]
    rw [this]
    change (p + p * k.maxMoveBps.toNat / 10000 - p) + (p - (p + p * k.maxMoveBps.toNat / 10000)) ≤
      p * k.maxMoveBps.toNat / 10000
    omega
  have feeHigh : fee ≤ (qty * top (k.maxMoveBps.toNat :: gaps.map (limit k)) p / POS_SCALE.toNat * 50) / D := by
    rw [liq] at paid
    exact Nat.le_trans paid (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ high))))
  have done := old 0 2 p _ qty _ fee (by omega) window (Nat.le_refl _) feeHigh
  rw [mm]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)) _) done
  rw [absd_eq]
  omega

theorem tight (new : MarginCoversMoves) (z : Rec.Market) :
    ¬ Old 25 72 ∧ ¬ Old 20 90 ∧ ¬ Old 12 150 ∧ ¬ Old 8 225 :=
  ⟨not_old (mk z 25) 72 rfl rfl (by decide) (((new (mk z 25)).2.2 rfl rfl).1 rfl).2,
    not_old (mk z 20) 90 rfl rfl (by decide) (((new (mk z 20)).2.2 rfl rfl).2.1 rfl).2,
    not_old (mk z 12) 150 rfl rfl (by decide) (((new (mk z 12)).2.2 rfl rfl).2.2.1 rfl).2,
    not_old (mk z 8) 225 rfl rfl (by decide) (((new (mk z 8)).2.2 rfl rfl).2.2.2 rfl).2⟩

#print axioms m25
#print axioms upTo200
#print axioms one
#print axioms tight
/-! ### One accepted Op 4 is one step of the window -/
section
open Percolator.Core.Audit.Cranks

/-- `compiled_handleUpdateOracle_effMaxMove_matches`. -/
theorem update_within (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) :
    d.mkt.before.lastOracleSlot.toNat < d.c.slot.toNat ∧ d.mkt.after.lastOracleSlot = d.c.slot ∧
    (¬ d.empty → Within d.mkt.before.markPrice.toNat d.mkt.after.markPrice.toNat
      (effMove d.mkt.before.maxMoveBps.toNat d.c.slot.toNat d.mkt.before.lastOracleSlot.toNat)) := by
  obtain ⟨-, -, -, -, -, -, -, -, later, -, -, budget, -⟩ := (works d).mp ok
  have late := UInt64.lt_iff_toNat_lt.mp later
  rw [(effect d ok).1]
  refine ⟨late, rfl, fun some => ?_⟩
  rw [ite_eq_right some] at budget
  have near := budget.2.1
  have next : (d.dt = 1) ↔ d.c.slot.toNat = d.mkt.before.lastOracleSlot.toNat + 1 := by
    unfold Price.dt
    omega
  have one : (1 < d.mkt.before.maxMoveBps) ↔ 1 < d.mkt.before.maxMoveBps.toNat := UInt64.lt_iff_toNat_lt
  unfold Price.budget Price.diff at near
  simp only [next, one] at near
  unfold Within effMove D
  rw [absd_eq]
  exact near

/-- `compiled_handleUpdateOracle_is_reach_step`. -/
theorem update_is_step (works : Price.Works) (effect : Price.Effect) (d : Price) (ok : d.ok) (some : ¬ d.empty)
    (E q : Nat) (inside : d.c.slot.toNat ≤ E)
    (rest : Reach d.mkt.before.maxMoveBps.toNat E d.c.slot.toNat d.mkt.after.markPrice.toNat q) :
    Reach d.mkt.before.maxMoveBps.toNat E d.mkt.before.lastOracleSlot.toNat d.mkt.before.markPrice.toNat q :=
  let step := update_within works effect d ok
  .step _ _ _ _ _ step.1 inside (step.2.2 some) rest

end

end DeriveCensorship
#print axioms DeriveCensorship.update_within
#print axioms DeriveCensorship.update_is_step
