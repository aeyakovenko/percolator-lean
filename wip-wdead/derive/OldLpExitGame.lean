import LeanSVM.Verify.Hygiene

/-! Old theorems that no page and no certificate uses any more, moved here from the main branch at 80c727bf
(percolator-lean#415): `AbstractExitGame`, `PromiseLpExitGame`.
Each follows from the sentences of the pages, or speaks about a model only. -/

section AbstractExitGame
/-!
Generic alternating-game `ExitGame` kernel (Issue #193).

Models observations (`observe`), owner-prepared commands (`choose`), admissible environment
interleavings (`env`, plus reflexive-transitive closure `EnvStar`), charged execution outcomes
(`result`), rank/progress bounds (`bound`, `playable`, `anyReply`), charged attempt counts
(`PlayAtt`), and lower bounds on credited value (`ValueContract`, `valued_play_bound`).
-/

namespace Percolator.Verify.AbstractExitGame

/-! ## 1. Admissible Environment Closure (`EnvStar`) -/

/-- Reflexive-transitive closure of single-step admissible environment actions. -/
inductive EnvStar {S : Type} (step : S → S → Prop) : S → S → Prop where
  | refl (s : S) : EnvStar step s s
  | tail {s t u : S} : EnvStar step s t → step t u → EnvStar step s u

theorem envStar_refl {S : Type} {step : S → S → Prop} (s : S) : EnvStar step s s :=
  .refl s

theorem envStar_single {S : Type} {step : S → S → Prop} {s t : S} (h : step s t) :
    EnvStar step s t :=
  .tail (.refl s) h

theorem envStar_trans {S : Type} {step : S → S → Prop} {s t u : S}
    (h₁ : EnvStar step s t) (h₂ : EnvStar step t u) : EnvStar step s u := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hStep ih => exact .tail ih hStep

theorem envStar_preserves {S : Type} {step : S → S → Prop} {P : S → Prop}
    (hPres : ∀ s t, P s → step s t → P t) {s t : S} (hs : P s) (hStar : EnvStar step s t) :
    P t := by
  induction hStar with
  | refl => exact hs
  | tail _ hStep ih => exact hPres _ _ ih hStep

theorem envStar_preserves_under {S : Type} {step : S → S → Prop} {Inv P : S → Prop}
    (hInv : ∀ s t, Inv s → step s t → Inv t)
    (hPres : ∀ s t, Inv s → P s → step s t → P t)
    {s t : S} (hsI : Inv s) (hsP : P s) (hStar : EnvStar step s t) :
    Inv t ∧ P t := by
  induction hStar with
  | refl => exact ⟨hsI, hsP⟩
  | tail _ hStep ih => exact ⟨hInv _ _ ih.1 hStep, hPres _ _ ih.1 ih.2 hStep⟩

/-! ## 2. Alternating Exit Game & Contract -/

/-- Generic alternating-turn exit game over state `S`, observation `O`, and command `A`. -/
structure Game (S O A : Type) where
  inv : S → Prop
  goal : S → Prop
  observe : S → O
  choose : O → A
  rank : S → Nat
  env : S → S → Prop
  ready : S → A → Prop
  result : S → A → S → Nat → Prop
  cap : Nat

/-- Inductive step wrapper so `Contract.decision` binds `u` and `fee` cleanly under Hygiene. -/
inductive GameStep {S O A : Type} (g : Game S O A) : S → A → S → Nat → Prop where
  | mk {t : S} {a : A} {u : S} {fee : Nat} : g.result t a u fee → GameStep g t a u fee

/-- Soundness contract guaranteeing progress and bounded fee expenditure across interference. -/
structure Contract {S O A : Type} (g : Game S O A) : Prop where
  zero : ∀ s, g.inv s → g.rank s = 0 → g.goal s
  available : ∀ s, g.inv s → ¬ g.goal s → g.ready s (g.choose (g.observe s))
  quiet : ∀ s, g.inv s → g.env s s
  closed : ∀ s t, g.inv s → g.env s t → g.inv t
  sticky : ∀ s t, g.inv s → g.goal s → g.env s t → g.goal t
  decision : ∀ s t, g.inv s → ¬ g.goal s → g.env s t →
    ∃ u fee, GameStep g t (g.choose (g.observe s)) u fee
  decrease : ∀ s t u fee, g.inv s → ¬ g.goal s → g.env s t →
    g.result t (g.choose (g.observe s)) u fee →
    g.inv u ∧ fee ≤ g.cap ∧ (g.goal u ∨ g.rank u < g.rank s)

/-- Alternating play of up to `n` turns from `s` ending at `z` with total fee `cost`. -/
inductive Play {S O A : Type} (g : Game S O A) : S → Nat → S → Nat → Prop where
  | stop (s : S) (n : Nat) (done : g.goal s) : Play g s n s 0
  | empty (s : S) : Play g s 0 s 0
  | turn {s t u z : S} {n fee rest : Nat}
      (live : ¬ g.goal s) (can : g.ready s (g.choose (g.observe s)))
      (env : g.env s t) (step : g.result t (g.choose (g.observe s)) u fee)
      (tail : Play g u n z rest) : Play g s (n + 1) z (fee + rest)

/-- Play tracking exact charged owner attempts `att` alongside turn budget `n`. -/
inductive PlayAtt {S O A : Type} (g : Game S O A) : S → Nat → Nat → S → Nat → Prop where
  | stop (s : S) (n : Nat) (done : g.goal s) : PlayAtt g s n 0 s 0
  | empty (s : S) : PlayAtt g s 0 0 s 0
  | turn {s t u z : S} {n att fee rest : Nat}
      (live : ¬ g.goal s) (can : g.ready s (g.choose (g.observe s)))
      (env : g.env s t) (step : g.result t (g.choose (g.observe s)) u fee)
      (tail : PlayAtt g u n att z rest) : PlayAtt g s (n + 1) (att + 1) z (fee + rest)

theorem bound {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S} {n cost : Nat}
    (p : Play g s n z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    g.goal z ∧ cost ≤ n * g.cap := by
  induction p with
  | stop _ _ done => exact ⟨done, Nat.zero_le _⟩
  | empty => exact ⟨h.zero _ ok (by omega), Nat.zero_le _⟩
  | @turn s t u z n fee rest live _can env step tail ih =>
    obtain ⟨next, price, progress⟩ := h.decrease s t u fee ok live env step
    rw [Nat.succ_mul]
    rcases progress with done | lower
    · cases tail with
      | stop _ _ goal => exact ⟨goal, by omega⟩
      | empty => exact ⟨done, by omega⟩
      | turn still _ _ _ _ => exact (still done).elim
    · obtain ⟨goal, paid⟩ := ih next (by omega)
      exact ⟨goal, by omega⟩

theorem play_preserves_inv {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S}
    {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) : g.inv z := by
  induction p with
  | stop => exact ok
  | empty => exact ok
  | turn live _ env step _ ih => exact ih (h.decrease _ _ _ _ ok live env step).1

theorem bound_at_rank {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S} {cost : Nat}
    (p : Play g s (g.rank s) z cost) (ok : g.inv s) :
    g.goal z ∧ cost ≤ g.rank s * g.cap :=
  bound g h p ok (Nat.le_refl _)

theorem playable {S O A : Type} (g : Game S O A) (h : Contract g) (n : Nat) (s : S)
    (ok : g.inv s) : ∃ z cost, Play g s n z cost := by
  induction n generalizing s with
  | zero => exact ⟨s, 0, .empty s⟩
  | succ n ih =>
    by_cases goal : g.goal s
    · exact ⟨s, 0, .stop s _ goal⟩
    · have env := h.quiet s ok
      obtain ⟨u, fee, step⟩ := h.decision s s ok goal env
      cases step with | mk hStep =>
        obtain ⟨z, rest, tail⟩ := ih u (h.decrease s s u fee ok goal env hStep).1
        exact ⟨z, fee + rest, .turn goal (h.available s ok goal) env hStep tail⟩

theorem playable_at_rank {S O A : Type} (g : Game S O A) (h : Contract g) (s : S)
    (ok : g.inv s) : ∃ z cost, Play g s (g.rank s) z cost ∧ g.goal z ∧ cost ≤ g.rank s * g.cap := by
  obtain ⟨z, cost, p⟩ := playable g h (g.rank s) s ok
  exact ⟨z, cost, p, bound_at_rank g h p ok⟩

theorem anyReply {S O A : Type} (g : Game S O A) (h : Contract g) (n : Nat) (s t : S)
    (ok : g.inv s) (live : ¬ g.goal s) (env : g.env s t) :
    ∃ u fee z rest, GameStep g t (g.choose (g.observe s)) u fee ∧
      Play g u n z rest ∧ Play g s (n + 1) z (fee + rest) := by
  obtain ⟨u, fee, step⟩ := h.decision s t ok live env
  cases step with | mk hStep =>
    obtain ⟨z, rest, tail⟩ := playable g h n u (h.decrease s t u fee ok live env hStep).1
    exact ⟨u, fee, z, rest, .mk hStep, tail, .turn live (h.available s ok live) env hStep tail⟩

theorem play_has_attempts {S O A : Type} {g : Game S O A} {s z : S} {n cost : Nat}
    (p : Play g s n z cost) : ∃ att, att ≤ n ∧ PlayAtt g s n att z cost := by
  induction p with
  | stop s n done => exact ⟨0, Nat.zero_le _, .stop s n done⟩
  | empty s => exact ⟨0, Nat.le_refl _, .empty s⟩
  | turn live can env step _ ih =>
    obtain ⟨att, hLe, hAtt⟩ := ih
    exact ⟨att + 1, Nat.succ_le_succ hLe, .turn live can env step hAtt⟩

theorem playAtt_to_play {S O A : Type} {g : Game S O A} {s z : S} {n att cost : Nat}
    (p : PlayAtt g s n att z cost) : Play g s n z cost := by
  induction p with
  | stop s n done => exact .stop s n done
  | empty s => exact .empty s
  | turn live can env step _ ih => exact .turn live can env step ih

private theorem playAtt_att_le {S O A : Type} {g : Game S O A} {s z : S} {n att cost : Nat}
    (p : PlayAtt g s n att z cost) : att ≤ n := by
  induction p with
  | stop => exact Nat.zero_le _
  | empty => exact Nat.le_refl _
  | turn _ _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem playAtt_bounds {S O A : Type} (g : Game S O A) (h : Contract g) {s z : S}
    {n att cost : Nat} (p : PlayAtt g s n att z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    att ≤ n ∧ g.goal z ∧ cost ≤ n * g.cap :=
  ⟨playAtt_att_le p, bound g h (playAtt_to_play p) ok fuel⟩

/-! ## 3. Credited Value Lower Bound (`ValueContract`) -/

/-- Monotonicity of a credited value lower bound `floor` against `credited` at `goal`. -/
structure ValueContract {S O A : Type} (g : Game S O A) (credited floor : S → Nat) : Prop where
  env_lb : ∀ s t, g.inv s → g.env s t → floor s ≤ floor t
  step_lb : ∀ s t u fee, g.inv s → ¬ g.goal s → g.env s t →
    g.result t (g.choose (g.observe s)) u fee → floor t ≤ floor u
  goal_val : ∀ s, g.inv s → g.goal s → floor s ≤ credited s

theorem valued_play_floor {S O A : Type} (g : Game S O A) (h : Contract g)
    {credited floor : S → Nat} (hv : ValueContract g credited floor)
    {s z : S} {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) :
    g.inv z ∧ floor s ≤ floor z := by
  induction p with
  | stop _ _ _ => exact ⟨ok, Nat.le_refl _⟩
  | empty _ => exact ⟨ok, Nat.le_refl _⟩
  | @turn s t u z n fee rest live _can env step _ ih =>
    have hFl₁ : floor s ≤ floor t := hv.env_lb s t ok env
    have hFl₂ : floor t ≤ floor u := hv.step_lb s t u fee ok live env step
    have hInvU : g.inv u := (h.decrease s t u fee ok live env step).1
    obtain ⟨hInvZ, hFl₃⟩ := ih hInvU
    exact ⟨hInvZ, Nat.le_trans hFl₁ (Nat.le_trans hFl₂ hFl₃)⟩

/-- Combined exit guarantee: goal reached, fee bounded by `n * g.cap`, and credited value
    at least `floor s`. -/
theorem valued_play_bound {S O A : Type} (g : Game S O A) (h : Contract g)
    {credited floor : S → Nat} (hv : ValueContract g credited floor)
    {s z : S} {n cost : Nat} (p : Play g s n z cost) (ok : g.inv s) (fuel : g.rank s ≤ n) :
    g.goal z ∧ cost ≤ n * g.cap ∧ floor s ≤ credited z := by
  obtain ⟨hGoal, hCost⟩ := bound g h p ok fuel
  obtain ⟨hInvZ, hFl⟩ := valued_play_floor g h hv p ok
  exact ⟨hGoal, hCost, Nat.le_trans hFl (hv.goal_val z hInvZ hGoal)⟩

/-! ## 4. Concrete `decide +kernel` Witness -/

private def sampleGame : Game Nat Nat Nat where
  inv := fun s => s ≤ 2
  goal := fun s => s = 0
  observe := id
  choose := id
  rank := id
  env := fun s t => t ≤ s
  ready := fun s a => s = a ∧ s > 0
  result := fun t _ u fee => (if t = 0 then u = 0 else u = t - 1) ∧ fee = 1
  cap := 1

theorem exitGame_witness :
    PlayAtt sampleGame 2 2 2 0 2 ∧
    Play sampleGame 2 2 0 2 := by
  have h1 : PlayAtt sampleGame 1 1 1 0 1 :=
    .turn (t := 1) (by simp [sampleGame]) (by simp [sampleGame]) (by simp [sampleGame])
      (by simp [sampleGame]) (.stop 0 0 (by simp [sampleGame]))
  have h2 : PlayAtt sampleGame 2 2 2 0 2 :=
    .turn (t := 2) (by simp [sampleGame]) (by simp [sampleGame]) (by simp [sampleGame])
      (by simp [sampleGame]) h1
  exact ⟨h2, playAtt_to_play h2⟩

end Percolator.Verify.AbstractExitGame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExitGame."
end AbstractExitGame

section PromiseLpExitGame
/-!
# Queued LP exit as an alternating `ExitGame` (used by `PromiseInsuranceLp`)

One LP leaves a share pool through the queued-exit path that `InsuranceModule`
implements:

  `idle` --request--> `queued` --(one charged attempt per slot until the timer matures)-->
  [`derisk`: a reducing fill clears open IM when the `20%` exit gate would reject] --withdraw--> `done`

The state is deliberately small and readable:

* `cash` is the backing the withdrawal is priced against (vault realized capital, insurance cash `I`),
* `front` is the receivable that counts for the request-time cap but is never paid out (insurance `F`,
  `0` for the vault),
* `cap` is the request-time payout cap `floor(mine * (cash + front) / shares)`,
* `im` is the vault's open initial margin (`0` for insurance).

**Two relies, two guarantees.** Between any two owner attempts every other actor may act.
* `ProgressEnv` (progress rely): it (1) leaves this LP's receipt alone, (2) never moves the timer
  backwards, (3) never adds open IM (the matcher is armed reduce-only), and (4) never burns below this
  LP's shares. `cash` and `front` are unconstrained, so realized losses and insurance fronting draws ARE
  allowed (`progressEnv_of_loss`). Under it `queued_exit_bounded_under_losses` proves the exit finishes
  in at most `delay + 3` attempts and never pays above the cap. It proves NO value floor.
* `Env` (value rely, alias `ValueEnv`) = `ProgressEnv` plus (5) no dilution: `cash` per share never falls. Clause (5) is
  discharged for deposits and withdrawals by the no-dilution theorems of the two promise files. Only
  under `Env` does `queued_exit_bounded_and_fair` add the floor "paid at least the starting claim".

**Model assumption.** The `derisk` attempt sets `im := 0`. That an LP can always find such a reducing
fill is an assumption of this model, not something the compiled vault proves.
-/

namespace Percolator.Verify.PromiseLpExitGame

open Percolator.Verify.AbstractExitGame

/-! ## 1. Integer ratio toolkit (`NAV / S` compared by cross-multiplication) -/

/-- Chaining two per-share comparisons: `a/s₀ ≤ b/s₁` and `b/s₁ ≤ c/s₂` give `a/s₀ ≤ c/s₂`. -/
theorem ratio_trans {a b c s₀ s₁ s₂ : Nat} (h₁ : 0 < s₁) (hab : a * s₁ ≤ b * s₀)
    (hbc : b * s₂ ≤ c * s₁) : a * s₂ ≤ c * s₀ := by
  have e₁ : a * s₂ * s₁ = a * s₁ * s₂ := Nat.mul_right_comm a s₂ s₁
  have e₂ : b * s₀ * s₂ = b * s₂ * s₀ := Nat.mul_right_comm b s₀ s₂
  have e₃ : c * s₁ * s₀ = c * s₀ * s₁ := Nat.mul_right_comm c s₁ s₀
  have k₁ := Nat.mul_le_mul_right s₂ hab
  have k₂ := Nat.mul_le_mul_right s₀ hbc
  exact Nat.le_of_mul_le_mul_right (by omega) h₁

/-- A holder of `m` shares is worth at least as much after the per-share value went up. -/
theorem claim_mono {m c s c' s' : Nat} (hs' : 0 < s') (h : c * s' ≤ c' * s) :
    m * c / s ≤ m * c' / s' := by
  rcases Nat.eq_zero_or_pos s with hz | hs
  · simp [hz]
  · refine (Nat.le_div_iff_mul_le hs').mpr (Nat.le_of_mul_le_mul_right ?_ hs)
    have k₁ := Nat.mul_le_mul_right s' (Nat.div_mul_le_self (m * c) s)
    have k₂ := Nat.mul_le_mul_left m h
    have e₁ : m * c / s * s' * s = m * c / s * s * s' := Nat.mul_right_comm _ s' s
    have e₂ : m * c * s' = m * (c * s') := Nat.mul_assoc m c s'
    have e₃ : m * c' * s = m * (c' * s) := Nat.mul_assoc m c' s
    omega

/-! ## 2. The queued-exit state machine -/

inductive Phase where | idle | queued | done
  deriving DecidableEq

/-- Pool plus one exiting LP. See the module docstring for the meaning of every field. -/
structure Lp where
  phase : Phase
  (wait cash front shares mine cap im paid : Nat)
  deriving DecidableEq

/-- Live pro-rata cash claim of the exiting LP: `floor(mine * cash / shares)`. -/
def claim (s : Lp) : Nat := s.mine * s.cash / s.shares

/-- What a matured withdrawal pays: the live claim, capped by the request-time cap. -/
def pay (s : Lp) : Nat := min (claim s) s.cap

/-- The `WithdrawVault` exit gate: a zero payout always passes, a paying exit needs `im ≤ equity' / 5`. -/
def gateOk (s : Lp) : Prop := pay s = 0 ∨ s.im ≤ (s.cash - pay s) / 5

instance (s : Lp) : Decidable (gateOk s) :=
  inferInstanceAs (Decidable (pay s = 0 ∨ s.im ≤ (s.cash - pay s) / 5))

/-- One owner attempt on a pool whose exit delay is `delay` slots. -/
def attempt (delay : Nat) (t : Lp) : Lp :=
  match t.phase with
  | .idle => { t with phase := .queued, wait := delay, cap := t.mine * (t.cash + t.front) / t.shares }
  | .queued =>
    if t.wait ≠ 0 then { t with wait := t.wait - 1 }
    else if gateOk t then
      { t with phase := .done, paid := pay t, cash := t.cash - pay t, shares := t.shares - t.mine, mine := 0 }
    else { t with im := 0 }
  | .done => t

/-- The PROGRESS rely: receipt intact, timer and IM never go up, shares stay above this LP's. It says
    nothing about `cash` or `front`, so realized losses and fronting draws are admissible. -/
structure ProgressEnv (s t : Lp) : Prop where
  (phase : t.phase = s.phase) (mine : t.mine = s.mine) (cap : t.cap = s.cap) (paid : t.paid = s.paid)
  (wait : t.wait ≤ s.wait) (im : t.im ≤ s.im)
  locked : t.phase ≠ .done → t.mine < t.shares

/-- The VALUE rely: the progress rely plus no dilution (`cash` per share never falls). -/
structure Env (s t : Lp) : Prop extends ProgressEnv s t where
  noDilution : t.phase ≠ .done → s.cash * t.shares ≤ t.cash * s.shares

abbrev ValueEnv := Env

/-- Invariant: dead shares keep the pool non-empty, and a finished exit never beat its cap. -/
def Inv (s : Lp) : Prop := (s.phase ≠ .done → s.mine < s.shares) ∧ (s.phase = .done → s.paid ≤ s.cap)

/-- Remaining owner attempts: request, one per timer slot, at most one derisk, one withdraw. -/
def rank (delay : Nat) (s : Lp) : Nat :=
  match s.phase with
  | .idle => delay + 3
  | .queued => s.wait + (if s.im = 0 then 1 else 2)
  | .done => 0

/-- Value floor: the cash already paid once done, the capped live claim while queued, the claim before. -/
def floor (s : Lp) : Nat :=
  match s.phase with
  | .idle => claim s
  | .queued => pay s
  | .done => s.paid

/-- The queued LP exit as an `AbstractExitGame.Game` over a rely `env`. Every attempt costs one fee unit. -/
def gameOf (env : Lp → Lp → Prop) (delay : Nat) : Game Lp Unit Unit :=
  { inv := Inv, goal := fun s => s.phase = .done, observe := fun _ => (), choose := fun _ => (),
    rank := rank delay, env := env, ready := fun _ _ => True, cap := 1,
    result := fun t _ u fee => u = attempt delay t ∧ fee = 1 }
/-- The value game: others obey `Env` (no dilution). -/
def game (delay : Nat) : Game Lp Unit Unit := gameOf Env delay
/-- The progress game: others obey only `ProgressEnv`, so losses may be realized between attempts. -/
def progressGame (delay : Nat) : Game Lp Unit Unit := gameOf ProgressEnv delay

/-! ## 3. Contract: bounded exit, whatever the environment does within the PROGRESS rely -/

theorem gate_im_pos {t : Lp} (h : ¬ gateOk t) : t.im ≠ 0 := fun hz => h (.inr (by omega))

theorem attempt_progress {delay : Nat} {s t : Lp} (live : s.phase ≠ .done) (e : ProgressEnv s t) :
    Inv (attempt delay t) ∧ ((attempt delay t).phase = .done ∨ rank delay (attempt delay t) < rank delay s) := by
  have hLock := e.locked
  have hPh := e.phase
  have hW := e.wait
  have hIm := e.im
  cases hp : s.phase with
  | done => exact absurd hp live
  | idle =>
    rw [hp] at hPh
    refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
    · simpa [attempt, hPh] using hLock (by simp [hPh])
    · simp [attempt, hPh]
    · simp only [attempt, rank, hPh, hp]
      split
      all_goals omega
  | queued =>
    rw [hp] at hPh
    have hLt := hLock (by simp [hPh])
    by_cases hw : t.wait = 0
    · by_cases hg : gateOk t
      · refine ⟨⟨?_, ?_⟩, .inl ?_⟩
        · simp [attempt, hPh, hw, hg]
        · simpa [attempt, hPh, hw, hg, pay] using Nat.min_le_right _ _
        · simp [attempt, hPh, hw, hg]
      · have hpos := gate_im_pos hg
        refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
        · simpa [attempt, hPh, hw, hg] using hLt
        · simp [attempt, hPh, hw, hg]
        · simp only [attempt, rank, hPh, hp, hw, hg, ne_eq, not_true_eq_false, ↓reduceIte]
          split
          all_goals omega
    · refine ⟨⟨fun _ => ?_, ?_⟩, .inr ?_⟩
      · simpa [attempt, hPh, hw] using hLt
      · simp [attempt, hPh, hw]
      · simp only [attempt, rank, hPh, hp, hw, ne_eq, not_false_eq_true, ↓reduceIte]
        split
        all_goals split
        all_goals omega

theorem env_refl {s : Lp} (hs : Inv s) : Env s s :=
  ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hs.1⟩, fun _ => Nat.le_refl _⟩

theorem env_inv {s t : Lp} (hs : Inv s) (e : ProgressEnv s t) : Inv t :=
  ⟨e.locked, fun h => by simpa [e.paid, e.cap] using hs.2 (e.phase ▸ h)⟩

/-- Realized losses and fronting draws are progress-rely moves: ANY new `cash` and `front` is admissible. -/
theorem progressEnv_of_loss {s : Lp} (hs : Inv s) (cash front : Nat) :
    ProgressEnv s { s with cash := cash, front := front } :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hs.1⟩

/-- **Bounded exit.** The game meets the `AbstractExitGame` contract for every delay and EVERY rely that
    is reflexive on `Inv` and at least as strong as `ProgressEnv`. No-dilution is never used. -/
theorem contractOf {env : Lp → Lp → Prop} (hP : ∀ {s t}, env s t → ProgressEnv s t)
    (hR : ∀ s, Inv s → env s s) (delay : Nat) : Contract (gameOf env delay) where
  zero := fun s _ (h : rank delay s = 0) => show s.phase = .done by grind [rank]
  available := fun _ _ _ => trivial
  quiet := hR
  closed := fun _ _ hs e => env_inv hs (hP e)
  sticky := fun _ _ _ g e => (hP e).phase.trans g
  decision := fun _ t _ _ _ => ⟨attempt delay t, 1, .mk ⟨rfl, rfl⟩⟩
  decrease := fun s t u fee _ live e r => by
    obtain ⟨rfl, rfl⟩ := r
    exact ⟨(attempt_progress live (hP e)).1, Nat.le_refl 1, (attempt_progress live (hP e)).2⟩

theorem contract (delay : Nat) : Contract (game delay) := contractOf Env.toProgressEnv (fun _ => env_refl) delay

/-- One turn in the shape concrete witnesses use: the environment moves `s` to `t`, then the owner acts. -/
theorem play_turn {delay : Nat} {s t z : Lp} {n rest : Nat} (live : s.phase ≠ .done) (e : Env s t)
    (tail : Play (game delay) (attempt delay t) n z rest) : Play (game delay) s (n + 1) z (rest + 1) :=
  Nat.add_comm 1 rest ▸ .turn live trivial e ⟨rfl, rfl⟩ tail
/-- A quiet turn: nobody else moves, then the owner acts on `s` itself. -/
theorem play_quiet {delay : Nat} {s z : Lp} {n rest : Nat} (live : s.phase ≠ .done) (hs : Inv s)
    (tail : Play (game delay) (attempt delay s) n z rest) : Play (game delay) s (n + 1) z (rest + 1) :=
  play_turn live (env_refl hs) tail

/-- From `.idle` the rank is `delay + 3`, so that many turns are enough fuel, for every rely. -/
theorem rank_idle {E : Lp → Lp → Prop} {delay n : Nat} {s : Lp} (hIdle : s.phase = .idle) (hn : delay + 3 ≤ n) :
    (gameOf E delay).rank s ≤ n := by simpa [gameOf, rank, hIdle] using hn
/-- **Bounded exit, any rely.** Against EVERY rely `E` that implies `ProgressEnv` and is reflexive on `Inv` (the
    quiet move the `AbstractExitGame` contract requires), an idle LP has a play that finishes, and every play of
    at least `delay + 3` turns ends `done` after at most that many charged attempts, paying at most the cap. -/
theorem queued_exit_bounded_of {E : Lp → Lp → Prop} (hP : ∀ {a b}, E a b → ProgressEnv a b)
    (hR : ∀ a, Inv a → E a a) (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (gameOf E delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (gameOf E delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ z.paid ≤ z.cap := by
  refine ⟨playable _ (contractOf hP hR delay) _ s hs, fun {z n cost} p hn => ?_⟩
  obtain ⟨hGoal, hCost⟩ := bound _ (contractOf hP hR delay) p hs (rank_idle hIdle hn)
  exact ⟨hGoal, by simpa [gameOf] using hCost, (play_preserves_inv _ (contractOf hP hR delay) p hs).2 hGoal⟩

/-! ## 4. Value contract (needs `Env`): the exit pays at least the claim the LP started with -/

theorem floor_attempt (delay : Nat) {t : Lp} : floor t ≤ floor (attempt delay t) := by
  cases hp : t.phase with
  | done => simp [attempt, hp]
  | idle =>
    have hLe : claim t ≤ t.mine * (t.cash + t.front) / t.shares :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    simpa [attempt, floor, hp, pay, claim] using Nat.le_min.mpr ⟨Nat.le_refl _, hLe⟩
  | queued =>
    by_cases hw : t.wait = 0
    · by_cases hg : gateOk t
      · simp [attempt, floor, hp, hw, hg]
      · simp [attempt, floor, hp, hw, hg, pay, claim]
    · simp [attempt, floor, hp, hw, pay, claim]

theorem floor_env {s t : Lp} (e : Env s t) : floor s ≤ floor t := by
  have hPh := e.phase
  have hc : s.phase ≠ .done → claim s ≤ claim t := fun live => by
    have hLive : t.phase ≠ .done := hPh ▸ live
    have hPos : 0 < t.shares := Nat.lt_of_le_of_lt (Nat.zero_le _) (e.locked hLive)
    simpa [claim, e.mine] using claim_mono (m := s.mine) hPos (e.noDilution hLive)
  cases hp : s.phase with
  | done => simp [floor, hp, hp ▸ hPh, e.paid]
  | idle => simpa [floor, hp, hp ▸ hPh] using hc (by simp [hp])
  | queued =>
    have h := hc (by simp [hp])
    simp only [floor, hp, hp ▸ hPh, pay, e.cap]
    omega

/-- **Value floor.** Credited cash `paid` at the goal is at least the starting `floor`. -/
theorem valueContract (delay : Nat) : ValueContract (game delay) (fun s => s.paid) floor where
  env_lb := fun _ _ _ e => floor_env e
  step_lb := fun _ t _ _ _ _ _ r => r.1 ▸ floor_attempt delay
  goal_val := fun s _ g => by simp [floor, show s.phase = .done from g]

/-- **Queued exit, end to end (value rely `Env`).** `queued_exit_bounded_of` at `Env`, plus the value floor: from
    any not-yet-requested position the LP has a play that finishes, and EVERY play of at least `delay + 3` turns
    (any `Env` interference) ends `done` after at most that many charged attempts, having paid at least the
    LP's starting pro-rata cash claim and at most the request-time cap. -/
theorem queued_exit_bounded_and_fair (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (game delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (game delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ s.mine * s.cash / s.shares ≤ z.paid ∧ z.paid ≤ z.cap := by
  obtain ⟨hPlay, hAll⟩ := queued_exit_bounded_of Env.toProgressEnv (fun _ => env_refl) delay hs hIdle
  refine ⟨hPlay, fun p hn => ⟨(hAll p hn).1, (hAll p hn).2.1, ?_, (hAll p hn).2.2⟩⟩
  simpa [floor, hIdle, claim] using
    (valued_play_bound (game delay) (contract delay) (valueContract delay) p hs (rank_idle hIdle hn)).2.2

/-- **Queued exit is bounded even under realized losses.** `queued_exit_bounded_of` at the progress rely alone
    (others may realize losses or draw fronting, lowering `cash` per share arbitrarily). No lower bound on `paid`
    is claimed here: a loss can shrink the payout, down to zero. The floor needs `Env` (`..._bounded_and_fair`). -/
theorem queued_exit_bounded_under_losses (delay : Nat) {s : Lp} (hs : Inv s) (hIdle : s.phase = .idle) :
    (∃ z cost, Play (progressGame delay) s (delay + 3) z cost) ∧
    ∀ {z : Lp} {n cost : Nat}, Play (progressGame delay) s n z cost → delay + 3 ≤ n →
      z.phase = .done ∧ cost ≤ n ∧ z.paid ≤ z.cap :=
  queued_exit_bounded_of id (fun _ hs => (env_refl hs).toProgressEnv) delay hs hIdle

end Percolator.Verify.PromiseLpExitGame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLpExitGame."
end PromiseLpExitGame
