import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.StructFrameAuto
import Percolator.GovernanceModule
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote
import LeanSVM.Verify.RecordAddress
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.TxEnv
import LeanSVM.Verify.QueryClose
import LeanSVM.Verify.HygieneCheck
import Percolator.Incentives.VaultReceipt
import Percolator.Incentives.Proofs.AddFirstWorks
import Percolator.Incentives.Proofs.AddTargetWorks
import Percolator.Incentives.Proofs.Applied
import Percolator.Incentives.Proofs.ApplyRateWorks
import Percolator.Incentives.Proofs.ApplyWeightWorks
import Percolator.Incentives.Proofs.Calls
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.Epoch
import Percolator.Incentives.Proofs.History
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.OpenCheckpointWorks
import Percolator.Incentives.Proofs.OpenPoolWorks
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.Twice
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect

/-! Old theorems that no page and no certificate uses any more, moved here from the main branch at 80c727bf
(percolator-lean#415): `AbstractExitGame`, `AbstractGovernanceSpecsCore`, `AbstractGovernanceSpecs`, `ClosedAccount`, `AbstractIncentivesSpecs`, `PromiseGovernanceAndIncentives`, `PromiseGovIncRewardFwd`.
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

section AbstractGovernanceSpecsCore
open LeanSVM LeanSVM.Verify Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
/-- Sum of `f 0 .. f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n
theorem sumTo_update (f : Nat → Nat) (e v n : Nat) :
    sumTo (fun x => if x = e then v else f x) n + (if e < n then f e else 0) =
      sumTo f n + if e < n then v else 0 := by
  induction n with grind [sumTo]
theorem sumTo_mono (f : Nat → Nat) {n m : Nat} (le : n ≤ m) : sumTo f n ≤ sumTo f m := by
  induction le with grind [sumTo]
/-! ## 5. Governance theorems -/
/-- `strictMajority` is exactly the natural-number strict majority `2 * yes > max(snapshot, live)`. -/
theorem strictMajority_iff (yes snapshot live : UInt64) :
    strictMajority yes snapshot live = true ↔ max snapshot.toNat live.toNat < 2 * yes.toNat := by
  simp only [strictMajority, gt_iff_lt, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_div,
    UInt64.reduceToNat, maxU64_toNat]
  omega
/-- `strictVetoMajority` requires positive supply, strict `> 50%` of `max(snapshot, live)`,
    and strictly more votes than `min(origYes, max(snapshot, live) - 1)`. -/
theorem strictVetoMajority_iff (vetoYes snapshot live origYes : UInt64) :
    strictVetoMajority vetoYes snapshot live origYes = true ↔
    0 < max snapshot.toNat live.toNat ∧
    max snapshot.toNat live.toNat / 2 < vetoYes.toNat ∧
    min origYes.toNat (max snapshot.toNat live.toNat - 1) < vetoYes.toNat := by
  simp only [strictVetoMajority, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    maxU64_toNat, minU64_toNat, UInt64.toNat_div, UInt64.reduceToNat]
  grind [maxU64_toNat, UInt64.toNat_sub_of_le, UInt64.le_iff_toNat_le]
/-- Unanimous proposals (`origYes ≥ supply`) can still be vetoed by a unanimous veto (`vetoYes ≥ supply`),
    and zero supply always rejects. -/
theorem strictVetoMajority_edge_cases (vetoYes snapshot live origYes : UInt64) :
    (max snapshot.toNat live.toNat = 0 → strictVetoMajority vetoYes snapshot live origYes = false) ∧
    (0 < max snapshot.toNat live.toNat → origYes.toNat < max snapshot.toNat live.toNat →
      strictVetoMajority vetoYes snapshot live origYes = true → origYes.toNat < vetoYes.toNat) ∧
    (0 < max snapshot.toNat live.toNat → max snapshot.toNat live.toNat ≤ origYes.toNat →
      (strictVetoMajority vetoYes snapshot live origYes = true ↔
        max snapshot.toNat live.toNat ≤ vetoYes.toNat)) := by
  rw [← Bool.not_eq_true, strictVetoMajority_iff]
  omega
/-- Vault balance and escrow ledger of one realm after any sequence of locks and unlocks. Each step carries
    exactly what `LockCoins.Effect` and `UnlockCoins.Effect` prove of the
    compiled handlers: a lock credits one escrow by the amount it transfers into the pinned vault, and an unlock
    debits one escrow by the amount it transfers out, never more than that escrow holds. The vault column is the
    SPL balance under the standard `TransferChecked` semantics, which this model assumes. `donated` covers coins
    sent to the vault outside the program. -/
inductive EscrowTrace : Nat → (Nat → Nat) → Prop
  | genesis (donated : Nat) : EscrowTrace donated fun _ => 0
  | lock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger →
      EscrowTrace (vault + amount) fun x => if x = i then ledger i + amount else ledger x
  | unlock {vault : Nat} {ledger : Nat → Nat} (i amount : Nat) : EscrowTrace vault ledger → amount ≤ ledger i →
      EscrowTrace (vault - amount) fun x => if x = i then ledger i - amount else ledger x
/-- Full-reserve escrow: after any sequence of locks and unlocks, the vault holds at least the sum of every
    finite set of escrow balances, so all voters can exit their whole principal at once, and in particular each
    single escrow is covered. -/
theorem gov_escrow_solvency_trace {vault : Nat} {ledger : Nat → Nat} (trace : EscrowTrace vault ledger) :
    (∀ n, sumTo ledger n ≤ vault) ∧ ∀ i, ledger i ≤ vault := by
  have sums (n : Nat) : sumTo ledger n ≤ vault := by
    induction trace generalizing n with
    | genesis donated => exact Nat.rec (Nat.zero_le _) (fun _ ih => ih) n
    | @lock _ ledger i amount _ ih => grind [sumTo_update ledger i (ledger i + amount) n]
    | @unlock _ ledger i amount _ held ih =>
      have whole : sumTo ledger i + ledger i ≤ _ := ih (i + 1)
      have widen := sumTo_mono ledger (n := n) (m := i)
      grind [sumTo_update ledger i (ledger i - amount) n]
  exact ⟨sums, fun i => Nat.le_trans (Nat.le_add_left ..) (sums (i + 1))⟩
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM.Input LeanSVM.CPI LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
/-! ## 1. `CpiHandlerFree` combinators and the `cpi_free` tactic -/
/-- The outcome of a step after replacing the CPI handler of its final state. -/
def swapStep {α : Type} (h : VerifyCpiHandler) : SvmStep α → SvmStep α
  | .ok v t => .ok v {t with cpiHandler := h}
  | .err e t => .err e {t with cpiHandler := h}
/-- A primitive commutes with a handler swap when its result and state do. -/
theorem cpiFree_step {α : Type} (m : SolanaM α)
    (swap : ∀ s h, m {s with cpiHandler := h} = swapStep h (m s)) : CpiHandlerFree m := fun h s _ _ run =>
  (swap s h).trans (congrArg (swapStep h) run)
theorem cpiFree_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : CpiHandlerFree m) (hf : ∀ a, CpiHandlerFree (f a)) : CpiHandlerFree (m >>= f) := fun h2 s s' b h =>
  let ⟨a, s1, h1, h2'⟩ := (bind_ok_iff m f b s s').mp h
  (bind_ok_iff m f b _ _).mpr ⟨a, { s1 with cpiHandler := h2 }, hm h2 s s1 a h1, hf a h2 s1 s' b h2'⟩
theorem cpiFree_ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α} (ha : CpiHandlerFree a)
    (hb : CpiHandlerFree b) : CpiHandlerFree (if p then a else b) := by
  grind
theorem cpiFree_dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬ p → SolanaM α}
    (ha : ∀ h, CpiHandlerFree (a h)) (hb : ∀ h, CpiHandlerFree (b h)) :
    CpiHandlerFree (if h : p then a h else b h) := by
  split
  all_goals first | exact ha _ | exact hb _
theorem cpiFree_cond {α : Type} (c : Bool) {t e : SolanaM α} (ht : CpiHandlerFree t)
    (he : CpiHandlerFree e) : CpiHandlerFree (bif c then t else e) :=
  c.rec he ht
theorem cpiFree_require (c : Bool) (e : UInt64) : CpiHandlerFree (SolanaM.require c e) :=
  (CpiHandlerFreeSpec.require (R := fun _ => False) c e).1
/-- `writeBytes` commutes with a handler swap and keeps the stack pointer and the slot. -/
private theorem writeBytes_swap (s : SvmState) (h : VerifyCpiHandler) (a : UInt64) (bs : List UInt8) :
    ({s with cpiHandler := h}).writeBytes a bs = {s.writeBytes a bs with cpiHandler := h} ∧
      (s.writeBytes a bs).stackSp = s.stackSp ∧ (s.writeBytes a bs).slot = s.slot := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => exact ih (s.writeU8 a _) (a + 1)
theorem cpiFree_tryFind (a b c d e : UInt64) : CpiHandlerFree (sysTryFindProgramAddress a b c d e) := by
  refine cpiFree_step _ fun s h => ?_
  simp only [sysTryFindProgramAddress, tryFindPdaDecoded, applyPdaResult.eq_def,
    show ∀ p, SvmState.readBytes {s with cpiHandler := h} p 32 = s.readBytes p 32 from fun _ => rfl]
  repeat' split
  all_goals first | rfl | exact congrArg (SvmStep.ok 0) (writeBytes_swap (s.writeU8 _ _) h _ _).1
theorem cpiFree_sysGetClock (outPtr : UInt64) : CpiHandlerFree (sysGetClock outPtr) :=
  (LinkedCpiAuto.SwapCpiFree.sysGetClock outPtr).to_cpiHandlerFree
theorem cpiFree_skipAccounts (rem : UInt64) (cursor : Ptr) : CpiHandlerFree (Input.skipAccounts cursor rem) :=
  (LinkedCpiAuto.SwapCpiFree.skipAccounts cursor rem).to_cpiHandlerFree
open Lean Meta Elab Tactic in
/-- Prove `CpiHandlerFree` by structural recursion over binds and branches, unfolding wrappers. -/
elab "cpi_free" : tactic => do
  let rules := #[(``Bind.bind, ``cpiFree_bind), (``ite, ``cpiFree_ite), (``dite, ``cpiFree_dite),
    (``cond, ``cpiFree_cond), (``SolanaM.require, ``cpiFree_require), (``sysGetClock, ``cpiFree_sysGetClock),
    (``sysTryFindProgramAddress, ``cpiFree_tryFind), (``Input.skipAccounts, ``cpiFree_skipAccounts)]
  let mulDiv := `Percolator.Verify.AbstractGovernanceSpecs.cpiFree_mulDiv64
  let rules := if (← getEnv).contains mulDiv then rules.push (``Math.mulDiv64, mulDiv) else rules
  let rec casesProd (goal : MVarId) (fv : FVarId) (fuel : Nat) : MetaM MVarId := goal.withContext do
    let fuel + 1 := fuel | return goal
    unless (← whnf (← fv.getType)).isAppOf ``Prod do return goal
    let #[sub] ← goal.cases fv | throwError "unexpected product cases"
    let mut next := sub.mvarId
    for field in sub.fields do
      if let .fvar id := field then next ← casesProd next id fuel
    return next
  let rec solve (fuel : Nat) (goal : MVarId) (program? : Option Expr := none) : MetaM Unit :=
    goal.withContext do
      let fuel + 1 := fuel | throwError "CPI-free proof search exceeded its depth limit"
      let target ← goal.getType
      if target.isForall then
        let (fv, next) ← goal.intro1P
        solve fuel (← casesProd next fv 16)
      else
        let_expr CpiHandlerFree _ program := target
          | throwError "Expected CpiHandlerFree, got {target}"
        let program := (program?.getD program).headBeta
        if #[``Pure.pure, ``SolanaM.pure, ``SolanaM.fail, ``rawLoadU8, ``rawLoadU16, ``rawLoadU32, ``rawLoadU64,
            ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64, ``stackAlloc, ``sysLog64].contains
            (program.getAppFn.constName?.getD .anonymous) then
          let step ← mkAppM ``cpiFree_step #[program]
          let law ← whnf (← inferType step).bindingDomain!
          let commutes ← forallTelescope law fun xs eq => do
            mkLambdaFVars xs (← mkEqRefl eq.appArg!)
          goal.assign (mkApp step commutes)
          return
        if let some (_, rule) := rules.find? (fun r => program.getAppFn.isConstOf r.1) then
          let goal ← goal.change (mkApp target.appFn! program)
          for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
            solve fuel premise
        else if let some body ← unfoldDefinition? program then
          solve fuel goal (some body)
        else
          let reduced ← whnfCore program
          if reduced == program then
            throwError "No CPI-free proof rule for {program.getAppFn}"
          solve fuel goal (some reduced)
  liftMetaTactic fun goal => do
    solve 400 goal
    return []
/-- `mulDiv64` is CPI-free. Once this lemma exists, `cpi_free` uses it instead of unfolding the 128-bit path. -/
theorem cpiFree_mulDiv64 (a b denom : UInt64) : CpiHandlerFree (Math.mulDiv64 a b denom) :=
  (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b denom).to_cpiHandlerFree
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
end AbstractGovernanceSpecsCore

section AbstractGovernanceSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Governance.Proofs (Close.proposal_whoCan Decide.finalize_whoCan Decide.finalize_effect
  Lock.lock_effect Lock.unlock_effect Lock.unlock_works
  OpenRealm.whoCan OpenRealm.effect Propose.whoCan Propose.effect
  Vote.vote_onlyIf Vote.vote_effect Vote.record_whoCan Vote.record_effect)
open Percolator.Governance.Audit (Finalize.WhoCan Finalize.Effect LockCoins.Effect UnlockCoins.Effect
  OpenRealm.WhoCan OpenRealm.Effect
  Propose.WhoCan Propose.Effect Vote.OnlyIf Vote.Effect)
/-! ## 2. What follows from the promises of single calls -/
/-- One voter has one record per proposal: whoever votes on it again names the same account. -/
theorem gov_vote_record_unique (first second : Percolator.Governance.Audit.Vote) (one : first.ok) (two : second.ok)
    (samePid : first.pid = second.pid) (sameProposal : first.proposal.key = second.proposal.key)
    (sameVoter : first.voter.key = second.voter.key) : first.record.key = second.record.key := by
  have a := (Vote.vote_onlyIf first one).record.1
  have b := (Vote.vote_onlyIf second two).record.1
  rw [samePid, sameProposal, sameVoter] at a
  exact a.unique b
/-- When a record was closed while its proposal was still there, nobody can vote on that proposal any more. -/
theorem gov_closeVoteRecord_later_slots_cannot_vote (d : Percolator.Governance.Audit.CloseRecord) (closed : d.ok)
    (proposal : IsRecord d.proposal.old d.pid GovProposal.size GOV_PROP_MAGIC ∧
      d.proposal.before.realm = d.record.before.realm ∧ d.proposal.before.proposalId = d.record.before.proposalId)
    (v : Percolator.Governance.Audit.Vote) (later : d.c.slot.toNat ≤ v.c.slot.toNat)
    (sameEnd : v.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot) : ¬ v.ok := by
  intro ok
  have over := ((Vote.record_whoCan d).mp closed).over
  have before := UInt64.lt_iff_toNat_lt.mp (Vote.vote_onlyIf v ok).isOpen
  rw [sameEnd] at before
  exact over ⟨proposal.1, proposal.2.1, proposal.2.2, UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt later before)⟩
/-- An old record never keeps a voter from voting on a new proposal at the same address: they can always close it. All
that is asked is that the record is theirs and names this address, that they sign, and that it is not about the
proposal that is open now (then they have voted on it already). The last premise always holds on Solana. -/
theorem gov_old_record_can_be_closed (d : Percolator.Governance.Audit.CloseRecord)
    (accounts : d.metas.length = 3 ∧ d.Distinct)
    (record : d.record.writable ∧ IsRecord d.record.old d.pid VoteRecord.size VoteRecord.marker)
    (voter : d.voter.signed ∧ d.voter.writable ∧ d.record.before.voter = d.voter.key)
    (proposal : d.record.before.proposal = d.proposal.key)
    (other : ¬ (d.proposal.before.realm = d.record.before.realm ∧
      d.proposal.before.proposalId = d.record.before.proposalId))
    (fits : d.voter.old.lamports.toNat + d.record.old.lamports.toNat < 2 ^ 64) : d.ok :=
  (Vote.record_whoCan d).mpr ⟨accounts, record, voter, proposal, fun still => other ⟨still.2.1, still.2.2.1⟩, fits⟩
/-- After a proposal could be closed, `FinalizeProposal` refuses every proposal with the same end of voting in a realm
    with the same voting period, at that slot and at every later one. -/
theorem gov_closeProposal_later_slots_cannot_finalize (d : Percolator.Governance.Audit.CloseProposal) (closed : d.ok)
    (f : Percolator.Governance.Audit.Finalize) (later : d.c.slot.toNat ≤ f.c.slot.toNat)
    (sameEnd : f.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot)
    (samePeriod : f.realm.before.votingPeriodSlots = d.realm.before.votingPeriodSlots) : ¬ f.ok := by
  intro ok
  have over := ((Close.proposal_whoCan d).mp closed).over
  have before := ((Decide.finalize_whoCan f).mp ok).time.2
  rw [sameEnd, samePeriod] at before
  omega
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm`: the promises in `Governance/Audit/OpenRealm.lean`. The mint has no freeze authority, the vault
       has no delegate and no close authority, and the realm names that vault.
    2. `CreateProposal`: the promises in `Governance/Audit/Propose.lean`. It changes only the realm's next number
       and the new proposal.
    3. `CastVote`: the promises in `Governance/Audit/Vote.lean`. The escrow's owner signs, the escrow keeps its coins
       and its owner, and it is locked at least until voting ends.
    4. `FinalizeProposal`: the promises in `Governance/Audit/Decide.lean`. It changes only `passed` of the proposal.
    5. and 6. `LockVoteCoins` and `UnlockVoteCoins`: the promises in `Governance/Audit/Lock.lean`.
    Each `Effect` lists every account that changes, so no instruction reduces another voter's `amount`, changes an
    `owner`, or moves another escrow's `unlockSlot`. -/
theorem gov_participation_risk_free :
    OpenRealm.WhoCan ∧ OpenRealm.Effect ∧
    Propose.WhoCan ∧ Propose.Effect ∧
    Vote.OnlyIf ∧ Vote.Effect ∧
    Finalize.WhoCan ∧ Finalize.Effect ∧
    LockCoins.Effect ∧ UnlockCoins.Effect :=
  ⟨OpenRealm.whoCan, OpenRealm.effect, Propose.whoCan, Propose.effect,
    Vote.vote_onlyIf, Vote.vote_effect, Decide.finalize_whoCan, Decide.finalize_effect,
    Lock.lock_effect, Lock.unlock_effect⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation and finalization are
    CPI-free. A lock and an unlock change only the escrow record and the two token accounts, so not the mint
    (`LockCoins.Effect`, `UnlockCoins.Effect`). A vote calls only the System program (`Vote.Effect`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleFinalizeProposal input) :=
  ⟨by cpi_free, by cpi_free, by cpi_free⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow, and a vote
    calls only the System program (`gov_participation_risk_free`), the single unfreezable vault covers every escrow at
    once (`gov_escrow_solvency_trace`), the owner can always take the coins out when the lock is over (`unlock_works`),
    and the program holds no mint authority or treasury (`gov_no_mint_authority_or_treasury`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  Lock.unlock_works ∧ gov_no_mint_authority_or_treasury
/-- User story: no vote counts twice. A vote makes the record at the one address of `(proposal, voter)`, which must not
    be there yet, and the record cannot be closed while one can still vote. These are facts about single calls. -/
story_theorem story_gov_no_vote_counts_twice := Vote.vote_onlyIf ∧ Vote.vote_effect ∧ gov_vote_record_unique ∧
  Vote.record_whoCan ∧ gov_old_record_can_be_closed
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins until the window ends, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := Decide.finalize_whoCan ∧ Decide.finalize_effect ∧
  strictMajority_iff ∧ Vote.vote_onlyIf ∧ Vote.vote_effect ∧ Lock.unlock_effect
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
end AbstractGovernanceSpecs

section ClosedAccount
/-!
# Percolator.Verify.ClosedAccount

What is in memory right after an account was closed: `target` has no lamports, no data and the System program as its
owner, `dest` has the new balance, and nothing else changed.
-/
set_option autoImplicit false

namespace Percolator.Verify.ClosedAccount
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame

/-- The header of a closed account. -/
structure Empty (s : SvmState) (acc : AccountView) : Prop where
  lamports : s.readU64 (acc + ABI.accLamportsOffset) = 0
  length : s.readU64 (acc + ABI.accDataLenOffset) = 0
  owner : readPubkey s (acc + ABI.accOwnerOffset) = Pubkey.zero

private theorem at_offset {acc : AccountView} (bound : acc.toNat + 88 ≤ 2 ^ 64) {off : UInt64}
    (small : off.toNat < 88) : (acc + off).toNat = acc.toNat + off.toNat :=
  u64_add_toNat_noWrap (by omega)

variable {target dest : AccountView} {total : UInt64} {w : SvmState}

/-- A close writes only owner, lamports and length of `target`, and the lamports of `dest`. -/
theorem closed_frame (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64) :
    MemStackOr w (Contract.closedState target dest total w) (fun x =>
      inSpan (target + ABI.accOwnerOffset) 48 x ∨ inSpan (dest + ABI.accLamportsOffset) 8 x) :=
  (Query.Close.release_exec target dest total w boundT boundD).mem

theorem closed_empty (bound : target.toNat + 88 ≤ 2 ^ 64) :
    Empty (Contract.closedState target dest total w) target := by
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := at_offset bound (by decide)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := at_offset bound (by decide)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := at_offset bound (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold Contract.closedState
  refine ⟨?_, ?_, readPubkey_writePubkey_same _ _ _ (by omega)⟩
  · rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_same']
  · rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega),
      readU64_writeU64_same']

theorem closed_paid (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64)
    (apart : target.toNat + 88 ≤ dest.toNat ∨ dest.toNat + 88 ≤ target.toNat) :
    (Contract.closedState target dest total w).readU64 (dest + ABI.accLamportsOffset) = total := by
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := at_offset boundT (by decide)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := at_offset boundT (by decide)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := at_offset boundT (by decide)
  have paid : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := at_offset boundD (by decide)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold Contract.closedState
  rw [readU64_eq_of_memEqRange (by omega) fun x hx => mem_writePubkey_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (by
      unfold inSpan at hx ⊢
      omega),
    readU64_writeU64_same']

/-- A handler that ends in `Query.Close.tail` ends in the closed state, up to the log. -/
theorem tail_state {event : Query.Event} {t : SvmState}
    (run : Query.Close.tail target dest total event w = .ok () t) :
    t.mem = (Contract.closedState target dest total w).mem ∧ t.stackSp.toNat ≤ w.stackSp.toNat ∧ t.slot = w.slot := by
  unfold Query.Close.tail at run
  obtain ⟨_, u, released, log⟩ := (bind_ok_iff ..).mp run
  rw [Query.Close.release_run] at released
  cases released
  obtain ⟨post, exec, same⟩ := Contract.logged event.id event.a event.b event.c event.d
    (Contract.closedState target dest total w)
  have eq : event.emit (Contract.closedState target dest total w) = .ok () post := exec.run
  rw [eq] at log
  cases log
  exact ⟨same, exec.spGe, exec.slotEq⟩

theorem Empty.of_mem_eq {s t : SvmState} {acc : AccountView} (same : t.mem = s.mem) (empty : Empty s acc) :
    Empty t acc where
  lamports := (readU64_eq_of_mem_eq fun _ _ => congrFun same _).trans empty.lamports
  length := (readU64_eq_of_mem_eq fun _ _ => congrFun same _).trans empty.length
  owner := by
    have own := empty.owner
    unfold readPubkey SvmState.readU64 SvmState.readU32 at own ⊢
    rw [same]
    exact own

end Percolator.Verify.ClosedAccount

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClosedAccount."
end ClosedAccount

section AbstractIncentivesSpecs
/-!
# Percolator.Verify.AbstractIncentivesSpecs

The incentives module's theorem names, each as the sentences of `Percolator/Incentives/Audit/` that say the same about
a real transaction.
The last part is arithmetic about issuance that stands without the program.
-/
set_option autoImplicit false

namespace Percolator.Verify.AbstractIncentivesSpecs

open LeanSVM LeanSVM.Verify Percolator.Incentives Percolator.Verify.AbstractGovernanceSpecs

/-- A claim is owner-signed, unclaimed, not before the claim-open slot, pays `score * cap / totalScore`, stays within
the pool's cap, marks the checkpoint and calls only `MintTo`. -/
theorem incentives_claimEpoch_strictly_bounded : Claim.OnlyIf ∧ Claim.Effect :=
  ⟨claim_onlyIf, claim_effect⟩

/-- A submission needs the receipt owner's signature. -/
theorem submitReceipt_requires_owner_signer : Submit.OnlyIf := submit_onlyIf

/-- A submission writes only the pool's total and the checkpoint, and no slot of a receipt is counted twice.
Queued shares earn nothing and the other shares go on earning while a withdrawal is requested. -/
theorem incentives_submitReceipt_readonly_and_anti_double_count : Submit.OnlyIf ∧ Submit.Scores ∧ NoSlotTwice :=
  ⟨submit_onlyIf, submit_scores, noSlotTwice⟩

/-- A pool opens during its own epoch, with this target's share of the scheduled amount, and nothing minted; all
pools of an epoch together stay within the schedule. -/
theorem incentives_initEpochPool_cap_within_schedule : OpenPool.OnlyIf ∧ OpenPool.Effect ∧ EpochWithinSchedule :=
  ⟨openPool_onlyIf, openPool_effect, epochWithinSchedule⟩

/-- A submission is before its pool's claim-open slot, a claim at or after it. -/
theorem incentives_submit_claim_disjoint_windows : Submit.OnlyIf ∧ Claim.OnlyIf := ⟨submit_onlyIf, claim_onlyIf⟩

/-- What a config starts with: no targets, the full rate, nothing pending, the bounds on targets, delay and epoch
length. The config is left building until the last first target is added. -/
theorem incentives_init_birth_bounds : Init.OnlyIf ∧ Init.Effect := ⟨init_onlyIf, init_effect⟩

/-- The reward mint is a classic SPL mint that only the program's address can mint and nobody can freeze, and the
config stores it. -/
theorem incentives_init_checks_mint_and_freeze_auth : Init.OnlyIf ∧ Init.Effect := ⟨init_onlyIf, init_effect⟩

/-- Only the signing owner closes a checkpoint, once claims are open for its last epoch, an unclaimed score only
with the forfeit byte; the owner gets the lamports and nothing else is written. -/
theorem incentives_closeReceiptCheckpoint_owner_signed_once_claims_open :
    CloseCheckpoint.OnlyIf ∧ CloseCheckpoint.Effect :=
  ⟨closeCheckpoint_onlyIf, closeCheckpoint_effect⟩

/-- After a checkpoint is closed, no later submission is for its last epoch, while the schedule is the same. -/
theorem incentives_closeReceiptCheckpoint_later_slots_cannot_resubmit_last_epoch (d₁ : CloseCheckpoint) (d₂ : Submit)
    (closed : d₁.ok) (submitted : d₂.ok) (later : d₁.c.slot.toNat ≤ d₂.c.slot.toNat)
    (start : d₂.cfg.before.genesisSlot = d₁.cfg.before.genesisSlot)
    (length : d₂.cfg.before.epochLenSlots = d₁.cfg.before.epochLenSlots)
    (same : d₁.chk.before.lastEpoch = d₂.pool.before.epoch) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, opened, -⟩ := closeCheckpoint_onlyIf d₁ closed
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, early, -⟩ := submit_onlyIf d₂ submitted
  have window : claimOpen d₂.cfg.before d₂.pool.before.epoch.toNat =
      claimOpen d₁.cfg.before d₁.chk.before.lastEpoch.toNat := by
    unfold claimOpen epochStart
    rw [start, length, same]
  omega

/-- A marker is closed only when its proposal has expired, by the slot it stores, and its payer gets the lamports. -/
theorem incentives_closeAppliedProposal_drains_after_deadline :
    CloseApplied.OnlyIf ∧ CloseApplied.Effect ∧ ApplyRate.Marks ∧ ApplyWeight.Marks :=
  ⟨closeApplied_onlyIf, closeApplied_effect, applyRate_marks, applyWeight_marks⟩

/-- A proposal that was applied is not applied again, also after its marker is closed. -/
theorem incentives_closeAppliedProposal_later_slots_cannot_reapply : NoApplyTwice := noApplyTwice

/-- A vetoed proposal cannot be applied: each op that applies one asks that it passed. -/
theorem incentives_applyGov_rejects_vetoed (rate : ApplyRate) (weight : ApplyWeight) (add : AddTarget) :
    (rate.prop.before.passed = VETOED → ¬ rate.ok) ∧ (weight.prop.before.passed = VETOED → ¬ weight.ok) ∧
    (add.prop.before.passed = VETOED → ¬ add.ok) := by
  refine ⟨fun vetoed ok => ?_, fun vetoed ok => ?_, fun vetoed ok => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := applyRate_onlyIf rate ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := applyWeight_onlyIf weight ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, -, passed, -⟩ := addTarget_onlyIf add ok
    exact absurd (passed.2.2.2.2.2.1.symm.trans vetoed) (by decide)

/-- What applying a proposal asks and writes: governance changes a pending rate or weight from the next delay on, or
adds a target; the schedule is fixed. Nothing needs a grace window around an epoch, because nothing reads
the rate or weight of a past epoch: a pool stores its cap when it opens, in its own epoch. -/
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable :
    ApplyRate.OnlyIf ∧ ApplyRate.Rate ∧ ApplyWeight.OnlyIf ∧ ApplyWeight.Weight ∧ AddTarget.OnlyIf ∧
    AddTarget.Effect ∧ ScheduleFixed ∧ PoolsKept :=
  ⟨applyRate_onlyIf, applyRate_rate, applyWeight_onlyIf, applyWeight_weight, addTarget_onlyIf, addTarget_effect,
    scheduleFixed, poolsKept⟩

/-- A pending change that has not started can be cancelled by a veto, and what a veto writes. A vetoed added
target is closed. -/
theorem incentives_vetoPendingActivation_spec :
    VetoRate.OnlyIf ∧ VetoRate.Effect ∧ VetoWeight.OnlyIf ∧ VetoWeight.Effect ∧ VetoAdd.OnlyIf ∧ VetoAdd.Effect :=
  ⟨vetoRate_onlyIf, vetoRate_effect, vetoWeight_onlyIf, vetoWeight_effect, vetoAdd_onlyIf, vetoAdd_effect⟩

/-- No fake receipt and none counted or claimed twice: a submission checks the receipt against its target, each record
is at the one address of its own fields, and no slot is scored and no epoch claimed twice. -/
theorem incentives_receipt_no_fake_and_no_double_spend :
    Submit.OnlyIf ∧ Claim.OnlyIf ∧ OpenPool.OnlyIf ∧ RecordsAtTheirAddress ∧ NoSlotTwice ∧ NoClaimTwice :=
  ⟨submit_onlyIf, claim_onlyIf, openPool_onlyIf, recordsAtTheirAddress, noSlotTwice, noClaimTwice⟩

/-- Only the claim calls the token program, one mint within the pool's cap. The ops that create a
record call the System program. -/
theorem incentives_only_cpi_is_capped_mint : OnlyClaimCallsToken := onlyClaimCallsToken

/-- The weights held back for the targets of a distributor stay within its reserve and the reserve within the whole,
and so the pools of one epoch stay within its schedule. -/
theorem incentives_registry_trace_global_cap : WeightsWithinWhole ∧ EpochWithinSchedule :=
  ⟨weightsWithinWhole, epochWithinSchedule⟩

/-- A submission reads the receipt of a vault (kind 0) or of an insurance or buffer pool at the offsets of
`VaultReceipt` and of the live `InsReceipt` layout, and neither magic is zero or the closed-receipt tombstone. -/
theorem incentives_receipt_layout_parity (data : ByteArray) :
    receiptOf 0 data =
      { target := byteArrayReadPubkey data VaultReceipt.vaultOff.toNat
        owner := byteArrayReadPubkey data VaultReceipt.ownerOff.toNat
        shares := (byteArrayReadU64 data VaultReceipt.sharesOff.toNat).toNat
        queued := (byteArrayReadU64 data VaultReceipt.pendingWithdrawSharesOff.toNat).toNat
        start := (byteArrayReadU64 data VaultReceipt.startSlotOff.toNat).toNat } ∧
    receiptOf 1 data =
      { target := byteArrayReadPubkey data InsuranceModule.Rec.Receipt.poolOff.toNat
        owner := byteArrayReadPubkey data InsuranceModule.Rec.Receipt.ownerOff.toNat
        shares := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.sharesOff.toNat).toNat
        queued := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.pendingWithdrawSharesOff.toNat).toNat
        start := (byteArrayReadU64 data InsuranceModule.Rec.Receipt.startSlotOff.toNat).toNat } ∧
    VaultReceipt.size = 152 ∧ VaultReceipt.marker = 0x524C5650 ∧
    InsuranceModule.Rec.Receipt.size = 128 ∧ InsuranceModule.Rec.Receipt.marker = 0x52534E49 ∧
    VaultReceipt.marker ≠ 0 ∧ VaultReceipt.marker ≠ MAGIC_CLOSED ∧
    InsuranceModule.Rec.Receipt.marker ≠ 0 ∧ InsuranceModule.Rec.Receipt.marker ≠ MAGIC_CLOSED := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Governance can at most move weight among the targets and change future emissions: the schedule of a distributor
never changes, the pools of an epoch stay within it, those of the running epoch within its rate, and an opened pool
keeps its cap. -/
theorem gov_at_best_future_tail_emissions_only :
    ScheduleFixed ∧ EpochWithinSchedule ∧ RunningEpochAtItsRate ∧ PoolsKept :=
  ⟨scheduleFixed, epochWithinSchedule, runningEpochAtItsRate, poolsKept⟩

/-- Each op that applies a proposal asks that it is before the proposal's apply deadline, among what `OnlyIf`
says. -/
theorem incentives_applyGov_before_deadline : ApplyRate.OnlyIf ∧ ApplyWeight.OnlyIf ∧ AddTarget.OnlyIf :=
  ⟨applyRate_onlyIf, applyWeight_onlyIf, addTarget_onlyIf⟩

/-- The mint the program's schedule gives an epoch (`scheduled`, the one `OpenPool.Effect` uses) never falls from one
epoch to the next and never exceeds the terminal mint. -/
theorem incentives_baseEpochMint_monotone_and_capped (c : IncentiveConfig) :
    (∀ e, scheduled c e ≤ scheduled c (e + 1)) ∧ ∀ e, scheduled c e ≤ c.terminalEpochMint.toNat := by
  unfold scheduled
  refine ⟨fun e => ?_, fun e => Nat.min_le_left _ _⟩
  rw [Nat.add_one_mul]
  omega

/-- Smooth warm-up: epoch 0 gives the initial mint (when it is at most the terminal mint) and each epoch rises by at
most the ramp step. -/
theorem incentives_warmup_epoch0_and_step_bound (c : IncentiveConfig)
    (ordered : c.initEpochMint.toNat ≤ c.terminalEpochMint.toNat) :
    scheduled c 0 = c.initEpochMint.toNat ∧ ∀ e, scheduled c (e + 1) ≤ scheduled c e + c.rampStep.toNat := by
  unfold scheduled
  refine ⟨by omega, fun e => ?_⟩
  rw [Nat.add_one_mul]
  omega

/-! ## Arithmetic of issuance -/

theorem Kit.mul_bps_div_le {a b : Nat} (hb : b ≤ 10_000) : a * b / 10_000 ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm 10_000 a ▸ Nat.mul_le_mul_left a hb)

/-- Natural-number schedule `min(terminal, init + e * ramp)`. -/
def baseEpochMintNat (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)

/-- Emission of epoch `e` at a rate of `bps` basis points. -/
def effectiveEpochMintNat (init ramp terminal bps e : Nat) : Nat := baseEpochMintNat init ramp terminal e * bps / 10_000

/-- Per-epoch minted totals and the cumulative supply after any sequence of claims in epochs `< E`. Each step
    carries exactly the guard proven for `ClaimEpoch`: `totalMinted + payout ≤ epochMintCap`. -/
inductive ClaimTrace (cap : Nat → Nat) (E : Nat) : (Nat → Nat) → Nat → Prop
  | genesis : ClaimTrace cap E (fun _ => 0) 0
  | claim {minted : Nat → Nat} {total : Nat} (e payout : Nat) : ClaimTrace cap E minted total → e < E →
      minted e + payout ≤ cap e →
      ClaimTrace cap E (fun x => if x = e then minted e + payout else minted x) (total + payout)

/-- Arithmetic only; what the program promises is `ClaimsWithinSchedule`. -/
theorem incentives_cumulative_issuance_bounded {init ramp terminal E total : Nat} {cap minted : Nat → Nat}
    (capped : ∀ e, cap e ≤ baseEpochMintNat init ramp terminal e) (trace : ClaimTrace cap E minted total) :
    total ≤ sumTo (baseEpochMintNat init ramp terminal) E ∧
    sumTo (baseEpochMintNat init ramp terminal) E ≤ E * terminal := by
  obtain ⟨rfl, le⟩ : total = sumTo minted E ∧ ∀ e, minted e ≤ cap e := by
    induction trace with
    | genesis => exact ⟨by induction E with grind [sumTo], fun _ => Nat.zero_le _⟩
    | @claim m _ e payout _ early guard ih => grind [sumTo_update m e (m e + payout) E]
  clear trace
  induction E with grind [sumTo, baseEpochMintNat]

open Kit

/-- A target's share of an epoch's amount. -/
def targetEpochCapNat (budget weight : Nat) : Nat := budget * weight / 10_000

/-- A target owns its cap and its receipt denominator. Other targets' receipts are excluded. -/
def isolatedTargetScore (target : Nat) (receipts : List (Nat × Nat)) : Nat :=
  ((receipts.filter (fun r => r.1 == target)).map Prod.snd).sum

/-- Appending arbitrarily inflated shares of another target changes neither this target's denominator
    nor its cap nor any payout. This quantifies over the other target's complete receipt history.
Arithmetic only; what the program promises is `ClaimsWithinPool`: each pool has its own cap
and total. -/
theorem incentives_cross_target_cap_isolated (a b budget weight score : Nat)
    (receipts inflated : List (Nat × Nat)) (different : b ≠ a) (foreign : ∀ r ∈ inflated, r.1 = b) :
    let cap := targetEpochCapNat budget weight
    isolatedTargetScore a (receipts ++ inflated) = isolatedTargetScore a receipts ∧
    (cap, score * cap / isolatedTargetScore a (receipts ++ inflated)) =
      (cap, score * cap / isolatedTargetScore a receipts) := by
  have empty : inflated.filter (fun r => r.1 == a) = [] := List.filter_eq_nil_iff.mpr (by grind)
  simp only [isolatedTargetScore, List.filter_append, empty, List.append_nil, and_self]

theorem Kit.sum_map_le {α : Type} (keys : List α) {f g : α → Nat} (le : ∀ t ∈ keys, f t ≤ g t) :
    (keys.map f).sum ≤ (keys.map g).sum := by induction keys with grind

private theorem targetCaps_mul_le (budget : Nat) (weights : List Nat) :
    (weights.map (targetEpochCapNat budget)).sum * 10_000 ≤ budget * weights.sum := by
  induction weights with grind [targetEpochCapNat, Nat.mul_add]

/-- Flooring each target's slice conserves the global budget, which itself stays below the base curve.
Arithmetic only; what the program promises is `EpochWithinSchedule`. -/
theorem incentives_global_epoch_cap_conserved (init ramp terminal bps epoch : Nat) (weights : List Nat)
    (weightBound : weights.sum ≤ 10_000) (rateBound : bps ≤ 10_000) :
    let base := baseEpochMintNat init ramp terminal epoch
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    (weights.map (targetEpochCapNat budget)).sum ≤ budget ∧ budget ≤ base := by
  have total := targetCaps_mul_le (effectiveEpochMintNat init ramp terminal bps epoch) weights
  have bound := Nat.mul_le_mul_left (effectiveEpochMintNat init ramp terminal bps epoch) weightBound
  exact ⟨by omega, mul_bps_div_le rateBound⟩

/-- Target-indexed claims retain separate cumulative ledgers, only registered keys can claim, and
    `cumMinted` is the running total of all payouts. -/
inductive TargetClaimTrace (keys : List Nat) (cap : Nat → Nat) : (Nat → Nat) → Nat → Prop
  | nil : TargetClaimTrace keys cap (fun _ => 0) 0
  | claim {minted : Nat → Nat} {cumMinted : Nat} (t payout : Nat) :
      TargetClaimTrace keys cap minted cumMinted → t ∈ keys → minted t + payout ≤ cap t →
      TargetClaimTrace keys cap (fun u => if u = t then minted t + payout else minted u) (cumMinted + payout)

private theorem sum_update_of_mem {keys : List Nat} (nodup : keys.Nodup) (t : Nat) (minted : Nat → Nat) (payout : Nat) :
    (keys.map (fun u => if u = t then minted t + payout else minted u)).sum =
      (keys.map minted).sum + if t ∈ keys then payout else 0 := by induction keys with grind

/-- Arithmetic only; what the program promises is `ClaimsWithinPool`. -/
theorem incentives_target_claim_trace_bounded {keys : List Nat} {cap minted : Nat → Nat} {cumMinted : Nat}
    (trace : TargetClaimTrace keys cap minted cumMinted) : ∀ target, minted target ≤ cap target := by
  induction trace with grind

/-- The running payout total of a claim trace over distinct registered keys is exactly the per-key sum.
Arithmetic only; what the program promises is `ClaimsWithinPool`. -/
theorem incentives_target_claim_trace_exact {keys : List Nat} (nodup : keys.Nodup) {cap minted : Nat → Nat}
    {cumMinted : Nat} (trace : TargetClaimTrace keys cap minted cumMinted) : cumMinted = (keys.map minted).sum := by
  induction trace with simp_all [sum_update_of_mem nodup, List.map_const']

/-- Any number and order of claims across registered target pools pays out exactly the per-key sum, which stays
    below their summed caps and the epoch budget.
Arithmetic only; what the program promises is `ClaimsWithinSchedule` and
`EpochWithinSchedule`. -/
theorem incentives_target_indexed_global_issuance (keys : List Nat) (nodup : keys.Nodup)
    (weight minted : Nat → Nat) (cumMinted : Nat) (init ramp terminal bps epoch : Nat)
    (trace : TargetClaimTrace keys (fun t => targetEpochCapNat
      (effectiveEpochMintNat init ramp terminal bps epoch) (weight t)) minted cumMinted)
    (weights : (keys.map weight).sum ≤ 10_000) (rate : bps ≤ 10_000) :
    let budget := effectiveEpochMintNat init ramp terminal bps epoch
    cumMinted = (keys.map minted).sum ∧
    cumMinted ≤ (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ∧
    (keys.map (fun t => targetEpochCapNat budget (weight t))).sum ≤ budget ∧
    budget ≤ baseEpochMintNat init ramp terminal epoch := by
  have exact := incentives_target_claim_trace_exact nodup trace
  exact ⟨exact, exact ▸ sum_map_le keys fun t _ => incentives_target_claim_trace_bounded trace t,
    by simpa only [List.map_map, Function.comp_def] using
      incentives_global_epoch_cap_conserved init ramp terminal bps epoch (keys.map weight) weights rate⟩

/-! ## User stories -/

/-- Governance reaches future emissions only. An opened pool keeps its cap (`PoolsKept`, inside
`gov_at_best_future_tail_emissions_only`). -/
story_theorem story_gov_future_emissions_only := gov_at_best_future_tail_emissions_only ∧
  incentives_applyGov_before_deadline

/-- Issuance is strictly capped. -/
story_theorem story_incentives_issuance_strictly_capped := incentives_initEpochPool_cap_within_schedule ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_cumulative_issuance_bounded ∧
  incentives_init_checks_mint_and_freeze_auth ∧ incentives_only_cpi_is_capped_mint

/-- Earning needs no close or move of a position, submissions of an epoch precede its claims, and an opened pool keeps
its cap. -/
story_theorem story_incentives_no_close_and_fair_split := incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_submit_claim_disjoint_windows ∧ gov_at_best_future_tail_emissions_only

/-- No fake receipt and no receipt spent twice, over the live receipt layouts. -/
story_theorem story_incentives_no_fake_or_double_spend_receipt := incentives_receipt_no_fake_and_no_double_spend ∧
  incentives_receipt_layout_parity

/-- Governance holds no custody, mint or freeze authority and reaches future emissions only; stakes stay locked until
the vote ends; a pending change can be vetoed by a strict majority. -/
story_theorem gov_51pct_bounded_to_future_emissions_and_locked_stake :=
  gov_at_best_future_tail_emissions_only ∧ gov_no_mint_authority_or_treasury ∧
  incentives_only_cpi_is_capped_mint ∧ gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  Percolator.Governance.Proofs.Decide.veto_whoCan ∧ Percolator.Governance.Proofs.Decide.veto_effect ∧
  incentives_vetoPendingActivation_spec

end Percolator.Verify.AbstractIncentivesSpecs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
end AbstractIncentivesSpecs

section PromiseGovernanceAndIncentives
/-
Governance and incentives. The exit strategy is proved on the escrow model.
The handler conjuncts describe checks and writes on a successful execution.
-/

namespace Percolator.Verify.PromiseGovernanceAndIncentives

open Percolator.Verify.AbstractExitGame Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs
open Percolator.Governance.Proofs (Close.escrow_whoCan Close.escrow_effect Close.proposal_whoCan
  Close.proposal_effect Decide.finalize_whoCan Decide.finalize_effect Decide.veto_whoCan Decide.veto_effect
  Lock.lock_effect Lock.lock_works Lock.unlock_effect Lock.unlock_works
  Vote.vote_onlyIf Vote.vote_works Vote.vote_effect Vote.record_whoCan Vote.record_effect)

/-! ## 1. Governance escrow as an exit game -/

/-- One voter's escrow as the owner sees it: locked `amount`, its `unlockSlot`, the cluster `slot`, and `paid`,
    the coins already returned to the owner. -/
structure Escrow where
  (amount unlockSlot slot paid : Nat)

/-- A vote by the owner (`Vote.Allowed`, `Vote.Effect`): it is only accepted while the proposal is open
    (`slot < votingEnd`, the compiled guard), principal and payouts are untouched, the slot does not move,
    and the lock moves to exactly `max(unlockSlot, votingEnd)`. So right after a vote the escrow is LOCKED:
    `t.slot < t.unlockSlot`. -/
def Voted (votingEnd : Nat) (s t : Escrow) : Prop :=
  s.slot < votingEnd ∧ t.amount = s.amount ∧ t.paid = s.paid ∧ t.slot = s.slot ∧
    t.unlockSlot = max s.unlockSlot votingEnd

/-- Waiting out the lock: the clock moves forward from `t.slot` to a slot at or past the lock, and nothing else
    in the escrow changes. This is the only step between a vote and the exit game. -/
def AdvanceSlot (t u : Escrow) : Prop :=
  u.amount = t.amount ∧ u.paid = t.paid ∧ u.unlockSlot = t.unlockSlot ∧ t.slot ≤ u.slot ∧ t.unlockSlot ≤ u.slot

/-- Exit game of an escrow whose lock has expired.
    - `env`: any transactions the owner did not sign. By `OnlyTheOwnerChangesAnEscrow` they change neither
      `amount` nor `unlockSlot`, so only time passes.
    - owner command: unlock the whole observed amount. `ready` is the guard of `Unlocked` (positive amount within
      the escrow, lock expired), `result` is the exact debit of `Exited`, and the fee is zero.
    - `goal`: the escrow is empty, which is the precondition of `CloseVoteEscrow`. -/
def govExit : Game Escrow Nat Nat where
  inv := fun s => s.unlockSlot ≤ s.slot
  goal := fun s => s.amount = 0
  observe := fun s => s.amount
  choose := id
  rank := fun s => s.amount
  env := fun s t => t.amount = s.amount ∧ t.unlockSlot = s.unlockSlot ∧ t.paid = s.paid ∧ s.slot ≤ t.slot
  ready := fun s a => 0 < a ∧ a ≤ s.amount ∧ s.unlockSlot ≤ s.slot
  result := fun t a u fee => u = { t with amount := t.amount - a, paid := t.paid + a } ∧ fee = 0
  cap := 0

/-- The owner can always move: whatever unsigned transactions interleave, the unlock is enabled, costs nothing
    and empties the escrow in one turn. -/
theorem govExit_contract : Contract govExit where
  zero := fun _ _ h => h
  available := fun s ok live => ⟨Nat.pos_of_ne_zero live, Nat.le_refl _, ok⟩
  quiet := fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  closed := fun s t ok env => by
    simp only [govExit] at ok env ⊢
    omega
  sticky := fun s t _ done env => by
    simp only [govExit] at done env ⊢
    omega
  decision := fun _ _ _ _ _ => ⟨_, 0, .mk ⟨rfl, rfl⟩⟩
  decrease := fun s t u fee ok _ env step => by
    simp only [govExit, id] at ok env step ⊢
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨?_, Nat.le_refl _, Or.inl ?_⟩
    all_goals dsimp only
    all_goals omega

/-- Non-confiscation: `paid + amount` (everything the owner has received or can still withdraw) never drops,
    and at the goal it has all been paid. -/
theorem govExit_value : ValueContract govExit (fun s => s.paid) (fun s => s.paid + s.amount) where
  env_lb := fun s t _ env => by
    simp only [govExit] at env
    omega
  step_lb := fun s t u fee _ _ env step => by
    simp only [govExit, id] at env step
    obtain ⟨rfl, -⟩ := step
    dsimp only
    omega
  goal_val := fun s _ done => by
    simp only [govExit] at done
    omega

/-- **Unlock liveness with full principal.** Three connected steps: a vote `s → t` cast while the proposal is
    open, a wait `t → u` until the lock set by that vote, then the exit game from `u`. The wait is strictly
    necessary (`t.slot < u.slot`, because the vote guard gives `t.slot < votingEnd ≤ t.unlockSlot`). From `u`
    the owner has a play, against any interleaving of unsigned transactions, that ends with an empty escrow,
    zero fees, and every coin that was in the escrow before the vote (plus everything paid before) paid out. -/
theorem gov_vote_then_full_exit {votingEnd : Nat} {s t u : Escrow} (vote : Voted votingEnd s t)
    (wait : AdvanceSlot t u) : ∃ z cost, Play govExit u u.amount z cost ∧ z.amount = 0 ∧ cost = 0 ∧
      s.paid + s.amount ≤ z.paid ∧ t.slot < u.slot := by
  obtain ⟨isOpen, amountKept, paidKept, slotKept, lock⟩ := vote
  obtain ⟨amountSame, paidSame, lockSame, -, reached⟩ := wait
  have expired : u.unlockSlot ≤ u.slot := lockSame ▸ reached
  obtain ⟨z, cost, play, -, -⟩ := playable_at_rank govExit govExit_contract u expired
  obtain ⟨done, fee, floor⟩ := valued_play_bound govExit govExit_contract govExit_value play expired
    (Nat.le_refl _)
  exact ⟨z, cost, play, done, Nat.le_zero.mp (Nat.mul_zero u.amount ▸ fee), by omega, by omega⟩

/-- A vote can only postpone the exit to the end of the voting window it joined, never beyond. -/
theorem gov_vote_lock_bounded {votingEnd : Nat} {s t : Escrow} (vote : Voted votingEnd s t)
    (wasOpen : s.unlockSlot ≤ s.slot) : t.unlockSlot ≤ max t.slot votingEnd := by
  obtain ⟨-, -, -, slotKept, lock⟩ := vote
  omega

/-! ## 2. Non-vacuous witnesses -/

/-- A concrete escrow history, every step starting from the state the previous one ended in: 30 coins with an
    open lock at slot 2, a vote on a proposal ending at slot 5 (allowed, `2 < 5`, and it locks until 5), a wait
    from slot 2 to slot 9, then the one-turn exit play returns all 30 coins at zero fee. The first two conjuncts
    are exactly the hypotheses of `gov_vote_then_full_exit`, so that theorem is not vacuous. Voting at slot 9
    is refused, and without the wait the voted escrow is still locked. -/
theorem gov_exit_witness :
    Voted 5 ⟨30, 0, 2, 0⟩ ⟨30, 5, 2, 0⟩ ∧ AdvanceSlot ⟨30, 5, 2, 0⟩ ⟨30, 5, 9, 0⟩ ∧
    Play govExit ⟨30, 5, 9, 0⟩ 30 ⟨0, 5, 9, 30⟩ 0 ∧ govExit.goal ⟨0, 5, 9, 30⟩ ∧
    (¬ ∃ t, Voted 5 ⟨30, 0, 9, 0⟩ t) ∧ ¬ govExit.inv ⟨30, 5, 2, 0⟩ := by
  refine ⟨by simp [Voted], by simp [AdvanceSlot], ?_, rfl, fun ⟨_, late, _⟩ => absurd late (by decide),
    by simp [govExit]⟩
  exact .turn (g := govExit) (s := .mk 30 5 9 0) (t := .mk 30 5 9 0) (u := .mk 0 5 9 30) (fee := 0) (n := 29)
    (rest := 0) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (.stop _ 29 rfl)

/-- A concrete realm ledger (`EscrowTrace`): two voters lock 30 and 12, the first unlocks 20. The vault then
    holds 22 and covers both remaining escrows (10 and 12) at once. -/
theorem gov_escrow_ledger_witness : ∃ ledger : Nat → Nat, EscrowTrace 22 ledger ∧ ledger 0 = 10 ∧ ledger 1 = 12 ∧
    sumTo ledger 2 ≤ 22 :=
  have trace := (((EscrowTrace.genesis 0).lock 0 30).lock 1 12).unlock 0 20 (by decide)
  ⟨_, trace, by decide, by decide, (gov_escrow_solvency_trace trace).1 2⟩

/-- A concrete incentives claim history (`TargetClaimTrace`): targets 0 and 1 with caps 60 and 40 claim 50, 40
    and 10. The running total is exactly 100, each target sits at or below its cap, and a further atom for
    target 1 exceeds its cap. -/
theorem inc_claim_ledger_witness : ∃ minted : Nat → Nat,
    TargetClaimTrace [0, 1] (fun t => if t = 0 then 60 else 40) minted 100 ∧ minted 0 = 60 ∧ minted 1 = 40 ∧
    ¬ minted 1 + 1 ≤ 40 :=
  have trace := ((TargetClaimTrace.nil (keys := [0, 1]) (cap := fun t => if t = 0 then 60 else 40)).claim 0 50
    (by decide) (by decide)).claim 1 40 (by decide) (by decide) |>.claim 0 10 (by decide) (by decide)
  ⟨_, trace, by decide, by decide, by decide⟩

/-! ## 3. The three promises -/

/-- Escrow owners can exit the model with full principal after the voting deadline.
    The lock and unlock promises are those of `Governance/Audit/Lock.lean`. -/
story_theorem gov_lock_vote_unlock_promise := govExit_contract ∧ govExit_value ∧ gov_vote_then_full_exit ∧
  gov_vote_lock_bounded ∧ Lock.lock_effect ∧ Lock.lock_works ∧
  Vote.vote_onlyIf ∧ Vote.vote_works ∧ Vote.vote_effect ∧ Lock.unlock_effect ∧ Lock.unlock_works ∧
  Close.escrow_whoCan ∧ Close.escrow_effect ∧ gov_escrow_solvency_trace ∧ gov_no_mint_authority_or_treasury

/-- A vote consumes its record once and extends the lock. The veto and tally
    conjuncts specify the authorities and proposal states accepted by the handlers. -/
story_theorem gov_vote_weight_and_veto_sound := Vote.vote_onlyIf ∧ Vote.vote_effect ∧
  gov_vote_record_unique ∧ Decide.finalize_whoCan ∧ Decide.finalize_effect ∧ strictMajority_iff ∧
  Decide.veto_whoCan ∧ Decide.veto_effect ∧ strictVetoMajority_iff ∧ gov_participation_risk_free

/-- Creation and closure rules for vote records, proposals and escrows.
    These are single-call checks. The model exit theorem above addresses progress. -/
story_theorem gov_record_lifecycle_sound := Vote.vote_onlyIf ∧ Vote.vote_effect ∧ Vote.record_whoCan ∧
  Vote.record_effect ∧ gov_closeVoteRecord_later_slots_cannot_vote ∧
  Close.proposal_whoCan ∧ Close.proposal_effect ∧ gov_closeProposal_later_slots_cannot_finalize

/-- Incentives mint against an issuance schedule. The ledger caps issuance per target.
    Handler checks cover registry updates, receipt eligibility, checkpoints and claims.
    The mint CPI and the ledger interpretation retain their individual premises. -/
story_theorem inc_registry_claim_conserved := incentives_target_indexed_global_issuance ∧
  incentives_registry_trace_global_cap ∧ incentives_cumulative_issuance_bounded ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_initEpochPool_cap_within_schedule ∧
  incentives_receipt_no_fake_and_no_double_spend ∧ submitReceipt_requires_owner_signer ∧
  incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_only_cpi_is_capped_mint ∧ incentives_applyGov_cpi_free_timelocked_and_schedule_immutable ∧
  incentives_applyGov_rejects_vetoed ∧ incentives_closeAppliedProposal_later_slots_cannot_reapply

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovernanceAndIncentives."

end Percolator.Verify.PromiseGovernanceAndIncentives
end PromiseGovernanceAndIncentives

section PromiseGovIncRewardFwd
/-!
# A staked voter gets their coins back (`S13`)

`UnlockCoins.Works` and `UnlockCoins.Effect` in `Governance/Audit/Lock.lean`, for the whole stake and with the wait
before it: the owner alone signs, and nobody else has to act or agree.
-/
set_option autoImplicit false

namespace Percolator.Verify.PromiseGovIncRewardFwd
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator.GovernanceModule
open Percolator.Governance.Audit Percolator.Governance.Proofs

/-- The size limits of an instruction do not depend on the time. -/
private theorem bounds_later {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (now : UInt64) (bounds : AgaveTxBounds c metas signers data) :
    AgaveTxBounds { c with slot := now } metas signers data := by
  have same : ∀ (rest : List TxAccMeta) (seen : List Pubkey),
      txAccSpecsAux { c with slot := now } metas signers seen rest = txAccSpecsAux c metas signers seen rest := by
    intro rest
    induction rest with
    | nil => exact fun _ => rfl
    | cons m rest ih => exact fun seen => congrArg _ (ih (m.key :: seen))
  refine ⟨bounds.1, bounds.2.1, ?_⟩
  rw [txAccSpecs, same]
  exact bounds.2.2

/-- The same call on the same accounts, in slot `now`. -/
def inSlot (d : UnlockCoins) (now : UInt64) : UnlockCoins :=
  { d with c := { d.c with slot := now }, fits := bounds_later now d.fits }

/-- An unlock of the whole stake that only the owner signs. Apart from the time, the program and SPL Token accept it:
the program would in the first slot after the lock. `transfer` includes that the vault holds the coins, and that
neither the vault nor `coins` is frozen. -/
structure UnlockReady (d : UnlockCoins) : Prop where
  allowed : (inSlot d d.escrow.before.unlockSlot).Allowed
  whole : d.amount = d.escrow.before.amount
  alone : d.sg = [d.owner.key]
  writable : d.coins.writable ∧ d.vault.writable
  authority : CanonicalBump (vaultSeeds d.realm.key) d.pid d.authority.key d.realm.before.escAuthBump
  authoritySize : d.authority.old.data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  transfer : SplTransferFacts d.vault.old d.mint.old d.coins.old d.mint.key d.authority.key d.amount
    (byteArrayRead d.mint.old.data 44)

section
variable (d : UnlockCoins) (slot : UInt64)

private theorem realm_old : (inSlot d slot).realm.old = d.realm.old := rfl
private theorem escrow_old : (inSlot d slot).escrow.old = d.escrow.old := rfl
private theorem realm_before : (inSlot d slot).realm.before = d.realm.before :=
  congrArg (fun a : ChainAcct => GovRealm.readBytes a.data) (realm_old d slot)
private theorem escrow_before : (inSlot d slot).escrow.before = d.escrow.before :=
  congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) (escrow_old d slot)
end

/-- Only the time matters for the lock. -/
private theorem allowed_later {d : UnlockCoins} {first now : UInt64} (allowed : (inSlot d first).Allowed)
    (over : d.escrow.before.unlockSlot ≤ now) : (inSlot d now).Allowed := by
  obtain ⟨accounts, data, realm, owner, escrow, -, enough, token⟩ := allowed
  unfold InRealm at realm
  rw [realm_old, realm_before] at realm
  rw [escrow_before] at owner escrow enough
  rw [escrow_old] at escrow
  refine ⟨accounts, data, ?_, ?_, ?_, ?_, ?_, token⟩
  · unfold InRealm
    rw [realm_old, realm_before]
    exact realm
  · rw [escrow_before]
    exact owner
  · rw [escrow_before, escrow_old]
    exact escrow
  · rw [escrow_before]
    exact over
  · rw [escrow_before]
    exact enough

/-- The owner of a stake waits until the lock is over, however long after, and sends one instruction that only they
sign. It pays the whole stake from the vault, the escrow is empty, and no account of anybody else changes. -/
theorem gov_staked_voter_exits_after_lock {d : UnlockCoins} (ready : UnlockReady d) {now : UInt64}
    (over : d.escrow.before.unlockSlot ≤ now) :
    (inSlot d now).ok ∧ (inSlot d now).escrow.after.amount = 0 ∧
      Transferred (inSlot d now).c (inSlot d now).committed d.mint.key d.vault.key d.coins.key d.authority.key
        d.escrow.before.amount ∧
      (inSlot d now).OnlyChanges [d.escrow.key, d.coins.key, d.vault.key] := by
  have address : CanonicalBump (vaultSeeds (inSlot d now).realm.key) (inSlot d now).pid (inSlot d now).authority.key
      (inSlot d now).realm.before.escAuthBump := by
    rw [realm_before]
    exact ready.authority
  have ok : (inSlot d now).ok := Lock.unlock_works (inSlot d now) (allowed_later ready.allowed over) ready.writable.1
    ready.writable.2 address ready.authoritySize ready.transfer
  obtain ⟨_, moved, left, _, others, _⟩ := Lock.unlock_effect (inSlot d now) ok
  rw [escrow_before] at left
  refine ⟨ok, ?_, ready.whole ▸ moved, others⟩
  have empty : d.escrow.before.amount - d.amount = 0 := by
    rw [ready.whole]
    exact UInt64.sub_self _
  exact (congrArg VoteEscrow.amount left).trans empty

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovIncRewardFwd."

end Percolator.Verify.PromiseGovIncRewardFwd
end PromiseGovIncRewardFwd
