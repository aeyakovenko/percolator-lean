import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.StructFrameAuto
import Percolator.GovernanceModule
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
