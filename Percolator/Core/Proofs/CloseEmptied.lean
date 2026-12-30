import Percolator.Core.Proofs.OwnerOps
import Percolator.Core.Audit.CloseThin

/-! Proofs of `Percolator.Core.Audit.CloseEmptiedText` (`Audit/CloseThin.lean`): Op 27. -/
set_option autoImplicit false

namespace Percolator.Core.Audit.CloseEmptiedText
open Percolator.Core.Proofs (MoneyBooked)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Impl Percolator.Core.Impl.ClosePortfolio

/-- lean-svm's `query_ok` with `exists_unused` in place of `exists_const`. -/
local macro "reads_ok" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Query.query_bind, Query.query_pure, Query.check_ok, Query.ixLen, Query.lamports, Query.same,
    Query.byte, Query.tag, Query.word, Query.argByteAt, Query.argAt, Query.key_program, Query.key_account,
    Query.key_owner, Query.key_field, Except.ok.injEq, exists_eq_left, exists_eq_left', exists_and_left,
    Percolator.Core.exists_unused, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
        $defs,*] $(loc)?)

/-! ### Op 27 -/

theorem entry_eq_ : closeEmptiedEntry =
    exactly CloseEmptied.count (Handler.entry closeEmptied LeanSVM.getClockSlot 1) Err.invalidArgument :=
  funext fun input => congrFun (congrArg (fun entry => exactly 2 entry Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes_ : Attempt.Routes Percolator.Core.program IxOp.closeEmptied
    (exactly CloseEmptied.count (Handler.entry closeEmptied LeanSVM.getClockSlot 1) Err.invalidArgument) :=
  entry_eq_ ▸ Percolator.Core.routes (by simp [Percolator.Core.rows])

theorem safe (now : UInt64) : (closeEmptiedBase now).toUpdateN.Safe := by
  refine (closeEmptiedBase now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => Rec.Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => ?_)
  intro f hf
  cases hf

theorem bounded (now : UInt64) : (closeEmptiedBase now).toUpdateN.Bounded := by
  refine (closeEmptiedBase now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [closeEmptiedBase, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨trivial, show 0 + 4 ≤ 904 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have held : UInt64.ofNat (x.acct CloseEmptied.pfl).data.size = 904 :=
      (sat _ (List.Mem.head _)).exactSize 904 rfl
    simp only [closeEmptiedBase, noPlaceTaken]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals
      show (_ : Nat) ≤ (UInt64.ofNat (x.acct CloseEmptied.pfl).data.size).toNat
      rw [held]
      decide

theorem meets_iff (d : Call) : d.Meets (closeEmptiedBase d.c.slot) ↔
    d.metas.length = 2 ∧ d.Distinct ∧
    (d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.taker.writable) ∧
    UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.bankrupt = 1 ∧
    (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
      d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
  have specs : (∀ p ∈ (closeEmptiedBase d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
      d.pfl.writable ∧ PortfolioAt d.pfl.old d.pid ∧ d.taker.writable := by
    spec_facts [closeEmptiedBase, Rec.Portfolio.accountOf]
    exact and_assoc
  have reads : (closeEmptiedBase d.c.slot).read.eval d.inputs = .ok () ↔
      UInt64.ofNat d.ix.size = 1 ∧ d.pfl.before.bankrupt = 1 ∧
      (d.pfl.before.capital = 0 ∧ d.pfl.before.totalLockedMm = 0 ∧ d.pfl.before.totalMm = 0 ∧
        d.pfl.before.totalIm = 0) ∧ (∀ j < MAX_LEGS.toNat, (positionIn d.pfl.old.data j).active = 0) := by
    rw [Percolator.Core.Audit.OwnerOps.places_iff]
    simp only [closeEmptiedBase, noPlaceTaken]
    reads_ok [Rec.Portfolio.eval_q.bankrupt, Rec.Portfolio.eval_q.capital, Rec.Portfolio.eval_q.totalLockedMm,
      Rec.Portfolio.eval_q.totalMm, Rec.Portfolio.eval_q.totalIm, Rec.Leg.eval_qAt.active]
    simp only [and_assoc]
    exact Iff.rfl
  constructor
  · rintro ⟨count, distinct, sat, v, _, read, done⟩
    exact ⟨count, distinct, specs.mp sat, reads.mp read⟩
  · rintro ⟨count, distinct, sat, rest⟩
    exact ⟨count, distinct, specs.mpr sat, (), (), reads.mpr rest, rfl⟩

theorem met (d : Call) (ok : d.ok) : d.Meets (closeEmptiedBase d.c.slot) ∧
    (d.c.acctOrEmpty (d.key CloseEmptied.taker)).lamports.toNat +
      (d.c.acctOrEmpty (d.key CloseEmptied.pfl)).lamports.toNat < 2 ^ 64 :=
  d.met_closes_routed closeEmptiedBase 0 CloseEmptied.taker routes_ (safe _)
    (bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩) ok

theorem onlyIf : OnlyIf := by
  intro d ok
  obtain ⟨meets, room⟩ := met d ok
  obtain ⟨count, distinct, ⟨wp, record, wo⟩, len, mark, ⟨cap, locked, mm, im⟩, places⟩ :=
    (meets_iff d).mp meets
  exact ⟨count, distinct, (d.ix_size_iff 1 (by decide)).mp len, wp, wo, record, mark, cap, locked, mm, im,
    places, room⟩

theorem works : Works := by
  intro d ⟨count, distinct, one, wp, wo, record, mark, cap, locked, mm, im, places, room⟩
  exact d.meets_closes_routed closeEmptiedBase 0 CloseEmptied.taker routes_ (safe _)
    (bounded _) ⟨_, List.Mem.head _, rfl, rfl⟩ ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩
    (by change (0 : Fin 2) ≠ 1; decide) (fun _ _ _ => rfl) (fun _ => ⟨_, List.Mem.head _, rfl, rfl⟩)
    (fun p listed => by
      change p ∈ [(CloseEmptied.pfl, CloseEmptied.taker), (CloseEmptied.taker, CloseEmptied.pfl)] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> decide) (show UInt64.toNat 1 ≤ d.ix.size by rw [one]; decide)
    ((meets_iff d).mpr ⟨count, distinct, ⟨wp, record, wo⟩,
      (d.ix_size_iff 1 (by decide)).mpr one, mark, ⟨cap, locked, mm, im⟩, places⟩) room

/-- What a successful close left. -/
theorem closed (d : Call) (ok : d.ok) :
    d.pfl.Closed ∧ d.after.acctOrEmpty d.taker.key =
      { d.c.acctOrEmpty d.taker.key with lamports := (d.after.acctOrEmpty d.taker.key).lamports } ∧
    (d.after.acctOrEmpty d.taker.key).lamports.toNat =
      (d.c.acctOrEmpty d.taker.key).lamports.toNat + (d.c.acctOrEmpty d.pfl.key).lamports.toNat ∧
    d.OnlyChanges [d.pfl.key, d.taker.key] := by
  obtain ⟨_, _, ⟨_, record, _⟩, _⟩ := (meets_iff d).mp (met d ok).1
  have ran := d.ran_routed routes_ ok
  obtain ⟨_, ran⟩ := RanCalling.exactly d.fits ran (show 2 < 2 ^ 64 by decide)
  obtain ⟨closed, paid, sum, only, _⟩ := Handler.closes_effect closeEmptiedBase 0 CloseEmptied.taker
    d (safe d.c.slot) (bounded d.c.slot) ⟨_, List.Mem.head _, rfl, rfl⟩
    ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl⟩ (by change (0 : Fin 2) ≠ 1; decide)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => record.1) ok ran (show 2 < 2 ^ 64 by decide)
  exact ⟨closed _, paid, sum, only⟩

theorem effect : Effect := by
  intro d ok
  obtain ⟨closed, paid, sum, only⟩ := closed d ok
  exact ⟨closed, sum, paid, only⟩

end Percolator.Core.Audit.CloseEmptiedText
