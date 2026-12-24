import Percolator.Core.Proofs.ExitRelease
import Percolator.Core.Proofs.LentSteps

/-! # Cross margin in full: if the losers can pay, anybody can turn every gain into cash

Close the three `sorry`s. Allowed axioms: propext, Classical.choice, Quot.sound. No native_decide, no bv_decide.
To build on: `release`, `settle`, `Holder`, `Move` (Core/Proofs/ExitRelease.lean) refresh a list of portfolios with
nobody's signature; `Owes` and `lentOpSteps` (Core/Proofs/Lent*.lean) say what a market owes in any history. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginFull
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Audit.Exit (Unsigned)
open Percolator.Core.Audit.PortfolioText (Call)

/-- The paid money of `p` alone pays all losses of `p` at the current prices: no gain elsewhere is needed. -/
def PaysOwnLosses (c : Chain) (p : Pubkey) : Prop :=
  ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat

theorem sum_filter_le {α : Type} (f : α → Nat) (p : α → Bool) (ls : List α) :
    ((ls.filter p).map f).sum ≤ (ls.map f).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · simp_all only [List.map_cons, List.sum_cons]
    (grind [])

private theorem sum_filter_add_le {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ (ls : List α) {x : α}, x ∈ ls → p x = false → f x + ((ls.filter p).map f).sum ≤ (ls.map f).sum := by
  intro ls
  intro x
  intro _
  intro _
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil]
  · simp_all only [List.mem_cons, List.map_cons, List.sum_cons]
    (grind [sum_filter_le])

theorem debt_older_le {op : UInt8} (r : Call op) {l : Rec.Leg} (hl : l ∈ r.mine) :
    r.debt l + ((r.older l).map r.debt).sum ≤ (r.mine.map r.debt).sum := by
  have p_false : decide (l.marketId < l.marketId) = false := by
    simp_all only [UInt64.lt_irrefl, decide_false]
  have h_use :=
    sum_filter_add_le r.debt (fun x => decide (x.marketId < l.marketId)) r.mine hl p_false
  simp_all only [UInt64.lt_irrefl, decide_false, Call.older]

/-- Warm-up 1, one call: who can pay all losses from free money has no broke position, so a refresh is not refused. -/
theorem nobody_broke (r : Call IxOp.refreshLeg) (happens : Sane r.c r.pid r.dex.key)
    (is : PortfolioOf r.c r.pid r.dex.key r.portfolio.key)
    (covered : ((r.mine.map r.debt).sum) ≤ r.h.capital.toNat) : ∀ l ∈ r.mine, ¬ r.Broke l := by
  intro l
  intro _
  have hfree : r.h.capital.toNat ≤ r.free := by
    simp_all only [Call.free, Call.sum, Nat.le_add_right]
  have hbound : ∀ l ∈ r.mine, r.debt l + ((r.older l).map r.debt).sum ≤ (r.mine.map r.debt).sum :=
    by
    intro l
    intro _
    rename_i l_1 a a_1
    have fwd : r.debt l_1 + (List.map r.debt (r.older l_1)).sum ≤ (List.map r.debt r.mine).sum :=
      debt_older_le r a
    have fwd_1 : r.debt l + (List.map r.debt (r.older l)).sum ≤ (List.map r.debt r.mine).sum :=
      debt_older_le r a_1
    simp_all only
  rename_i a
  have fwd : r.debt l + (List.map r.debt (r.older l)).sum ≤ (List.map r.debt r.mine).sum :=
    hbound l a
  apply Not.intro
  intro a_1
  (grind [Call.Broke, Call.missing, Call.sum])

theorem path_snoc {R : Chain → TxEntry → Chain → Prop} {c₀ a b : Chain} {es : List TxEntry} {e : TxEntry}
    (h : HistoryPath R c₀ es a) (step : R a e b) : ∃ es', HistoryPath R c₀ es' b := by
  have h_use := Never.path_append h (HistoryPath.entry step (HistoryPath.nil b))
  (grind [])

theorem path_reap {R : Chain → TxEntry → Chain → Prop} {c₀ a : Chain} {es : List TxEntry}
    (h : HistoryPath R c₀ es a) : ∃ es', HistoryPath R c₀ es' (reapZeroLamportAccounts a) := by
  have h_use := Never.path_append h (HistoryPath.reap (HistoryPath.nil (reapZeroLamportAccounts a)))
  simp_all only [List.append_nil]
  (grind [])

theorem path_time {R : Chain → TxEntry → Chain → Prop} {c₀ a b : Chain} {es : List TxEntry}
    (h : HistoryPath R c₀ es a) (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    ∃ es', HistoryPath R c₀ es' b := by
  have h_use := Never.path_append h (HistoryPath.time slot accts (HistoryPath.nil b))
  simp_all only [List.append_nil]
  (grind [])

theorem opcodes_eq : Percolator.Core.Audit.Program.opcodes = Percolator.Core.rows.map Prod.fst := by
  simp_all only [Program.opcodes]
  rfl

theorem entry_ours_listed {dep : Deployment} {a b : Chain} {metas sg data calls}
    (entry : dep.entrypoint = Percolator.Core.program)
    (step : EntryStep dep a (.ours metas sg data calls) b) :
    byteArrayRead data 0 ∈ Percolator.Core.rows.map Prod.fst := by
  have r :
    AgaveTxBounds a metas sg data ∧ Ran Percolator.Core.program a metas sg data dep.progId b :=
    by
    have h_use := EntryStep.ran step
    simp_all only [and_self]
  have h : byteArrayRead data 0 ∈ Percolator.Core.Audit.Program.opcodes :=
    by
    have h_use := (Percolator.Core.onlyListed a b metas sg data dep.progId r.1 r.2).2
    simp_all only [opcodes_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  simp_all only [opcodes_eq, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

theorem reached_prog_ne_zero {dep : Deployment} {c : Chain}
    (r : Reached Percolator.Core.program dep c) : dep.progId ≠ Pubkey.zero := by
  simp_all only [Reached, systemProgId, ne_eq, exists_and_left, not_false_eq_true]

theorem reached_nil {dep : Deployment} {c₀ : Chain}
    (e : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) :
    Reached Percolator.Core.program dep c₀ := by
  simp_all only [ne_eq, Reached, not_false_eq_true, exists_and_left, true_and]
  apply Exists.intro
  · apply And.intro; intro k; have fwd : ¬(c₀.acctOrEmpty k).owner = dep.progId := fresh k;
    (rotate_left 1;
      (focus {
          apply Exists.intro
          · apply LeanSVM.Verify.HistoryPath.nil
        });
      rotate_right 1);
    simp_all only [not_false_eq_true]

theorem owes_fresh (pid dex k : Pubkey) {c₀ : Chain}
    (fresh : ∀ a, (c₀.acctOrEmpty a).owner ≠ pid) : Lent.Owes c₀ pid dex k := by
  intro _
  intro _
  have fwd : (c₀.acctOrEmpty pid).owner ≠ pid := fresh pid
  have fwd_1 : (c₀.acctOrEmpty k).owner ≠ pid := fresh k
  have fwd_2 : (c₀.acctOrEmpty dex).owner ≠ pid := fresh dex
  simp_all only [ne_eq, MarketOf, false_and]

theorem due_settled_zero (c : Chain) (k p : Pubkey)
    (settled : ∀ l ∈ sided c p, l.market = k → l.entryK = index (marketAt c k) l.side) :
    Lent.due c p k = 0 := by
  simp_all only [Lent.due, Lent.held, List.mem_filter, decide_eq_true_eq, Lent.open_, Int.sub_self,
    Int.mul_zero, implies_true, Lent.sum_zero]

theorem reached_of_path {dep : Deployment} {c₀ b : Chain} {es : List TxEntry}
    (e : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId)
    (h : HistoryPath (EntryStep dep) c₀ es b) : Reached Percolator.Core.program dep b := by
  simp_all only [ne_eq, Reached, not_false_eq_true, exists_and_left, true_and]
  (grind [Reached])

theorem reached_of_snoc {dep : Deployment} {c₀ a b : Chain} {es : List TxEntry} {e : TxEntry}
    (e_ok : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId)
    (h : HistoryPath (EntryStep dep) c₀ es a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  have p : ∃ es', HistoryPath (EntryStep dep) c₀ es' b :=
    by
    have h_use := path_snoc h step
    simp_all only [ne_eq]
  have h_use :
    ∀ {x_0 : List TxEntry} {x_1 : Chain},
      HistoryPath (EntryStep dep) c₀ x_0 x_1 → Reached program dep x_1 :=
    reached_of_path e_ok ne fresh
  have fwd : Reached program dep a := h_use h
  simp_all only [ne_eq]
  obtain ⟨w, h_1⟩ := p
  have fwd_1 : Reached program dep b := h_use h_1
  simp_all only

theorem reached_step_entry {dep : Deployment} {a b : Chain} {e : TxEntry}
    (ra : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  have h :
    ∃ c₀ history,
      (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧ HistoryPath (EntryStep dep) c₀ history a :=
    by
    have h_use := ra.2.2
    simp_all only [ne_eq, exists_and_left]
  have h_use :
    ∀ {x_0 : Chain} {x_1 : List TxEntry} {x_2 : Chain} {x_3 : TxEntry} {x_4 : Chain},
      (∀ (k : Pubkey), (x_0.acctOrEmpty k).owner ≠ dep.progId) →
        HistoryPath (EntryStep dep) x_0 x_1 x_2 →
          EntryStep dep x_2 x_3 x_4 → Reached program dep x_4 :=
    reached_of_snoc ra.1 ra.2.1
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨w, h⟩ := h
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  have fwd : Reached program dep b :=
    (fun {x_0 : Chain} {x_1 : List TxEntry} {x_2 : Chain} {x_3 : TxEntry} {x_4 : Chain} =>
        (h_use :
          (∀ (k : Pubkey), ¬(x_0.acctOrEmpty k).owner = dep.progId) →
            HistoryPath (EntryStep dep) x_0 x_1 x_2 →
              EntryStep dep x_2 x_3 x_4 → Reached program dep x_4))
      left h step
  simp_all only

theorem reached_step_reap {dep : Deployment} {a : Chain}
    (ra : Reached Percolator.Core.program dep a) :
    Reached Percolator.Core.program dep (reapZeroLamportAccounts a) := by
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := ra
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  (grind [Reached, path_reap])

theorem reached_step_time {dep : Deployment} {a b : Chain}
    (ra : Reached Percolator.Core.program dep a) (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    Reached Percolator.Core.program dep b := by
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := ra
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  (grind [Reached, path_time])

theorem owes_step_ours {dep : Deployment} {dex k : Pubkey} {a b : Chain} {metas sg data calls}
    (ra : Reached Percolator.Core.program dep a) (rb : Reached Percolator.Core.program dep b)
    (fits : LossesFit a dep.progId dex k) (step : EntryStep dep a (.ours metas sg data calls) b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  have listed : byteArrayRead data 0 ∈ Percolator.Core.rows.map Prod.fst :=
    by
    have h_use := entry_ours_listed ra.1 step
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  have h_use :=
    Lent.lentOpSteps _ listed dep dex k a b metas sg data calls ra.1
      (Never.reached_sane Never.opsStep ra).2 (Never.reached_sane Never.opsStep rb).2
      (Exact.reached_exact_of Never.opsStep ra dex) fits rfl step owes
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

theorem owes_step_other {dep : Deployment} {dex k : Pubkey} {a b : Chain} {p : Pubkey}
    (ra : Reached Percolator.Core.program dep a) (step : EntryStep dep a (.other p) b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero ra
  have fwd_1 : Never.OpsStep := Never.opsStep
  have fwd_2 : Never.Quiet dep.progId a b := Never.quiet_other fwd step
  have fwd_3 : Never.Numbered a dep.progId ∧ ∀ (dex : Pubkey), Sane a dep.progId dex :=
    Never.reached_sane fwd_1 ra
  simp_all only [ne_eq]
  obtain ⟨left, right⟩ := fwd_3
  (grind [Lent.owes_quiet, Never.quiet_other, reached_prog_ne_zero, Never.reached_sane,
      Never.opsStep])

theorem owes_step_entry {dep : Deployment} {dex k : Pubkey} {a b : Chain} {e : TxEntry}
    (ra : Reached Percolator.Core.program dep a) (rb : Reached Percolator.Core.program dep b)
    (fits : LossesFit a dep.progId dex k) (step : EntryStep dep a e b)
    (owes : Lent.Owes a dep.progId dex k) : Lent.Owes b dep.progId dex k := by
  set_option tactic.hygienic false in cases h_case_14 : e
  · subst h_case_14
    (grind [owes_step_ours, owes_step_other])
  · subst h_case_14
    (grind [owes_step_ours, owes_step_other])

theorem reached_owes (dep : Deployment) (dex k : Pubkey) :
    ∀ a es b (path : HistoryPath (fun a e b => LossesFit a dep.progId dex k ∧ EntryStep dep a e b) a es b),
      Reached Percolator.Core.program dep a → Lent.Owes a dep.progId dex k →
      Reached Percolator.Core.program dep b ∧ Lent.Owes b dep.progId dex k := by
  intro a
  intro es
  intro b
  intro path
  intro _
  intro _
  set_option tactic.hygienic false in induction path
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_5 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq, and_self]
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId c' (reapZeroLamportAccounts c') := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_5 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd
    have fwd_6 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_7 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := step
    obtain ⟨left_1, right_1⟩ := fwd_7
    (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
        owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
        Never.opsStep])
  · rename_i a_1 a_2
    have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1
    have fwd_1 : Never.OpsStep := Never.opsStep
    have fwd_2 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd
    have fwd_3 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd
    have fwd_4 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd
    have fwd_5 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd
    have fwd_6 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1
    simp_all only [ne_eq]
    obtain ⟨left, right⟩ := fwd_6
    (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
        owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
        Never.opsStep])
  · rename_i a_1 a_2; have fwd : dep.progId ≠ Pubkey.zero := reached_prog_ne_zero a_1;
    have fwd_1 : Never.OpsStep := Never.opsStep;
    have fwd_2 : Never.Quiet dep.progId c' (reapZeroLamportAccounts c') := Never.quiet_reap fwd;
    have fwd_3 : Never.Quiet dep.progId a (reapZeroLamportAccounts a) := Never.quiet_reap fwd;
    have fwd_4 : Never.Quiet dep.progId c'' (reapZeroLamportAccounts c'') := Never.quiet_reap fwd;
    have fwd_5 : Never.Quiet dep.progId b (reapZeroLamportAccounts b) := Never.quiet_reap fwd;
    have fwd_6 : Never.Quiet dep.progId c (reapZeroLamportAccounts c) := Never.quiet_reap fwd;
    have fwd_7 : Never.Quiet dex c c' := Never.quiet_time accts;
    have fwd_8 : Never.Quiet k c c' := Never.quiet_time accts;
    have fwd_9 : Never.Numbered c dep.progId ∧ ∀ (dex : Pubkey), Sane c dep.progId dex :=
      Never.reached_sane fwd_1 a_1;
    simp_all only [ne_eq]; obtain ⟨left, right⟩ := fwd_9; apply rest_ih;
    ·
      (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
          owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time, Never.reached_sane,
          Never.opsStep]);
    · apply Percolator.Core.Proofs.Lent.owes_quiet;
      (rotate_left 2;
        (focus { exact a_2
          });
        rotate_right 2);
      ·
        (grind [reached_prog_ne_zero, reached_step_entry, reached_step_reap, reached_step_time,
            owes_step_entry, Lent.owes_quiet, Never.quiet_reap, Never.quiet_time,
            Never.reached_sane, Never.opsStep]);
      · simp_all only

theorem reachedWithLosses_owes {dep : Deployment} {dex k : Pubkey} {c : Chain}
    (reached : ReachedWithLossesInFull dep dex k c) :
    Reached Percolator.Core.program dep c ∧ Lent.Owes c dep.progId dex k := by
  simp_all only [ReachedWithLossesInFull, ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := reached
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  have fwd : Lent.Owes w dep.progId k dex := owes_fresh dep.progId k dex left_2
  have fwd_1 : Lent.Owes w dep.progId dex dex := owes_fresh dep.progId dex dex left_2
  have fwd_2 : Lent.Owes w dep.progId k k := owes_fresh dep.progId k k left_2
  have fwd_3 : Lent.Owes w dep.progId dex k := owes_fresh dep.progId dex k left_2
  have fwd_4 : Reached program dep w := reached_nil left left_1 left_2
  (grind [ReachedWithLossesInFull, reached_nil, owes_fresh, reached_owes])

theorem dues_settled_zero (c : Chain) (pid dex k : Pubkey) (ps : List Pubkey)
    (are : ∀ p ∈ ps, PortfolioOf c pid dex p)
    (settled : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : Lent.dues c ps k = 0 := by
  simp_all only [Lent.dues]
  (grind [Lent.dues, Lent.sum_zero, due_settled_zero])

theorem balanced_settled_can_pay {c : Chain} {pid dex k : Pubkey}
    (bal : Lent.Balanced c pid dex k) (active : (marketAt c k).status = STATUS_ACTIVE)
    (settled : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : CanPay (marketAt c k) := by
  have z : ∀ ps : List Pubkey, (∀ p ∈ ps, PortfolioOf c pid dex p) → Lent.dues c ps k = 0 :=
    by
    intro ps
    intro _
    rename_i a
    have fwd : Lent.dues c ps k = 0 := dues_settled_zero c pid dex k ps a settled
    simp_all only [Lent.Balanced, ne_eq, Lent.room, POS_SCALE, UInt64.reduceToNat, K_SCALE,
      Nat.reduceMul, Int.cast_ofNat_Int]
  simp_all only [Lent.Balanced, ne_eq, Lent.room, POS_SCALE, UInt64.reduceToNat, K_SCALE,
    Nat.reduceMul, Int.cast_ofNat_Int, Positions.CanPay, funds, true_and, ge_iff_le]
  obtain ⟨w, h⟩ := bal
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  have fwd : Lent.dues c w k = 0 := z w left_1
  simp_all only [implies_true]
  (omega)

/-- Warm-up 2, one state: once every position of an active market is settled, the market can pay every gain it owes. -/
theorem settled_market_can_pay (dep : Deployment) (dex k : Pubkey) (c : Chain)
    (reached : ReachedWithLossesInFull dep dex k c) (market : MarketOf c dep.progId dex k)
    (active : (marketAt c k).status = STATUS_ACTIVE)
    (settled : ∀ p, PortfolioOf c dep.progId dex p → ∀ l ∈ sided c p, l.market = k →
      l.entryK = index (marketAt c k) l.side) : CanPay (marketAt c k) := by
  have fwd : Reached program dep c ∧ Lent.Owes c dep.progId dex k := reachedWithLosses_owes reached
  obtain ⟨left, right⟩ := fwd
  apply Percolator.Core.Proofs.CrossMarginFull.balanced_settled_can_pay
  · apply right
    · simp_all only
    · simp_all only
  · simp_all only
  · intro p a l a_1 a_2
    subst a_2
    have fwd : Reached program dep c ∧ Lent.Owes c dep.progId dex l.market :=
      reachedWithLosses_owes reached
    simp_all only
    obtain ⟨left, right⟩ := fwd
    (grind [reachedWithLosses_owes, balanced_settled_can_pay])

/-! ### Step 3: One refresh of a portfolio with `PaysOwnLosses` -/

def refreshCall {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    Call IxOp.refreshLeg :=
  h.call IxOp.refreshLeg ⟨#[IxOp.refreshLeg]⟩ (by decide) (by decide) (by decide)

theorem refreshCall_dex {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).dex.key = dex := by
  simp_all only [Call.dex, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Fin.val_zero, List.getElem_cons_zero, List.not_mem_nil]

theorem refreshCall_portfolio {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).portfolio.key = p := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    List.not_mem_nil]

theorem refreshCall_keys {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).markets.map (·.key) = Exit.keysOf c p := by
  simp_all only [Call.markets, Attempt.passed, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, List.not_mem_nil, List.drop_succ_cons, List.drop_zero,
    List.map_map]
  ext i a : 2
  simp_all only [List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply, Exit.writable,
    exists_eq_right]

theorem refreshCall_writable {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).portfolio.writable ∧ ∀ m ∈ (refreshCall h).markets, m.writable := by
  simp_all only [Call.portfolio, Attempt.account, Attempt.accountAt, refreshCall, Exit.Holder.call,
    Exit.metasOf, Exit.writable, Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero,
    List.not_mem_nil, metaIsWritable, List.any_cons, Bool.and_false, BEq.rfl, Bool.and_self,
    List.any_map, Bool.true_or, Bool.or_true, Call.markets, Attempt.passed, Bool.and_true,
    Bool.false_or, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Function.comp_apply,
    exists_eq_right, List.drop_succ_cons, List.drop_zero, List.map_map, List.mem_map,
    forall_exists_index, and_imp, or_true, forall_apply_eq_imp_iff₂, implies_true, and_self]

theorem refreshCall_mine {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).mine = positions c p := by
  have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_portfolio, Call.mine]
  rfl

theorem refreshCall_h {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).h = portfolioAt c p := by
  have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_portfolio, Call.h]
  rfl

theorem refreshCall_debt {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) (l : Rec.Leg) :
    (refreshCall h).debt l = shortBy c l := by
  simp_all only [Call.debt, Call.loss, Call.result, Call.m, shortBy, booked, result]
  rfl

theorem refreshCall_c {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).c = c := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem refreshCall_pid {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).pid = pid := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem refreshCall_ix {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    (refreshCall h).ix = ⟨#[IxOp.refreshLeg]⟩ := by
  simp_all only [refreshCall, Exit.Holder.call]

theorem call_capital_eq {op : UInt8} (r : Call op) :
    r.h.capital.toNat = (portfolioAt r.c r.portfolio.key).capital.toNat := by
  simp_all only [Call.h, Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one,
    portfolioAt]
  rfl

theorem pays_def (c : Chain) (p : Pubkey) (h : PaysOwnLosses c p) :
    ((positions c p).map (shortBy c)).sum ≤ (portfolioAt c p).capital.toNat := by
  simp_all only [PaysOwnLosses]

theorem debt_eq_shortBy (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    r.debt l = shortBy r.c l := by
  simp_all only [Call.debt, Call.loss, Call.result, Call.m, shortBy, booked, result]

theorem call_mine {op : UInt8} (r : Call op) : r.mine = positions r.c r.portfolio.key := by
  simp_all only [Call.mine]

theorem debt_sum_eq (r : Call IxOp.refreshLeg) :
    (r.mine.map r.debt).sum = ((positions r.c r.portfolio.key).map (shortBy r.c)).sum := by
  have h_use :
    ∀ {x_0 : List Rec.Leg}, (List.map r.debt x_0).sum = (List.map (shortBy r.c) x_0).sum :=
    congrArg List.sum (List.map_congr_left fun l _ => debt_eq_shortBy r l)
  simp_all only [Call.mine]

theorem nat_le_of_eq_le_eq {a b c d : Nat} (h1 : a = b) (h2 : b ≤ c) (h3 : d = c) : a ≤ d := by
  subst h1 h3
  simp_all only

theorem covered_of_pays (r : Call IxOp.refreshLeg) (pays : PaysOwnLosses r.c r.portfolio.key) :
    (r.mine.map r.debt).sum ≤ r.h.capital.toNat := by
  have h_use :=
    nat_le_of_eq_le_eq (debt_sum_eq r) (pays_def r.c r.portfolio.key pays) (call_capital_eq r)
  simp_all only

theorem call_not_broke {c : Chain} {pid dex p : Pubkey} (r : Call IxOp.refreshLeg)
    (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex) (atP : r.portfolio.key = p)
    (sane : Sane c pid dex) (is : PortfolioOf c pid dex p) (pays : PaysOwnLosses c p) :
    ∀ l ∈ r.mine, ¬ r.Broke l := by
  intro l
  intro _
  have h_use :=
    nobody_broke r (atC ▸ atPid ▸ atDex ▸ sane) (atC ▸ atPid ▸ atDex ▸ atP ▸ is)
      (covered_of_pays r (atC ▸ atP ▸ pays))
  rename_i a
  subst atC atPid atDex atP
  have fwd : ¬r.Broke l := h_use l a
  simp_all only [not_false_eq_true]

theorem refreshCall_not_broke {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l := by
  intro l
  intro _
  have h_use :=
    call_not_broke (refreshCall h) rfl rfl (refreshCall_dex h) (refreshCall_portfolio h)
      h.ready.sane h.is pays
  rename_i a
  have fwd : ¬(refreshCall h).Broke l := h_use l a
  simp_all only [not_false_eq_true]

theorem call_ok {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (r : Call IxOp.refreshLeg) (atC : r.c = c) (atPid : r.pid = pid) (atDex : r.dex.key = dex)
    (atP : r.portfolio.key = p) (atIx : r.ix = ⟨#[IxOp.refreshLeg]⟩)
    (atKeys : r.markets.map (·.key) = Exit.keysOf c p)
    (wp : r.portfolio.writable) (wm : ∀ m ∈ r.markets, m.writable)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l) : r.ok := by
  have hsane : Sane r.c r.pid r.dex.key :=
    by
    have h_use := h.ready.sane
    subst atC atPid atDex atP
    simp_all only
  have hback : VaultCovers r.c r.pid r.dex.key vault :=
    by
    have h_use := h.ready.backed
    subst atC atPid atDex atP
    simp_all only
  have hdex : DexOf r.c r.pid r.dex.key :=
    by
    have h_use := h.there
    subst atC atPid atDex atP
    simp_all only
  have his : PortfolioOf r.c r.pid r.dex.key r.portfolio.key :=
    by
    have h_use := h.is
    subst atC atPid atDex atP
    simp_all only
  have hfew : tokens r.c vault < most :=
    by
    have h_use := h.ready.few
    subst atC atPid atDex atP
    simp_all only
  have hkeys : (r.markets.map (·.key)).Perm (r.mine.map (·.market)) :=
    by
    have h_use := Exit.Holder.keys_perm r.c r.portfolio.key
    subst atC atPid atDex atP
    simp_all only [Call.mine]
  have hrising : (r.markets.map fun k => (marketAt r.c k.key).marketId.toNat).Pairwise (· < ·) :=
    by
    have h_use := Exit.Holder.rising h
    subst atC atPid atDex atP
    simp_all only
    (grind [])
  have h_use :=
    PortfolioWorkable.oneOfThemWorks r vault hsane hback hfew hdex his hkeys hrising wp wm
  have h_use_1 := atIx
  have h_use_2 := none
  subst atC atPid atDex atP
  simp_all only [not_false_eq_true, implies_true, forall_const, ByteArray.mk.injEq, Array.mk.injEq,
    List.cons.injEq, and_true, false_implies, forall_exists_index, and_imp]

theorem refreshCall_ok {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) : (refreshCall h).ok := by
  have h_use :=
    call_ok h (refreshCall h) (refreshCall_c h) (refreshCall_pid h) (refreshCall_dex h)
      (refreshCall_portfolio h) (refreshCall_ix h) (refreshCall_keys h) (refreshCall_writable h).1
      (refreshCall_writable h).2 (refreshCall_not_broke h pays)
  simp_all only

theorem nat_sum_zero {α : Type} (f : α → Nat) : ∀ ls : List α, (∀ a ∈ ls, f a = 0) → (ls.map f).sum = 0 := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil]
  ·
    simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons, Nat.add_zero]

theorem gain_loss_of_result_zero {op : UInt8} (r : Call op) (l : Rec.Leg) (h : r.result l = 0) :
    r.gain l = l.posPnl.toNat ∧ r.loss l = 0 := by
  simp_all only [Call.gain, Int.add_zero, Int.toNat_natCast, Call.loss, Int.toNat_neg_natCast,
    and_self]

theorem call_before_money_eq {op : UInt8} (r : Call op) :
    r.h.capital.toNat + r.h.totalLockedMm.toNat = money r.c r.portfolio.key := by
  simp_all only [Call.h, Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one, money,
    portfolioAt]
  rfl

theorem call_after_money_eq {op : UInt8} (r : Call op) :
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat = money r.after r.portfolio.key := by
  simp_all only [Call.h', Call.portfolio, Attempt.account, Attempt.accountAt, Fin.val_one, money,
    portfolioAt]
  rfl

theorem sum_gain_sub_loss (r : Call IxOp.refreshLeg) (ls : List Rec.Leg) :
    (Call.sum r.gain ls : Int) - Call.sum r.loss ls =
      Call.sum (·.posPnl.toNat) ls + (ls.map r.result).sum := by
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [Call.sum, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.sub_self,
      Int.add_zero]
  · simp_all only [Call.sum, List.map_cons, Call.gain, List.sum_cons, Int.natCast_add,
      Int.ofNat_toNat, Call.loss]
    (omega)

theorem sum_sub_paid (r : Call IxOp.refreshLeg) (ls : List Rec.Leg) :
    Call.sum (fun l => r.gain l - r.paid l) ls + Call.sum r.paid ls = Call.sum r.gain ls := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [Call.sum, List.map_nil, List.sum_nil, Nat.add_zero]
  · simp_all only [Call.sum, List.map_cons, List.sum_cons]
    (grind [Call.sum, Proofs.PortfolioThen.paid_le_gain])

theorem call_mine_after {op : UInt8} (r : Call op) : r.mine' = positions r.after r.portfolio.key := by
  simp_all only [Call.mine']

theorem refresh_missing_sum_zero (r : Call IxOp.refreshLeg) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    Call.sum r.missing r.mine = 0 := by
  simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, Call.sum, implies_true, nat_sum_zero]

theorem table_pair (r : Call IxOp.refreshLeg) (h : r.Happened) :
    ∃ p : List Rec.Leg × List Rec.Leg, Proofs.PortfolioThen.Table r p.1 p.2 := by
  have h_use := Proofs.PortfolioThen.table (.inl rfl) h
  simp_all only [Prod.exists]

theorem table_money_of (r : Call IxOp.refreshLeg) (h : r.Happened) {L A : List Rec.Leg}
    (t : Proofs.PortfolioThen.Table r L A) :
    Call.sum (·.posPnl.toNat) r.mine' = Call.sum (fun l => r.gain l - r.paid l) r.mine ∧
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine + Call.sum r.missing r.mine := by
  have h_use := (Proofs.PortfolioThen.Table.money (.inl rfl) h t).2
  simp_all only [Nat.add_left_cancel_iff, and_self]

theorem call_table_money (r : Call IxOp.refreshLeg) (h : r.Happened) :
    Call.sum (·.posPnl.toNat) r.mine' = Call.sum (fun l => r.gain l - r.paid l) r.mine ∧
    r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
      r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine + Call.sum r.missing r.mine := by
  set_option tactic.hygienic false in cases h_case_9 : table_pair r h
  have fwd :
    Call.sum (fun (x : Rec.Leg) => x.posPnl.toNat) r.mine' =
        Call.sum (fun (l : Rec.Leg) => r.gain l - r.paid l) r.mine ∧
      r.h'.capital.toNat + r.h'.totalLockedMm.toNat + Call.sum r.loss r.mine =
        r.h.capital.toNat + r.h.totalLockedMm.toNat + Call.sum r.paid r.mine +
          Call.sum r.missing r.mine :=
    table_money_of r h h_1
  simp_all only [Prod.exists, Nat.add_left_cancel_iff, and_self]

theorem worth_arith (m1 m2 p1 p2 g l pd ms : Nat) (rz : Int)
    (h1 : p2 + pd = g) (h2 : m2 + l = m1 + pd + ms) (h3 : ms = 0)
    (h4 : (g : Int) - l = p1 + rz) :
    (m2 : Int) + p2 = m1 + p1 + rz := by
  subst h1 h3
  simp_all only [Int.natCast_add, Nat.add_zero]
  (omega)

theorem nat_worth_1 {a b c d e : Nat} (h1 : a = b) (h2 : b + c = d) (h3 : a = e) : e + c = d := by
  subst h1 h2 h3
  simp_all only [Nat.add_left_cancel_iff]

theorem nat_worth_2 {a1 a2 m1 m2 l pd ms : Nat} (h : a2 + l = a1 + pd + ms) (h1 : a1 = m1) (h2 : a2 = m2)
    (h3 : ms = 0) : m2 + l = m1 + pd := by
  subst h1 h2 h3
  simp_all only [Nat.add_zero, Nat.add_left_cancel_iff]

theorem int_worth_3 {a b c d : Nat} {x y : Int} (h1 : (a : Int) - b = c + x) (h2 : c = d) (h3 : x = y) :
    (a : Int) - b = d + y := by
  subst h2 h3
  simp_all only

theorem int_eq_of_five {a1 b1 a2 b2 c1 d1 c2 d2 : Nat} {e1 e2 : Int}
    (h : (b1 : Int) + b2 = a1 + a2 + e1)
    (ha1 : a1 = c1) (hb1 : b1 = d1) (ha2 : a2 = c2) (hb2 : b2 = d2) (he : e1 = e2) :
    (d1 : Int) + d2 = c1 + c2 + e2 := by
  subst ha1 hb1 ha2 hb2 he
  simp_all only

theorem nat_worth_1_bounds {a b c d e : Nat} (h1 : a = b) (h2 : b + c = d) (h3 : a = e) :
    e + c ≤ d ∧ d ≤ e + c := by
  subst h1 h2 h3
  simp_all only [Std.le_refl, and_self]

theorem worth_arith_bounds (m1 m2 p1 p2 g l pd ms : Nat) (rz : Int)
    (h1 : p2 + pd ≤ g ∧ g ≤ p2 + pd) (h2 : m2 + l = m1 + pd + ms) (h3 : ms = 0)
    (h4 : (g : Int) - l = p1 + rz) :
    (m2 : Int) + p2 ≤ m1 + p1 + rz ∧ (m1 : Int) + p1 + rz ≤ m2 + p2 := by
  subst h3
  simp_all only [Nat.add_zero]
  obtain ⟨left, right⟩ := h1
  (omega)

theorem int_eq_of_five_bounds {a1 b1 a2 b2 c1 d1 c2 d2 : Nat} {e1 e2 : Int}
    (h : (b1 : Int) + b2 ≤ a1 + a2 + e1 ∧ (a1 : Int) + a2 + e1 ≤ b1 + b2)
    (ha1 : a1 = c1) (hb1 : b1 = d1) (ha2 : a2 = c2) (hb2 : b2 = d2) (he : e1 = e2) :
    (d1 : Int) + d2 ≤ c1 + c2 + e2 ∧ (c1 : Int) + c2 + e2 ≤ d1 + d2 := by
  subst ha1 hb1 ha2 hb2 he
  simp_all only [and_self]

theorem call_mine_sum (r : Call IxOp.refreshLeg) :
    Call.sum (·.posPnl.toNat) r.mine = ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum := by
  simp_all only [Call.sum, Call.mine]

theorem call_mine_after_sum (r : Call IxOp.refreshLeg) :
    Call.sum (·.posPnl.toNat) r.mine' = ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum := by
  simp_all only [Call.sum, Call.mine']

theorem call_worth_1_bounds (r : Call IxOp.refreshLeg) (h : r.Happened) :
    Call.sum (·.posPnl.toNat) r.mine' + Call.sum r.paid r.mine ≤ Call.sum r.gain r.mine ∧
    Call.sum r.gain r.mine ≤ Call.sum (·.posPnl.toNat) r.mine' + Call.sum r.paid r.mine := by
  have h_use := nat_worth_1_bounds (call_table_money r h).1 (sum_sub_paid r r.mine) rfl
  simp_all only [and_self]

theorem call_worth_clean_bounds (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ((r.h'.capital.toNat + r.h'.totalLockedMm.toNat : Nat) : Int) +
        ((Call.sum (·.posPnl.toNat) r.mine' : Nat) : Int) ≤
      (r.h.capital.toNat + r.h.totalLockedMm.toNat : Nat) +
        (Call.sum (·.posPnl.toNat) r.mine : Nat) + (r.mine.map r.result).sum ∧
    (r.h.capital.toNat + r.h.totalLockedMm.toNat : Nat) +
        (Call.sum (·.posPnl.toNat) r.mine : Nat) + (r.mine.map r.result).sum ≤
      ((r.h'.capital.toNat + r.h'.totalLockedMm.toNat : Nat) : Int) +
        ((Call.sum (·.posPnl.toNat) r.mine' : Nat) : Int) := by
  have happ : r.Happened := by
    have h_use := ok
    have h_use_1 := sane
    simp_all only [Call.Happened, and_self]
  have h_use :=
    worth_arith_bounds (r.h.capital.toNat + r.h.totalLockedMm.toNat)
      (r.h'.capital.toNat + r.h'.totalLockedMm.toNat) (Call.sum (·.posPnl.toNat) r.mine)
      (Call.sum (·.posPnl.toNat) r.mine') (Call.sum r.gain r.mine) (Call.sum r.loss r.mine)
      (Call.sum r.paid r.mine) (Call.sum r.missing r.mine) (r.mine.map r.result).sum
      (call_worth_1_bounds r happ) (call_table_money r happ).2 (refresh_missing_sum_zero r none)
      (sum_gain_sub_loss r r.mine)
  simp_all only [Int.natCast_add, and_self]

theorem call_worth_bounds (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum ≤
      money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum ∧
    money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum ≤
      (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum := by
  have h_use :=
    int_eq_of_five_bounds (call_worth_clean_bounds r sane ok none) (call_before_money_eq r)
      (call_after_money_eq r) (call_mine_sum r) (call_mine_after_sum r)
      (congrArg List.sum (congrArg (List.map r.result) (call_mine r)))
  simp_all only [and_self]

theorem call_worth (r : Call IxOp.refreshLeg)
    (sane : Sane r.c r.pid r.dex.key) (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    (money r.after r.portfolio.key : Int) + ((positions r.after r.portfolio.key).map (·.posPnl.toNat)).sum =
      money r.c r.portfolio.key + ((positions r.c r.portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions r.c r.portfolio.key).map r.result).sum := by
  have h_use :=
    Int.le_antisymm (call_worth_bounds r sane ok none).1 (call_worth_bounds r sane ok none).2
  simp_all only

theorem onlyMoneyMoved_index {m m' : Rec.Market} (h : OnlyMoneyMoved m m') (s : UInt8) :
    index m' s = index m s := by
  by_cases h_case_3 : s = SIDE_LONG
  · subst h_case_3
    (grind [OnlyMoneyMoved, Positions.index])
  · (grind [OnlyMoneyMoved, Positions.index])

theorem market_ne_portfolio {c : Chain} {pid dex k p : Pubkey}
    (mk : MarketOf c pid dex k) (pf : PortfolioOf c pid dex p) : k ≠ p := by
  have sm : (c.acctOrEmpty k).data.size = Rec.Market.size.toNat :=
    by
    have h_use := mk.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat]
  have sp : (c.acctOrEmpty p).data.size = Rec.Portfolio.accountSize.toNat :=
    by
    have h_use := pf.2.1
    simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize,
      Rec.Portfolio.size, Rec.Leg.size, MAX_LEGS, UInt64.reduceMul, UInt64.reduceAdd]
  simp_all only [Rec.Market.size, UInt64.reduceToNat, Rec.Portfolio.accountSize, Rec.Portfolio.size,
    Rec.Leg.size, MAX_LEGS, UInt64.reduceMul, UInt64.reduceAdd, ne_eq]
  apply Not.intro
  intro a
  subst a
  simp_all only [Nat.reduceEqDiff]

theorem list_map_natCast_sum {α : Type} (f : α → Nat) (ls : List α) :
    ((ls.map (fun x => (f x : Int))).sum) = ((ls.map f).sum : Int) := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.map_nil, List.sum_nil, Int.cast_ofNat_Int]
  · simp_all only [List.map_cons, List.sum_cons, Int.natCast_add]

theorem call_onlyMoneyMoved_of_mem (r : Call IxOp.refreshLeg) (happ : r.Happened)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l) {l : Rec.Leg} (hl : l ∈ positions r.c r.portfolio.key) :
    OnlyMoneyMoved (marketAt r.c l.market) (marketAt r.after l.market) := by
  have mem : l ∈ r.mine := by
    have h_use := call_mine r
    simp_all only
  have h_use := Proofs.PortfolioMoney.onlyMoneyMoves (.inl rfl) happ mem (none l mem)
  have fwd : ¬r.Broke l := none l mem
  simp_all only [Call.m, not_false_eq_true]

theorem call_index_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    {k : Pubkey} (hk : k ∈ Exit.keysOf r.c r.portfolio.key) (s : UInt8) :
    index (marketAt r.after k) s = index (marketAt r.c k) s := by
  have happ : r.Happened := by
    have h_use := ok
    have h_use_1 := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have h_use :
    ∀ {x_0 : Rec.Leg},
      x_0 ∈ positions r.c r.portfolio.key →
        OnlyMoneyMoved (marketAt r.c x_0.market) (marketAt (Attempt.after r) x_0.market) :=
    call_onlyMoneyMoved_of_mem r happ none
  set_option tactic.hygienic false in cases h_case_16 : h.mem_keys hk
  simp_all only
  obtain ⟨left, right⟩ := h_1
  subst right
  have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
    h_use left
  have fwd_1 : index (marketAt (Attempt.after r) w.market) s = index (marketAt r.c w.market) s :=
    onlyMoneyMoved_index fwd s
  simp_all only

theorem call_index_not_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) {k : Pubkey} (mk : MarketOf r.c r.pid r.dex.key k)
    (hk : k ∉ Exit.keysOf r.c r.portfolio.key) (s : UInt8) :
    index (marketAt r.after k) s = index (marketAt r.c k) s := by
  have notP : k ≠ r.portfolio.key :=
    by
    have h_use := market_ne_portfolio mk h.is
    simp_all only [ne_eq, not_false_eq_true]
  have only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have h_use := (Proofs.PortfolioRan.onlyTheseAccounts r (.inl rfl) ok).1
    simp_all only [ne_eq]
  have same_acct : r.after.acctOrEmpty k = r.c.acctOrEmpty k :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈
              r.portfolio.key :: List.map (fun (x : AttemptAccount Rec.Market) => x.key) r.markets →
          (Attempt.after r).acctOrEmpty x_0 = r.c.acctOrEmpty x_0 :=
      r.after_of_onlyChanges ok only
    simp_all only [ne_eq, List.mem_cons, not_or, and_imp, not_false_eq_true]
  simp_all only [ne_eq, index, marketAt]

theorem call_index_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → ∀ s, index (marketAt r.after k) s = index (marketAt r.c k) s := by
  intro k
  intro _
  intro s
  have h_use :
    ∀ {x_0 : Pubkey},
      x_0 ∈ Exit.keysOf r.c r.portfolio.key →
        ∀ (s : UInt8), index (marketAt (Attempt.after r) x_0) s = index (marketAt r.c x_0) s :=
    call_index_in_keys r h ok none
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      MarketOf r.c r.pid r.dex.key x_0 →
        ¬x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∀ (s : UInt8), index (marketAt (Attempt.after r) x_0) s = index (marketAt r.c x_0) s :=
    call_index_not_in_keys r h atKeys ok
  by_cases h_case_19 : k ∈ Exit.keysOf r.c r.portfolio.key
  · have fwd : index (marketAt (Attempt.after r) k) s = index (marketAt r.c k) s :=
      h_use h_case_19 s
    simp_all only
  · rename_i a
    have fwd : index (marketAt (Attempt.after r) k) s = index (marketAt r.c k) s :=
      h_use_1 a h_case_19 s
    simp_all only [not_false_eq_true]

theorem call_positions_stay_fwd_of (r : Call IxOp.refreshLeg) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    {L A : List Rec.Leg} (t : Proofs.PortfolioThen.Table r L A) :
    ∀ l ∈ sided r.c r.portfolio.key, ∃ l' ∈ positions r.after r.portfolio.key,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  have mem : l ∈ r.mine := by
    have h_use := call_mine r
    simp_all only [Call.mine, sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not]
  have fine : ¬r.Broke l := by
    have h_use := none l mem
    simp_all only [not_false_eq_true]
  have notDone : ¬r.Done l := by
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_false_eq_true, Call.Done, false_and]
  have ex : ∃ l' ∈ r.mine', Proofs.PortfolioThen.Now r l l' :=
    by
    have h_use := Proofs.PortfolioThen.Table.forth t mem fine notDone
    simp_all only [not_false_eq_true]
  have h_use := call_mine_after r
  set_option tactic.hygienic false in cases h_case_32 : ex
  subst h_case_32
  simp_all only [not_false_eq_true]
  obtain ⟨left, right⟩ := h
  have fwd :
    l.marketId = w.marketId ∧ l.market = w.market ∧ l.side = w.side ∧ l.rawBasis = w.rawBasis :=
    PortfolioThen.Now.id right
  simp_all only
  obtain ⟨left_1, right_1⟩ := fwd
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  (grind [Proofs.PortfolioThen.Now.id])

theorem call_positions_stay_bwd_of (r : Call IxOp.refreshLeg)
    {L A : List Rec.Leg} (t : Proofs.PortfolioThen.Table r L A) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have mem' : l' ∈ r.mine' := by
    have h_use := call_mine_after r
    simp_all only
  have ex : ∃ l ∈ r.mine, ¬r.Broke l ∧ ¬r.Done l ∧ Proofs.PortfolioThen.Now r l l' :=
    by
    have h_use := Proofs.PortfolioThen.Table.back t mem'
    simp_all only
  have h_use := call_mine r
  set_option tactic.hygienic false in cases h_case_39 : ex
  subst h_case_39
  simp_all only
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  have fwd :
    w.marketId = l'.marketId ∧ w.market = l'.market ∧ w.side = l'.side ∧ w.rawBasis = l'.rawBasis :=
    PortfolioThen.Now.id right
  obtain ⟨left_3, right_1⟩ := fwd
  obtain ⟨left_4, right_1⟩ := right_1
  obtain ⟨left_5, right_1⟩ := right_1
  (grind [Proofs.PortfolioThen.Now.id])

theorem call_positions_stay_fwd (r : Call IxOp.refreshLeg) (happ : r.Happened) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ l ∈ sided r.c r.portfolio.key, ∃ l' ∈ positions r.after r.portfolio.key,
      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  set_option tactic.hygienic false in cases h_case_2 : table_pair r happ
  rename_i a
  have fwd :
    ∃ (l' : Rec.Leg),
      l' ∈ positions (Attempt.after r) r.portfolio.key ∧
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    call_positions_stay_fwd_of r none h l a
  simp_all only [Prod.exists]

theorem call_positions_stay_bwd (r : Call IxOp.refreshLeg) (happ : r.Happened) :
    ∀ l' ∈ positions r.after r.portfolio.key, ∃ l ∈ positions r.c r.portfolio.key,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  set_option tactic.hygienic false in cases h_case_6 : table_pair r happ
  rename_i a
  have fwd :
    ∃ (l : Rec.Leg),
      l ∈ positions r.c r.portfolio.key ∧
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    call_positions_stay_bwd_of r h l' a
  simp_all only [Prod.exists]

theorem call_result_eq {c : Chain} (r : Call IxOp.refreshLeg) (atC : r.c = c) (l : Rec.Leg) :
    r.result l = result c l := by
  subst atC
  simp_all only [Call.result, Call.m, result]

theorem settled_result_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    {l : Rec.Leg} (hl : l ∈ positions c p) : result c l = 0 := by
  by_cases h_case_14 : l.side = SIDE_FLAT
  ·
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, result, PortfolioText.resultOf, ↓reduceIte]
  · simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, result, PortfolioText.resultOf, ↓reduceIte,
      not_false_eq_true, Int.sub_self, Int.mul_zero, Int.zero_ediv]
    rfl

theorem settled_paysOwnLosses {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    PaysOwnLosses c p := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c p → result c x_0 = 0 :=
      settled_result_zero settled
    rename_i a
    have fwd : result c l = 0 := h_use a
    simp_all only
  simp_all only [PaysOwnLosses, shortBy, booked, Int.add_zero, Int.toNat_neg_natCast, Nat.zero_le,
    Nat.sub_eq_zero_of_le, implies_true, nat_sum_zero]

theorem settled_worthNow_eq {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    worthNow c p = money c p + ((positions c p).map (·.posPnl.toNat)).sum := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c p → result c x_0 = 0 :=
      settled_result_zero settled
    rename_i a
    have fwd : result c l = 0 := h_use a
    simp_all only
  have bk : ∀ l ∈ positions c p, booked c l = (l.posPnl.toNat : Int) :=
    by
    intro l
    intro _
    have h_use := z
    rename_i a
    have fwd : result c l = 0 := z l a
    simp_all only [implies_true, booked, Int.add_zero]
  have map_eq :
    (positions c p).map (booked c) = (positions c p).map (fun l => (l.posPnl.toNat : Int)) :=
    by
    have h_use := List.map_congr_left fun l hl => bk l hl
    simp_all only [List.map_inj_left, implies_true]
  have h_use :=
    Eq.trans (congrArg List.sum map_eq)
      (list_map_natCast_sum (fun l : Rec.Leg => l.posPnl.toNat) (positions c p))
  simp_all only [List.map_inj_left, implies_true, worthNow]

theorem paid_of_canPay {op : UInt8} (r : Call op) {l : Rec.Leg}
    (can : CanPay (r.m l)) (owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat)
    (gain_eq : r.gain l = l.posPnl.toNat) : r.paid l = r.gain l := by
  by_cases h_case_7 :
    (r.m l).status = STATUS_ACTIVE ∧
      (r.m l).totalPosPnl.toNat - l.posPnl.toNat + r.gain l ≤ Positions.funds (r.m l)
  ·
    simp_all only [Positions.CanPay, true_and, Nat.sub_add_cancel, and_true, Call.paid, and_self,
      ↓reduceIte]
  · simp_all only [Positions.CanPay, Nat.sub_add_cancel, and_self, not_true_eq_false]

theorem funds_after_paid {m m' : Rec.Market} {paid : Nat}
    (le : paid ≤ funds m)
    (hpool : m'.realizedPool.toNat = m.realizedPool.toNat - paid)
    (hins : m'.insurance.toNat + (paid - m.realizedPool.toNat) = m.insurance.toNat)
    (hfront : m'.insFronted.toNat = m.insFronted.toNat + (paid - m.realizedPool.toNat))
    (hbps : m'.maxFrontBps = m.maxFrontBps) :
    funds m' = funds m - paid := by
  have hsum : m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat :=
    by
    simp_all only [funds]
    (omega)
  simp_all only [funds]
  (omega)

theorem onlyMoneyMoved_status_bps {m m' : Rec.Market} (h : OnlyMoneyMoved m m') :
    m'.status = m.status ∧ m'.maxFrontBps = m.maxFrontBps := by
  (grind [OnlyMoneyMoved])

theorem refresh_paid_eq {op : UInt8} (r : Call op) (which : r.isRefresh ∨ r.isClose) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) (fine : ¬ r.Broke l)
    (can : CanPay (r.m l)) (settled : r.result l = 0) :
    r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 := by
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat :=
    by
    have h_use :=
      Proofs.PortfolioMoney.held happ.2 (Proofs.PortfolioThen.is_portfolio which happ) member
    obtain ⟨left, right⟩ := h_use
    exact left
  have gl : r.gain l = l.posPnl.toNat ∧ r.loss l = 0 :=
    by
    have h_use := gain_loss_of_result_zero r l settled
    simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, and_self]
  have paid_eq : r.paid l = r.gain l :=
    by
    have h_use := paid_of_canPay r can owed gl.1
    simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq]
  simp_all only [Call.Broke, Nat.not_lt, Nat.le_zero_eq, and_self]

theorem withPool_fields (m : Rec.Market) (p : Impl.Settle.Pool) :
    (Proofs.PortfolioMarkets.withPool m p).realizedPool = p.cash ∧
    (Proofs.PortfolioMarkets.withPool m p).insurance = p.insurance ∧
    (Proofs.PortfolioMarkets.withPool m p).insFronted = p.lent ∧
    (Proofs.PortfolioMarkets.withPool m p).totalPosPnl = p.owed := by
  simp_all only [PortfolioMarkets.withPool, and_self]

theorem at_pool (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    (Proofs.PortfolioMoney.at_ r l).pool =
      ⟨(r.m l).realizedPool, (r.m l).insurance, (r.m l).totalPosPnl, (r.m l).insFronted⟩ := by
  by_cases h_case_8 : l.side = SIDE_FLAT
  · by_cases h_case_9 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]
  · by_cases h_case_9 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]

theorem at_unpaid (r : Call IxOp.refreshLeg) (l : Rec.Leg) :
    (Proofs.PortfolioMoney.at_ r l).trader.unpaid = l.posPnl := by
  by_cases h_case_11 : l.side = SIDE_FLAT
  · by_cases h_case_12 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]
  · by_cases h_case_12 : l.side = SIDE_LONG;
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte];
    · simp_all only [PortfolioMoney.at_, PortfolioLegs.positionOf, ↓reduceIte]

theorem bookedTo_pool {q q' : Impl.Portfolio.Position} {paidIn lock : Nat}
    (b : Proofs.Portfolio.BookedTo q q' paidIn lock) :
    q'.pool.cash.toNat = q.pool.cash.toNat + (paidIn - min paidIn q.pool.lent.toNat) - Proofs.Portfolio.paidOf q ∧
    q'.pool.insurance.toNat + (Proofs.Portfolio.paidOf q - (q.pool.cash.toNat + (paidIn - min paidIn q.pool.lent.toNat))) =
      q.pool.insurance.toNat + min paidIn q.pool.lent.toNat ∧
    q'.pool.lent.toNat + min paidIn q.pool.lent.toNat =
      q.pool.lent.toNat + (Proofs.Portfolio.paidOf q - (q.pool.cash.toNat + (paidIn - min paidIn q.pool.lent.toNat))) ∧
    q'.pool.owed.toNat + q.trader.unpaid.toNat + Proofs.Portfolio.paidOf q =
      q.pool.owed.toNat + Proofs.Portfolio.gainOf q := by
  have h_use := b.flows.cash
  have h_use_1 := b.flows.insurance
  have h_use_2 := b.flows.lent
  have h_use_3 := b.owed
  simp_all only [Nat.add_left_cancel_iff, and_self]

theorem refresh_each_pool (r : Call IxOp.refreshLeg) (happ : r.Happened) {l : Rec.Leg} (member : l ∈ r.mine)
    (loss0 : r.loss l = 0) :
    (marketAt r.after l.market).realizedPool.toNat =
      (r.m l).realizedPool.toNat - Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) ∧
    (marketAt r.after l.market).insurance.toNat +
      (Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) - (r.m l).realizedPool.toNat) =
      (r.m l).insurance.toNat ∧
    (marketAt r.after l.market).insFronted.toNat =
      (r.m l).insFronted.toNat + (Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) - (r.m l).realizedPool.toNat) ∧
    (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat +
      Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) =
      (r.m l).totalPosPnl.toNat + Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) := by
  have ex :
    ∃ q : Impl.Portfolio.Position,
      marketAt r.after l.market = Proofs.PortfolioMarkets.withPool (r.m l) q.pool ∧
        Proofs.Portfolio.BookedTo (Proofs.PortfolioMoney.at_ r l) q (r.loss l)
          (r.kept l + min (r.lacks l) (r.spare - Call.sum r.lacks (r.older l))) :=
    by
    have h_use := (Proofs.PortfolioMoney.refresh_each happ).2 l member
    simp_all only
  set_option tactic.hygienic false in cases h_case_18 : ex
  subst h_case_18
  simp_all only
  obtain ⟨left, right⟩ := h
  have fwd :
    w.pool.cash.toNat =
        (PortfolioMoney.at_ r l).pool.cash.toNat +
            (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat) -
          Portfolio.paidOf (PortfolioMoney.at_ r l) ∧
      w.pool.insurance.toNat +
            (Portfolio.paidOf (PortfolioMoney.at_ r l) -
              ((PortfolioMoney.at_ r l).pool.cash.toNat +
                (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat))) =
          (PortfolioMoney.at_ r l).pool.insurance.toNat +
            min 0 (PortfolioMoney.at_ r l).pool.lent.toNat ∧
        w.pool.lent.toNat + min 0 (PortfolioMoney.at_ r l).pool.lent.toNat =
            (PortfolioMoney.at_ r l).pool.lent.toNat +
              (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                ((PortfolioMoney.at_ r l).pool.cash.toNat +
                  (0 - min 0 (PortfolioMoney.at_ r l).pool.lent.toNat))) ∧
          w.pool.owed.toNat + (PortfolioMoney.at_ r l).trader.unpaid.toNat +
              Portfolio.paidOf (PortfolioMoney.at_ r l) =
            (PortfolioMoney.at_ r l).pool.owed.toNat + Portfolio.gainOf (PortfolioMoney.at_ r l) :=
    bookedTo_pool right
  simp_all only [at_pool, Nat.zero_le, Nat.min_eq_left, Nat.sub_self, Nat.add_zero, at_unpaid]
  obtain ⟨left_1, right_1⟩ := fwd
  obtain ⟨left_2, right_1⟩ := right_1
  obtain ⟨left_3, right_1⟩ := right_1
  (grind [withPool_fields, at_pool, at_unpaid, bookedTo_pool])

theorem canPay_after_arith {m m' : Rec.Market} {paid pnl : Nat}
    (st : m'.status = m.status) (act : m.status = STATUS_ACTIVE)
    (f_eq : funds m' = funds m - paid) (le : m.totalPosPnl.toNat ≤ funds m)
    (owed_eq : m'.totalPosPnl.toNat + pnl + paid = m.totalPosPnl.toNat + pnl) :
    CanPay m' := by
  simp_all only [Positions.CanPay, true_and]
  (omega)

theorem refresh_canPay (r : Call IxOp.refreshLeg) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) (fine : ¬ r.Broke l)
    (can : CanPay (r.m l)) (settled : r.result l = 0) :
    r.paid l = r.gain l ∧ CanPay (marketAt r.after l.market) := by
  have pq :
    r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 :=
    by
    have h_use := refresh_paid_eq r (.inl rfl) happ member fine can settled
    simp_all only [and_self]
  have same_paid : Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) = r.paid l :=
    by
    have h_use :=
      (Proofs.PortfolioMoney.same r happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ)
          member).paid
    simp_all only
  have same_gain : Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) = r.gain l :=
    by
    have h_use := Proofs.PortfolioMoney.gain_eq r l
    simp_all only
  have pool_eq :
    (marketAt r.after l.market).realizedPool.toNat = (r.m l).realizedPool.toNat - r.paid l ∧
      (marketAt r.after l.market).insurance.toNat + (r.paid l - (r.m l).realizedPool.toNat) =
          (r.m l).insurance.toNat ∧
        (marketAt r.after l.market).insFronted.toNat =
            (r.m l).insFronted.toNat + (r.paid l - (r.m l).realizedPool.toNat) ∧
          (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + r.paid l =
            (r.m l).totalPosPnl.toNat + r.gain l :=
    by
    have h_use := refresh_each_pool r happ member pq.2.2.1
    simp_all only [Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_self]
  have st_bps :
    (marketAt r.after l.market).status = (r.m l).status ∧
      (marketAt r.after l.market).maxFrontBps = (r.m l).maxFrontBps :=
    by
    have h_use :=
      onlyMoneyMoved_status_bps (Proofs.PortfolioMoney.onlyMoneyMoves (.inl rfl) happ member fine)
    simp_all only [Nat.add_right_cancel_iff, and_self]
  have owed : l.posPnl.toNat ≤ (r.m l).totalPosPnl.toNat :=
    by
    have h_use :=
      (Proofs.PortfolioMoney.held happ.2 (Proofs.PortfolioThen.is_portfolio (.inl rfl) happ)
          member).1
    simp_all only [Call.m, Nat.add_right_cancel_iff]
  have paid_le_f : r.paid l ≤ Positions.funds (r.m l) :=
    by
    have h_use := Nat.le_trans (Nat.le_of_eq pq.1) (Nat.le_trans owed can.2)
    simp_all only [Nat.add_right_cancel_iff]
  have f_eq : Positions.funds (marketAt r.after l.market) = Positions.funds (r.m l) - r.paid l :=
    by
    have h_use := funds_after_paid paid_le_f pool_eq.1 pool_eq.2.1 pool_eq.2.2.1 st_bps.2
    simp_all only [Nat.add_right_cancel_iff]
  have owed_eq :
    (marketAt r.after l.market).totalPosPnl.toNat + l.posPnl.toNat + r.paid l =
      (r.m l).totalPosPnl.toNat + l.posPnl.toNat :=
    by
    have h_use := pool_eq.2.2.2
    have h_use_1 := pq.2.1
    simp_all only [true_and, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff]
  have h_use := canPay_after_arith st_bps.1 can.1 f_eq can.2 owed_eq
  simp_all only [Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, and_self]

theorem refreshCall_holder {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p) :
    Exit.Holder (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key vault (refreshCall h).portfolio.key := by
  have fwd : (refreshCall h).c = c := refreshCall_c h
  have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
  have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
  have fwd_3 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, refreshCall_portfolio]

theorem call_posPnl_zero (r : Call IxOp.refreshLeg) (happ : r.Happened)
    (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    (settled : ∀ l ∈ sided r.c r.portfolio.key, l.entryK = index (marketAt r.c l.market) l.side)
    (can : ∀ l ∈ r.mine, CanPay (r.m l)) :
    ∀ l' ∈ positions r.after r.portfolio.key, l'.posPnl = 0 := by
  intro l'
  intro _
  have rz : ∀ l ∈ r.mine, r.result l = 0 := by
    intro l
    intro _
    rename_i a_1
    have fwd : Positions.CanPay (r.m l) := can l a_1
    have fwd_1 : ¬r.Broke l := none l a_1
    have fwd_2 : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
    simp_all only [call_mine, not_false_eq_true, PortfolioText.GainsPaidOrKept, Call.isRefresh,
      call_mine_after, call_result_eq]
    have fwd_3 : result r.c l = 0 := settled_result_zero settled a_1
    simp_all only
  have pq :
    ∀ l ∈ r.mine,
      r.paid l = l.posPnl.toNat ∧ r.gain l = l.posPnl.toNat ∧ r.loss l = 0 ∧ r.missing l = 0 :=
    by
    intro l
    intro _
    rename_i a_1
    have fwd : Positions.CanPay (r.m l) := can l a_1
    have fwd_1 : ¬r.Broke l := none l a_1
    have fwd_2 : r.result l = 0 := rz l a_1
    have fwd_3 : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
    simp_all only [not_false_eq_true, PortfolioText.GainsPaidOrKept, Call.isRefresh,
      call_mine_after]
    (grind [refresh_paid_eq, PortfolioText.GainsPaidOrKept, Call.isRefresh,
        Proofs.PortfolioThen.gainsPaidOrKept, call_mine_after, UInt64.toNat_inj])
  have fwd : PortfolioText.GainsPaidOrKept := @PortfolioThen.gainsPaidOrKept
  simp_all only [PortfolioText.GainsPaidOrKept, Call.isRefresh, call_mine_after]
  (grind [PortfolioText.GainsPaidOrKept, Call.isRefresh, Proofs.PortfolioThen.gainsPaidOrKept,
      call_mine_after, UInt64.toNat_inj])

theorem call_acct_not_in_keys {vault : Pubkey} (r : Call IxOp.refreshLeg)
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) {k : Pubkey} (mk : MarketOf r.c r.pid r.dex.key k)
    (hk : k ∉ Exit.keysOf r.c r.portfolio.key) :
    r.after.acctOrEmpty k = r.c.acctOrEmpty k := by
  have notP : k ≠ r.portfolio.key := by
    have h_use := h.is
    have fwd : k ≠ r.portfolio.key := market_ne_portfolio mk h_use
    simp_all only [ne_eq, not_false_eq_true]
  have only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have fwd : PortfolioText.OnlyTheseAccounts := @PortfolioRan.onlyTheseAccounts
    simp_all only [ne_eq, PortfolioText.OnlyTheseAccounts, Call.isRefresh]
    (grind [PortfolioText.OnlyTheseAccounts, Call.isRefresh, Proofs.PortfolioRan.onlyTheseAccounts])
  have h_use := r.after_of_onlyChanges
  have h_use_1 := atKeys
  simp_all only [ne_eq, forall_const]
  (grind [])

theorem call_canPay_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l)
    (settled : ∀ l ∈ sided r.c r.portfolio.key, l.entryK = index (marketAt r.c l.market) l.side) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → CanPay (marketAt r.c k) → CanPay (marketAt r.after k) := by
  intro k
  intro _
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [call_mine, marketAt, Call.Happened, and_self]
  have rz : ∀ l ∈ r.mine, r.result l = 0 := by
    intro l
    intro _
    rename_i a_2
    have fwd : ¬r.Broke l := none l a_2
    simp_all only [call_mine, marketAt, not_false_eq_true, call_result_eq]
    (grind [call_result_eq, settled_result_zero, call_mine, Call.m, marketAt, refresh_canPay,
        call_acct_not_in_keys])
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    simp_all only [call_mine, marketAt]
    (grind [Call.m, marketAt, refresh_canPay, call_mine, call_acct_not_in_keys])
  set_option tactic.hygienic false in cases h_case_33 : ex
  · subst h_case_33
    simp_all only [call_mine, marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    (with_reducible
        refine
          ((by simpa [Call.m, marketAt] using @refresh_canPay :
                ∀ (r : PortfolioText.Call IxOp.refreshLeg),
                  r.Happened →
                    ∀ {l : Rec.Leg},
                      l ∈ r.mine →
                        ¬r.Broke l →
                          Positions.CanPay (Rec.Market.readBytes (r.c.acctOrEmpty l.market).data) →
                            r.result l = 0 →
                              r.paid l = r.gain l ∧
                                Positions.CanPay
                                  (Rec.Market.readBytes
                                    ((Attempt.after r).acctOrEmpty l.market).data))
              _ ?_ ?_ ?_ ?_ ?_).2)
    · simp_all only
    · simp_all only [call_mine]
    · simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only
  · rename_i a a_1
    subst h_case_33
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [call_mine, marketAt]

theorem refreshCall_stay_bwd {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (happ : (refreshCall h).Happened) :
    ∀ l' ∈ positions (refreshCall h).after p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have p_eq : (refreshCall h).portfolio.key = p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use := call_positions_stay_bwd (refreshCall h) happ
  simp_all only

theorem call_status_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → (marketAt r.after k).status = (marketAt r.c k).status := by
  intro k
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    (grind [call_onlyMoneyMoved_of_mem, onlyMoneyMoved_status_bps, call_acct_not_in_keys, marketAt])
  set_option tactic.hygienic false in cases h_case_7 : ex
  · subst h_case_7
    simp_all only [marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
      call_onlyMoneyMoved_of_mem r happ none left
    have fwd_1 :
      (marketAt (Attempt.after r) w.market).status = (marketAt r.c w.market).status ∧
        (marketAt (Attempt.after r) w.market).maxFrontBps = (marketAt r.c w.market).maxFrontBps :=
      onlyMoneyMoved_status_bps fwd
    simp_all only [marketAt]
  · rename_i a
    subst h_case_7
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [marketAt]

theorem refreshCall_status {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status := by
  intro k
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_status_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none
  have fwd :
    (marketAt (Attempt.after (refreshCall h)) k).status = (marketAt (refreshCall h).c k).status :=
    h_use k mk
  simp_all only

theorem refreshCall_index {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s := by
  intro k
  intro _
  intro s
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_index_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none
  have fwd :
    index (marketAt (Attempt.after (refreshCall h)) k) s = index (marketAt (refreshCall h).c k) s :=
    h_use k mk s
  simp_all only

theorem refreshCall_canPay {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) := by
  intro k
  intro _
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have canK : CanPay (marketAt (refreshCall h).c k) :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have set :
    ∀ l ∈ sided (refreshCall h).c (refreshCall h).portfolio.key,
      l.entryK = index (marketAt (refreshCall h).c l.market) l.side :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_canPay_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok none set
  have fwd : Positions.CanPay (marketAt (Attempt.after (refreshCall h)) k) := h_use k mk canK
  simp_all only

theorem settled_result_sum_zero {c : Chain} {p : Pubkey}
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) :
    ((positions c p).map (result c)).sum = 0 := by
  have z : ∀ l ∈ positions c p, result c l = 0 :=
    by
    intro l
    intro _
    rename_i a
    have fwd : result c l = 0 := settled_result_zero settled a
    simp_all only
  have h_use := Lent.sum_zero (result c) (positions c p)
  have fwd : (List.map (result c) (positions c p)).sum = 0 := h_use z
  simp_all only [implies_true, imp_self]

theorem refreshCall_worth {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    (money (refreshCall h).after p : Int) + ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum := by
  have sane_r : Sane (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have cw :
    (money (refreshCall h).after (refreshCall h).portfolio.key : Int) +
        ((positions (refreshCall h).after (refreshCall h).portfolio.key).map (·.posPnl.toNat)).sum =
      money (refreshCall h).c (refreshCall h).portfolio.key +
          ((positions (refreshCall h).c (refreshCall h).portfolio.key).map (·.posPnl.toNat)).sum +
        ((positions (refreshCall h).c (refreshCall h).portfolio.key).map
            (refreshCall h).result).sum :=
    by
    have fwd :
      HAdd.hAdd (α := Int) ↑(money (Attempt.after (refreshCall h)) (refreshCall h).portfolio.key)
          ↑(List.sum
              (List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                (positions (Attempt.after (refreshCall h)) (refreshCall h).portfolio.key))) =
        HAdd.hAdd (α := Int) ↑(money (refreshCall h).c (refreshCall h).portfolio.key)
            ↑(List.sum
                (List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                  (positions (refreshCall h).c (refreshCall h).portfolio.key))) +
          (List.map (refreshCall h).result
              (positions (refreshCall h).c (refreshCall h).portfolio.key)).sum :=
      call_worth (refreshCall h) sane_r ok none
    simp_all only [not_false_eq_true, implies_true, call_worth]
  have p_eq : (refreshCall h).portfolio.key = p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_portfolio]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  exact cw

theorem refreshCall_step {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) :
    ∀ m c'', Unsigned pid (refreshCall h).after m c'' → Unsigned pid c (m + 1) c'' := by
  intro m
  intro c''
  intro _
  have sg_eq : (refreshCall h).sg = [] := by simp_all only [refreshCall, Exit.Holder.call]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have pid_eq : (refreshCall h).pid = pid :=
    by
    have fwd : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_pid]
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain},
      Unsigned (refreshCall h).pid (Attempt.after (refreshCall h)) x_0 x_1 →
        Unsigned (refreshCall h).pid (refreshCall h).c (x_0 + 1) x_1 :=
    Exit.of_call Percolator.Core.itself (refreshCall h) sg_eq ok
  simp_all only

theorem refresh_one {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (pays : PaysOwnLosses c p) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧ UpToDate c' p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      (money c' p : Int) + ((positions c' p).map (·.posPnl.toNat)).sum =
        money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum := by
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have owes :
    ∀ k,
      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes (refreshCall h).after pid dex k :=
    by
    intro k
    intro _
    intro _
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_pid]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [Call.isRefresh, Lent.portfolio_owes, refreshCall_c, refreshCall_pid, refreshCall_step])
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [not_false_eq_true, implies_true, refreshCall_index]
  have st :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    simp_all only [not_false_eq_true, implies_true, refreshCall_status]
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  have worth :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

theorem refresh_settled {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (can : ∀ l ∈ positions c p, CanPay (marketAt c l.market)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ UpToDate c' p ∧
      (∀ l' ∈ positions c' p, l'.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c' k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have pays : PaysOwnLosses c p :=
    by
    have fwd : PaysOwnLosses c p := settled_paysOwnLosses settled
    simp_all only
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have zero : ∀ l' ∈ positions (refreshCall h).after p, l'.posPnl = 0 :=
    by
    intro l'
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [call_mine, refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_posPnl_zero, call_mine, Call.m, refreshCall_c, refreshCall_portfolio,
        refreshCall_step])
  have w :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have z1 : ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum = 0 := by
    simp_all only [UInt64.toNat_zero, implies_true, nat_sum_zero, Int.cast_ofNat_Int, Int.add_zero]
  have z2 : ((positions c p).map (result c)).sum = 0 :=
    by
    have fwd : (List.map (result c) (positions c p)).sum = 0 := settled_result_sum_zero settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_result_sum_zero]
  have moneyEq : (money (refreshCall h).after p : Int) = worthNow c p :=
    by
    have fwd :
      worthNow c p =
        HAdd.hAdd (α := Int) ↑(money c p)
          ↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c p))) :=
      settled_worthNow_eq settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_worthNow_eq]
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, not_false_eq_true, implies_true,
      refreshCall_index]
  have canPres :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    intro _
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [refreshCall_canPay, refreshCall_step])
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    rename_i a
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    have fwd_1 : (refreshCall h).c = c := refreshCall_c h
    have fwd_2 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, refreshCall_c, refreshCall_portfolio]
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

theorem shortBy_eq_of_index {c c' : Chain} {l : Rec.Leg}
    (idx : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    shortBy c' l = shortBy c l := by
  by_cases h_case_55 :
    (l.rawBasis.toNat : Int) * ((index (marketAt c l.market) l.side).toNat - l.entryK.toNat) /
        (POS_SCALE.toNat * K_SCALE.toNat) ≤
      0
  · simp_all only [shortBy, booked, result, PortfolioText.resultOf]
    (grind [shortBy, booked, result, PortfolioText.resultOf])
  · simp_all only [Int.not_le, shortBy, booked, result, PortfolioText.resultOf]
    (omega)

theorem positions_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : positions c' q = positions c q := by
  simp_all only [positions, ne_eq, decide_not]

theorem portfolioAt_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : portfolioAt c' q = portfolioAt c q := by
  simp_all only [portfolioAt]

theorem sided_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : sided c' q = sided c q := by
  have fwd : positions c' q = positions c q := positions_eq_of_acct h
  simp_all only [sided, ne_eq, decide_not]

theorem sane_leg_market {c : Chain} {pid dex q : Pubkey} (sane : Sane c pid dex)
    (isQ : PortfolioOf c pid dex q) {l : Rec.Leg} (hl : l ∈ positions c q) :
    MarketOf c pid dex l.market := by
  have h_use := sane.2.1
  have fwd :
    SumsExact (c.acctOrEmpty q).data ∧
      (∀ (j : Nat),
          j < 8 →
            (positionIn (c.acctOrEmpty q).data j).active = 0 →
              positionIn (c.acctOrEmpty q).data j = noPosition) ∧
        List.Nodup (α := UInt64) (List.map (fun (x : Rec.Leg) => x.marketId) (positions c q)) ∧
          ∀ (l : Rec.Leg),
            l ∈ positions c q →
              MarketOf c pid dex l.market ∧
                l.marketId = (marketAt c l.market).marketId ∧
                  (l.side ≠ SIDE_FLAT ∨ 0 < l.posPnl) ∧
                    (l.side = SIDE_FLAT ∨ l.side = SIDE_LONG ∨ l.side = SIDE_SHORT) ∧
                      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
                        (l.side ≠ SIDE_FLAT → (marketAt c l.market).status ≠ STATUS_RESOLVED) ∧
                          l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57 :=
    h_use q isQ
  simp_all only [ne_eq, Nat.reducePow, true_and]

theorem move_keeps_paysOwnLosses {c c' : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (ne : q ≠ p)
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (pays : PaysOwnLosses c q) : PaysOwnLosses c' q := by
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, PaysOwnLosses, not_false_eq_true]
  have pos_eq : positions c' q = positions c q :=
    by
    have fwd : positions c' q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq, PaysOwnLosses]
  have port_eq : portfolioAt c' q = portfolioAt c q :=
    by
    have fwd : portfolioAt c' q = portfolioAt c q := portfolioAt_eq_of_acct same_acct
    simp_all only [ne_eq, PaysOwnLosses]
  have idx_all :
    ∀ l ∈ positions c q, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isQ a
    simp_all only [ne_eq, implies_true, PaysOwnLosses]
  have sb_eq : ∀ l ∈ positions c q, shortBy c' l = shortBy c l :=
    by
    intro l
    intro _
    rename_i a
    have fwd : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
      idx_all l a
    have fwd_1 :
      Eq (α := List UInt64)
        (List.map (fun (a : Rec.Leg) => index (marketAt c' a.market) a.side) (positions c q))
        (List.map (fun (a : Rec.Leg) => index (marketAt c a.market) a.side) (positions c q)) :=
      List.map_congr_left idx_all
    have fwd_2 : shortBy c' l = shortBy c l := shortBy_eq_of_index fwd
    simp_all only [ne_eq, PaysOwnLosses, List.map_congr_left]
  have fwd :
    Eq (α := List UInt64)
      (List.map (fun (a : Rec.Leg) => index (marketAt c' a.market) a.side) (positions c q))
      (List.map (fun (a : Rec.Leg) => index (marketAt c a.market) a.side) (positions c q)) :=
    List.map_congr_left idx_all
  have fwd_1 : List.map (shortBy c') (positions c q) = List.map (shortBy c) (positions c q) :=
    List.map_congr_left sb_eq
  simp_all only [ne_eq, PaysOwnLosses, List.map_congr_left]

theorem move_keeps_settled {c c' : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (ne : q ≠ p)
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (set : ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side := by
  intro l
  intro _
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have sided_eq : sided c' q = sided c q :=
    by
    have fwd : sided c' q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq]
  have pos_l : ∀ l ∈ sided c q, l ∈ positions c q :=
    by
    intro l
    intro _
    rename_i a_1
    have fwd : l.entryK = index (marketAt c l.market) l.side := set l a_1
    simp_all only [ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, not_false_eq_true]
  have idx_all :
    ∀ l ∈ positions c q, index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a_1
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isQ a_1
    simp_all only [ne_eq, implies_true]
  simp_all only [ne_eq]

theorem move_lossesFit_eq {c' : Chain} {p k : Pubkey}
    (legs : Exit.Legs c' p) {l : Rec.Leg} (hl : l ∈ sided c' p) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have mem : l ∈ positions c' p ∧ l.side ≠ SIDE_FLAT :=
    by
    subst hlm
    simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_false_eq_true, and_self]
  subst hlm
  simp_all only [Exit.Legs, ne_eq, not_false_eq_true, Int.sub_self, Int.mul_zero, Int.zero_ediv,
    Int.neg_le_zero_iff, Int.natCast_nonneg]

theorem move_lossesFit_ne {c c' : Chain} {pid dex p k q : Pubkey}
    (mv : Exit.Move c c' pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k) (fit : LossesFit c pid dex k)
    (ne : q ≠ p) (isQ' : PortfolioOf c' pid dex q) {l : Rec.Leg} (hl : l ∈ sided c' q) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv.portfolio
    subst hlm
    simp_all only [ne_eq, LossesFit]
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    subst hlm
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, LossesFit, not_false_eq_true]
  have sided_eq : sided c' q = sided c q := by
    subst hlm
    have fwd : sided c' q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq, LossesFit]
  subst hlm
  simp_all only [ne_eq, LossesFit, ge_iff_le]
  (grind [LossesFit])

theorem move_keeps_lossesFit_at {c c' : Chain} {pid dex p k q : Pubkey}
    (sane : Sane c pid dex)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k)
    (fit : LossesFit c pid dex k) (isQ' : PortfolioOf c' pid dex q)
    (l : Rec.Leg) (hl : l ∈ sided c' q) (hlm : l.market = k) :
    -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat) := by
  have h_use :
    ∀ {x_0 : Rec.Leg} {x_1 : Pubkey},
      x_0 ∈ sided c' p →
        x_0.market = x_1 →
          -(↑Impl.Settle.most.toNat : Int) ≤
            (↑x_0.rawBasis.toNat : Int) *
                ((↑(index (marketAt c' x_1) x_0.side).toNat : Int) - (↑x_0.entryK.toNat : Int)) /
              ((↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int)) :=
    move_lossesFit_eq legs
  have h_use_1 :
    ∀ {x_0 : Pubkey},
      x_0 ≠ p →
        PortfolioOf c' pid dex x_0 →
          ∀ {l : Rec.Leg},
            l ∈ sided c' x_0 →
              l.market = k →
                -(↑Impl.Settle.most.toNat : Int) ≤
                  (↑l.rawBasis.toNat : Int) *
                      ((↑(index (marketAt c' k) l.side).toNat : Int) - (↑l.entryK.toNat : Int)) /
                    ((↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int)) :=
    move_lossesFit_ne mv idx mk fit
  by_cases h_case_2 : q = p
  · subst hlm h_case_2
    simp_all only [forall_apply_eq_imp_iff, ne_eq, ge_iff_le]
    (grind [])
  · subst hlm
    simp_all only [forall_apply_eq_imp_iff, ne_eq, ge_iff_le]
    (grind [])

theorem move_keeps_lossesFit {c c' : Chain} {pid dex p k : Pubkey}
    (sane : Sane c pid dex)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (mk : MarketOf c pid dex k)
    (fit : LossesFit c pid dex k) : LossesFit c' pid dex k := by
  intro p
  intro _
  intro l
  intro _
  intro _
  have res :
    ∀ q,
      PortfolioOf c' pid dex q →
        ∀ l ∈ sided c' q,
          l.market = k →
            -(Impl.Settle.most.toNat : Int) ≤
              (l.rawBasis.toNat : Int) * ((index (marketAt c' k) l.side).toNat - l.entryK.toNat) /
                (POS_SCALE.toNat * K_SCALE.toNat) :=
    by
    intro q
    intro _
    intro l
    intro _
    intro _
    rename_i l_1 a_1 a_2 a_3 a_4 a_5
    subst a_2
    have fwd :
      -↑Impl.Settle.most.toNat ≤
        ↑l.rawBasis.toNat *
            HSub.hSub (α := Int) ↑(index (marketAt c' l_1.market) l.side).toNat ↑l.entryK.toNat /
          HMul.hMul (α := Int) ↑POS_SCALE.toNat ↑K_SCALE.toNat :=
      move_keeps_lossesFit_at sane mv legs idx mk fit a_3 l a_4 a_5
    simp_all only [LossesFit]
  rename_i a_2
  subst a_2
  simp_all only [LossesFit, ge_iff_le]
  (grind [LossesFit])

theorem move_leg_market_ne {c c' : Chain} {pid dex p q : Pubkey}
    (mv : Exit.Move c c' pid dex p) (ne : q ≠ p)
    (isQ' : PortfolioOf c' pid dex q) {l' : Rec.Leg} (hl' : l' ∈ positions c' q) :
    ∃ l ∈ positions c q, l.market = l'.market := by
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv.portfolio
    simp_all only [ne_eq]
  have same_acct : c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv.others
    have fwd : c'.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have pos_eq : positions c' q = positions c q :=
    by
    have fwd : positions c' q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq]
  simp_all only [ne_eq]
  (grind [])

theorem move_leg_market_of {c c' : Chain} {pid dex p q : Pubkey}
    (mv : Exit.Move c c' pid dex p)
    (stay2 : ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market)
    (isQ' : PortfolioOf c' pid dex q) {l' : Rec.Leg} (hl' : l' ∈ positions c' q) :
    ∃ l ∈ positions c q, l.market = l'.market := by
  have eq_h : q = p → ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro _
    have h_use := stay2
    rename_i a
    subst a
    simp_all only [implies_true]
  have ne_h : q ≠ p → ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ≠ p →
          PortfolioOf c' pid dex x_0 →
            ∀ {l' : Rec.Leg},
              l' ∈ positions c' x_0 → ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market :=
      move_leg_market_ne mv
    rename_i a
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market :=
      (fun {x_0 : Pubkey} =>
          (h_use :
            x_0 ≠ p →
              PortfolioOf c' pid dex x_0 →
                ∀ {l' : Rec.Leg},
                  l' ∈ positions c' x_0 →
                    ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market))
        a isQ' hl'
    simp_all only [ne_eq, not_true_eq_false, implies_true, not_false_eq_true]
  by_cases h_case_10 : q = p
  · subst h_case_10
    simp_all only [imp_self, ne_eq, not_true_eq_false, implies_true]
  · have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ne_h h_case_10
    simp_all only [ne_eq, not_true_eq_false, implies_true, not_false_eq_true, imp_self]

theorem move_keeps_active_fit_owes {c c' : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    (mv : Exit.Move c c' pid dex p) (legs : Exit.Legs c' p)
    (owes : ∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s)
    (st : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status)
    (stay2 : ∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.market = l'.market)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∀ q, PortfolioOf c' pid dex q → ∀ l' ∈ positions c' q,
      (marketAt c' l'.market).status = STATUS_ACTIVE ∧ LossesFit c' pid dex l'.market ∧ Lent.Owes c' pid dex l'.market := by
  intro q
  intro _
  intro l'
  intro _
  have old_is : ∀ q, PortfolioOf c' pid dex q → PortfolioOf c pid dex q :=
    by
    intro q
    intro _
    have h_use := mv.portfolio
    simp_all only
  have ex_old :
    ∀ q,
      PortfolioOf c' pid dex q → ∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro q
    intro _
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c' pid dex x_0 →
          ∀ {l' : Rec.Leg},
            l' ∈ positions c' x_0 → ∃ (l : Rec.Leg), l ∈ positions c x_0 ∧ l.market = l'.market :=
      move_leg_market_of mv stay2
    rename_i q_1 a l'_1 a_1 a_2 a_3
    have fwd : PortfolioOf c pid dex q_1 := old_is q_1 a
    have fwd_1 : PortfolioOf c pid dex q := old_is q a_2
    have fwd_2 : ∃ (l : Rec.Leg), l ∈ positions c q_1 ∧ l.market = l'_1.market := h_use a a_1
    have fwd_3 : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := h_use a_2 a_3
    simp_all only
  rename_i a a_1
  have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ex_old q a l' a_1
  have fwd_1 : PortfolioOf c pid dex q := old_is q a
  simp_all only
  (grind [sane_leg_market, move_keeps_lossesFit])

structure RoundOneOut (c c' : Chain) (pid dex vault : Pubkey) (todo : List Pubkey) : Prop where
  ready : Exit.Ready c' pid dex vault
  there : DexOf c' pid dex
  lives : (c'.acctOrEmpty dex).lamports ≠ 0
  numbers : Exit.Numbers c' pid dex
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s
  status : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status
  all : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ positions c' q,
    (marketAt c' l.market).status = STATUS_ACTIVE ∧ LossesFit c' pid dex l.market ∧ Lent.Owes c' pid dex l.market
  settled : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side
  stayFwd : ∀ p ∈ todo, ∀ l ∈ sided c p, ∃ l' ∈ positions c' p,
    l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis
  stayBwd : ∀ p ∈ todo, ∀ l' ∈ positions c' p, ∃ l ∈ positions c p,
    l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis
  untouched : ∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q

theorem roundOneOut_refl {c : Chain} {pid dex vault : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    RoundOneOut c c pid dex vault [] := by
  simp_all only [ne_eq]
  (grind [RoundOneOut.mk])

theorem roundOneOut_cons_fwd {c c1 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    ∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  intro l
  intro _
  have eq_h :
    q = p →
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro _
    intro l
    intro _
    have isP1 : PortfolioOf c1 pid dex p :=
      by
      have h_use := mv1.portfolio
      rename_i a_1 a_2
      subst a_1
      simp_all only [List.mem_cons, or_false]
    have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
      by
      have h_use := out.untouched
      rename_i a_1 a_2
      subst a_1
      have fwd : c'.acctOrEmpty q = c1.acctOrEmpty q := h_use q notMem isP1
      simp_all only [List.mem_cons, or_false, not_false_eq_true]
    have pos_eq : positions c' p = positions c1 p :=
      by
      rename_i a_1 a_2
      subst a_1
      have fwd : positions c' q = positions c1 q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_false]
    have h_use := fwd1
    rename_i a_1 a_2
    subst a_1
    simp_all only [implies_true, List.mem_cons, or_false]
  have ne_h :
    q ≠ p →
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro _
    intro l
    intro _
    have inRest : q ∈ rest := by simp_all only [List.mem_cons, false_or, false_implies, ne_eq]
    have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
      by
      have h_use := mv1.others
      have h_use_1 := restAre
      rename_i a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q a_1 fwd
      simp_all only [implies_true, List.mem_cons, or_true, false_implies, ne_eq, not_false_eq_true]
    have sided_eq : sided c1 q = sided c q :=
      by
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : sided c1 q = sided c q := sided_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
    have h_use := out.stayFwd
    have fwd : PortfolioOf c pid dex q := restAre q inRest
    simp_all only [List.mem_cons, or_true, implies_true, ne_eq]
  by_cases h_case_51 : q = p
  · subst h_case_51
    simp_all only [List.mem_cons, or_false, forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c' q ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      ne_h h_case_51 l a
    simp_all only [List.mem_cons, false_or, ne_eq, not_true_eq_false, implies_true,
      not_false_eq_true, forall_const]

theorem roundOneOut_cons_bwd {c c1 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    ∀ l' ∈ positions c' q, ∃ l ∈ positions c q,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis := by
  intro l'
  intro _
  have eq_h :
    q = p →
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro _
    intro l'
    intro _
    have isP1 : PortfolioOf c1 pid dex p :=
      by
      have h_use := mv1.portfolio
      rename_i a_1 a_2
      subst a_1
      simp_all only [List.mem_cons, or_false]
    have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
      by
      have h_use := out.untouched
      rename_i a_1 a_2
      subst a_1
      have fwd : c'.acctOrEmpty q = c1.acctOrEmpty q := h_use q notMem isP1
      simp_all only [List.mem_cons, or_false, not_false_eq_true]
    have pos_eq : positions c' p = positions c1 p :=
      by
      rename_i a_1 a_2
      subst a_1
      have fwd : positions c' q = positions c1 q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_false]
    have h_use := bwd1
    rename_i a_1 a_2
    subst a_1
    simp_all only [implies_true, List.mem_cons, or_false]
  have ne_h :
    q ≠ p →
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro _
    intro l'
    intro _
    have inRest : q ∈ rest := by simp_all only [List.mem_cons, false_or, false_implies, ne_eq]
    have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
      by
      have h_use := mv1.others
      have h_use_1 := restAre
      rename_i a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q a_1 fwd
      simp_all only [implies_true, List.mem_cons, or_true, false_implies, ne_eq, not_false_eq_true]
    have pos_eq : positions c1 q = positions c q :=
      by
      have fwd : PortfolioOf c pid dex q := restAre q inRest
      have fwd_1 : positions c1 q = positions c q := positions_eq_of_acct same_acct
      simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
    have h_use := out.stayBwd
    rename_i l'_1 a a_1 a_2
    have fwd : PortfolioOf c pid dex q := restAre q inRest
    have fwd_1 :
      ∃ (l : Rec.Leg),
        l ∈ positions c1 q ∧
          l.marketId = l'_1.marketId ∧
            l.market = l'_1.market ∧ l.side = l'_1.side ∧ l.rawBasis = l'_1.rawBasis :=
      h_use q inRest l'_1 a
    have fwd_2 :
      ∃ (l : Rec.Leg),
        l ∈ positions c1 q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use q inRest l' a_2
    simp_all only [List.mem_cons, or_true, false_implies, ne_eq]
  by_cases h_case_70 : q = p
  · subst h_case_70
    simp_all only [List.mem_cons, or_false, forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      ne_h h_case_70 l' a
    simp_all only [List.mem_cons, false_or, ne_eq, not_true_eq_false, implies_true,
      not_false_eq_true, forall_const]

theorem roundOneOut_cons {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundOneOut c1 c' pid dex vault rest) :
    RoundOneOut c c' pid dex vault (p :: rest) := by
  have pf : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := out.portfolios
    have h_use_1 := mv1.portfolio
    simp_all only
  have mk : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k :=
    by
    intro k
    have h_use := out.markets
    have h_use_1 := mv1.market
    have h_use_2 := mv1.back
    simp_all only
    (grind [])
  have idxs : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    have h_use := out.idx
    have h_use_1 := mv1.market
    rename_i a
    have fwd : index (marketAt c1 k) s = index (marketAt c k) s := idx1 k a s
    have fwd_1 : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    have fwd_2 : MarketOf c1 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c1 k) := h_use_1 k a
    simp_all only [and_self]
  have sts : ∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    have h_use := out.status
    have h_use_1 := mv1.market
    rename_i a
    have fwd : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    have fwd_1 : MarketOf c1 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c1 k) := h_use_1 k a
    simp_all only [and_self]
  have fwdAll :
    ∀ q ∈ p :: rest,
      ∀ l ∈ sided c q,
        ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          ∀ (l : Rec.Leg),
            l ∈ sided c x_0 →
              ∃ (l' : Rec.Leg),
                l' ∈ positions c' x_0 ∧
                  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      roundOneOut_cons_fwd notMem isP restAre mv1 fwd1 out
    rename_i a a_1
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c' q ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      h_use a l a_1
    simp_all only [List.mem_cons, forall_eq_or_imp]
  have bwdAll :
    ∀ q ∈ p :: rest,
      ∀ l' ∈ positions c' q,
        ∃ l ∈ positions c q,
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro q
    intro _
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          ∀ (l' : Rec.Leg),
            l' ∈ positions c' x_0 →
              ∃ (l : Rec.Leg),
                l ∈ positions c x_0 ∧
                  l.marketId = l'.marketId ∧
                    l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundOneOut_cons_bwd notMem isP restAre mv1 bwd1 out
    rename_i a a_1
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c q ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use a l' a_1
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp]
  have unt : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := out.untouched
    have h_use_1 := mv1.portfolio
    have h_use_2 := mv1.others
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, ne_eq, not_false_eq_true]
  have h_use :=
    RoundOneOut.mk out.ready out.there out.lives out.numbers pf mk idxs sts out.all out.settled
      fwdAll bwdAll unt
  simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, and_imp]

theorem round_one_step_settled {c c1 : Chain} {pid dex p q : Pubkey} {rest : List Pubkey}
    (sane : Sane c pid dex) (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (settledOut : ∀ r, PortfolioOf c pid dex r → r ∉ p :: rest →
      ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (isQ1 : PortfolioOf c1 pid dex q) (notRest : q ∉ rest) :
    ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side := by
  intro l
  intro _
  have eq_h : q = p → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    rename_i a_1 a_2
    subst a_1
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Exit.Legs, List.mem_cons, not_or, and_imp, not_false_eq_true]
  have ne_h : q ≠ p → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    have isQ : PortfolioOf c pid dex q :=
      by
      have h_use := mv1.portfolio
      simp_all only [List.mem_cons, not_or, and_imp, false_implies, ne_eq]
    simp_all only [List.mem_cons, not_or, and_imp, false_implies, ne_eq]
    (grind [move_keeps_settled, List.mem_cons])
  by_cases h_case_93 : q = p
  · subst h_case_93
    simp_all only [List.mem_cons, not_or, and_imp, forall_const, ne_eq, not_true_eq_false,
      implies_true]
  · rename_i a
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := ne_h h_case_93 l a
    simp_all only [List.mem_cons, not_or, ne_eq, not_false_eq_true, and_imp, not_true_eq_false,
      implies_true, forall_const]

theorem round_one_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (out : RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) := by
  have hn1 : 1 + n' ≤ (p :: rest).length :=
    by
    simp_all only [List.length_cons]
    (omega)
  have stepAll : ∀ m c3, Unsigned pid c' m c3 → Unsigned pid c (1 + n' + m) c3 :=
    by
    intro m
    intro c3
    intro _
    rename_i a
    have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right, Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out1 : RoundOneOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [List.length_cons]
    (grind [roundOneOut_cons])
  simp_all only [List.length_cons, exists_and_left]
  apply Exists.intro
  · apply And.intro
    · exact hn1
    · (grind [])

theorem round_one_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) := by
  set_option tactic.hygienic false in cases h_case_36 : ih_ex
  subst h_case_36
  simp_all only [exists_and_left, List.length_cons]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  apply
    (by simpa [] using @round_one_combine :
      ∀ {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat},
        ¬p ∈ rest →
          PortfolioOf c pid dex p →
            (∀ (r : Pubkey), r ∈ rest → PortfolioOf c pid dex r) →
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') →
                Exit.Move c c1 pid dex p →
                  (∀ (k : Pubkey),
                      MarketOf c pid dex k →
                        ∀ (s : UInt8), index (marketAt c1 k) s = index (marketAt c k) s) →
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) →
                      (∀ (l : Rec.Leg),
                          l ∈ sided c p →
                            ∃ (l' : Rec.Leg),
                              l' ∈ positions c1 p ∧
                                l'.market = l.market ∧
                                  l'.side = l.side ∧ l'.rawBasis = l.rawBasis) →
                        (∀ (l' : Rec.Leg),
                            l' ∈ positions c1 p →
                              ∃ (l : Rec.Leg),
                                l ∈ positions c p ∧
                                  l.marketId = l'.marketId ∧
                                    l.market = l'.market ∧
                                      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) →
                          n' ≤ rest.length →
                            (∀ (m : Nat) (c'' : Chain),
                                Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') →
                              RoundOneOut c1 c' pid dex vault rest →
                                ∃ (n : Nat),
                                  n ≤ rest.length + 1 ∧
                                    ∃ (x : Chain),
                                      (∀ (m : Nat) (c3 : Chain),
                                          Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
                                        RoundOneOut c x pid dex vault (p :: rest))
  · simp_all only [not_false_eq_true]
  · simp_all only
  · intro r a
    have fwd : PortfolioOf c pid dex r := restAre r a
    simp_all only
  · intro m c'' a
    have fwd : Unsigned pid c (m + 1) c'' := step1 m c'' a
    simp_all only
  · simp_all only
  · intro k a s
    have fwd : index (marketAt c1 k) s = index (marketAt c k) s := idx1 k a s
    have fwd_1 : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    simp_all only
  · intro k a
    have fwd : (marketAt c1 k).status = (marketAt c k).status := st1 k a
    simp_all only
  · intro l a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c1 p ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      fwd1 l a
    simp_all only
  · intro l' a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      bwd1 l' a
    simp_all only
  (rotate_left 2;
    (focus { exact right
      });
    rotate_right 2)
  (rotate_left 1; (focus intro m c'' a); rotate_right 1)
  (rotate_left 1; (focus apply left_1); rotate_right 1)
  · simp_all only
  simp_all only

theorem bwd_mkt_of {c c1 : Chain} {p : Pubkey}
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (l' : Rec.Leg) (hl' : l' ∈ positions c1 p) :
    ∃ l ∈ positions c p, l.market = l'.market := by
  set_option tactic.hygienic false in cases h_case_2 : bwd1 l' hl'
  have fwd :
    ∃ (l : Rec.Leg),
      l ∈ positions c p ∧
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    bwd1 l' hl'
  simp_all only
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  (grind [])

theorem round_one_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (h : Exit.Holder c pid dex vault p)
    (ref1 : (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c1 pid dex vault ∧ Exit.Move c c1 pid dex p ∧ Exit.Legs c1 p ∧ UpToDate c1 p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      (money c1 p : Int) + ((positions c1 p).map (·.posPnl.toNat)).sum =
        money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp, ne_eq,
      exists_and_left, forall_const, not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, ne_eq, exists_and_left, forall_const, forall_eq_or_imp]
  have h1 : Exit.Holder c1 pid dex vault p :=
    by
    have h_use := h.move ref1.2.1 ref1.2.2.1 h.is
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have each1 : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q :=
    by
    intro q
    intro _
    have ne_p : ∀ q ∈ rest, q ≠ p := by
      intro q
      intro _
      have h_use := apart
      rename_i q_1 a a_1
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
        true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only
      obtain ⟨left, right⟩ := each
      obtain ⟨left_1, right_1⟩ := ref1
      obtain ⟨left_2, right_2⟩ := h_use
      obtain ⟨left, right_3⟩ := left
      obtain ⟨left_3, right_1⟩ := right_1
      obtain ⟨left_4, right_1⟩ := right_1
      obtain ⟨left_5, right_1⟩ := right_1
      obtain ⟨left_6, right_1⟩ := right_1
      obtain ⟨left_7, right_1⟩ := right_1
      obtain ⟨left_8, right_1⟩ := right_1
      obtain ⟨left_9, right_1⟩ := right_1
      obtain ⟨left_10, right_1⟩ := right_1
      obtain ⟨left_11, right_1⟩ := right_1
      apply Not.intro
      intro a_2
      subst a_2
      simp_all only
    have h_use := ref1.2.2.1.portfolio
    have h_use_1 := ready.sane
    have h_use_2 := ref1.2.2.2.2.2.2.1
    have h_use_3 := each
    rename_i a
    have fwd : q ≠ p := ne_p q a
    have fwd_1 : PortfolioOf c pid dex q := restAre q a
    obtain ⟨left, right⟩ := ref1
    obtain ⟨left_1, right_1⟩ := apart
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    obtain ⟨left_9, right⟩ := right
    obtain ⟨left_10, right⟩ := right
    (grind [move_keeps_paysOwnLosses, List.mem_cons])
  have set1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        q ∉ rest → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro q
    intro _
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c1 pid dex x_0 →
          ¬x_0 ∈ rest →
            ∀ (l : Rec.Leg), l ∈ sided c1 x_0 → l.entryK = index (marketAt c1 l.market) l.side :=
      round_one_step_settled ready.sane ref1.2.2.1 ref1.2.2.2.1 ref1.2.2.2.2.2.2.1 settledOut
    rename_i a a_1 a_2
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use a a_1 l a_2
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have bwd_mkt : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := bwd_mkt_of ref1.2.2.2.2.2.2.2.2.2.1
    rename_i a
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = l'.market := h_use l' a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have all1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        ∀ l ∈ positions c1 q,
          (marketAt c1 l.market).status = STATUS_ACTIVE ∧
            LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :=
      move_keeps_active_fit_owes ready.sane h.is ref1.2.2.1 ref1.2.2.2.1 ref1.2.2.2.2.2.1
        ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 bwd_mkt all
    rename_i a a_1
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      h_use q a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
          RoundOneOut c1 c' pid dex vault rest :=
    by
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q ∧ PaysOwnLosses x_0 q) →
                    (∀ (q : Pubkey),
                        PortfolioOf x_0 pid dex q →
                          ¬q ∈ rest →
                            ∀ (l : Rec.Leg),
                              l ∈ sided x_0 q → l.entryK = index (marketAt x_0 l.market) l.side) →
                      (∀ (q : Pubkey),
                          PortfolioOf x_0 pid dex q →
                            ∀ (l : Rec.Leg),
                              l ∈ positions x_0 q →
                                (marketAt x_0 l.market).status = STATUS_ACTIVE ∧
                                  LossesFit x_0 pid dex l.market ∧ Lent.Owes x_0 pid dex l.market) →
                        ∃ (n : Nat),
                          ∃ (c' : Chain),
                            n ≤ rest.length ∧
                              (∀ (m : Nat) (c'' : Chain),
                                  Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                RoundOneOut x_0 c' pid dex vault rest :=
      ih
    have h_use_1 := h1.there
    have h_use_2 := h1.lives
    have h_use_3 := h1.numbered
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left, right_3⟩ := left
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    apply h_use
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q := each1 q a
      have fwd_1 : PortfolioOf c pid dex q := restAre q a
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a a_1 l a_2
      have fwd : l.entryK = index (marketAt c1 l.market) l.side := set1 q a a_1 l a_2
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a l a_1
      have fwd :
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧
          LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
        all1 q a l a_1
      simp_all only [not_false_eq_true, and_self, implies_true]
  have h_use :=
    round_one_combine_ex apart.1 h.is restAre ref1.1 ref1.2.2.1 ref1.2.2.2.2.2.2.1
      ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.1 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_one_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, and_self, implies_true, not_or, and_imp,
      exists_and_left, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_1, right_2⟩ := left_1
    apply Percolator.Core.Proofs.Exit.Holder.mk
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only [ne_eq, not_false_eq_true]
    · intro k a; simp_all only [ne_eq]; apply Not.intro; intro a_1; apply numbers;
      (rotate_left 1;
        (focus { exact a_1
          });
        rotate_right 1);
      · simp_all only
  set_option tactic.hygienic false in cases h_case_27 : refresh_one h (each p (.head _)).2
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundOneOut c c' pid dex vault (p :: rest) :=
    round_one_step_apply once ready each settledOut all h h_1 @ih
  simp_all only [List.nodup_cons, ne_eq, List.mem_cons, not_or, and_imp, exists_and_left,
    forall_const, List.length_cons]

theorem round_one_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settledOut : ∀ p, PortfolioOf c pid dex p → p ∉ ([] : List Pubkey) →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault [] := by
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil,
    Nat.le_zero_eq, exists_and_left, exists_eq_left, Nat.zero_add]
  have fwd : RoundOneOut c c pid dex vault [] :=
    roundOneOut_refl ready there lives numbers settledOut all
  (grind [roundOneOut_refl])

theorem round_one {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ PaysOwnLosses c p) →
    (∀ p, PortfolioOf c pid dex p → p ∉ todo →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault todo := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault [] :=
      round_one_nil a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      not_false_eq_true, forall_const, List.length_nil, Nat.le_zero_eq, exists_and_left,
      exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault (head :: tail) :=
      round_one_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 @tail_ih
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or,
      and_imp, List.length_cons]

theorem round_one_canPay {c1 : Chain} {pid dex : Pubkey} (sane : Sane c1 pid dex)
    (settled : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side)
    (all : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) :
    ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) := by
  intro q
  intro _
  intro l
  intro _
  have mk : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, MarketOf c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    rename_i q_1 a l_1 a_1 a_2 a_3
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : MarketOf c1 pid dex l_1.market := sane_leg_market sane a a_1
    have fwd_3 : MarketOf c1 pid dex l.market := sane_leg_market sane a_2 a_3
    simp_all only
  have bal :
    ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, Lent.Balanced c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := all
    rename_i q_1 a l_1 a_1 a_2 a_3
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : MarketOf c1 pid dex l.market := mk q a_2 l a_3
    have fwd_3 : MarketOf c1 pid dex l_1.market := mk q_1 a l_1 a_1
    simp_all only [Lent.Owes, forall_const]
  have set_k :
    ∀ q,
      PortfolioOf c1 pid dex q →
        ∀ l ∈ positions c1 q,
          ∀ p,
            PortfolioOf c1 pid dex p →
              ∀ l' ∈ sided c1 p,
                l'.market = l.market → l'.entryK = index (marketAt c1 l.market) l'.side :=
    by
    intro q
    intro _
    intro l
    intro _
    intro p
    intro _
    intro l'
    intro _
    intro _
    have h_use := settled
    rename_i q_1 a l_1 a_1 a_2 a_3 a_4 a_5 a_6
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      all q a_2 l a_3
    have fwd_1 :
      (marketAt c1 l_1.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l_1.market ∧ Lent.Owes c1 pid dex l_1.market :=
      all q_1 a l_1 a_1
    have fwd_2 : Lent.Balanced c1 pid dex l.market := bal q a_2 l a_3
    have fwd_3 : Lent.Balanced c1 pid dex l_1.market := bal q_1 a l_1 a_1
    have fwd_4 : MarketOf c1 pid dex l.market := mk q a_2 l a_3
    have fwd_5 : MarketOf c1 pid dex l_1.market := mk q_1 a l_1 a_1
    have fwd_6 : l'.entryK = index (marketAt c1 l'.market) l'.side := settled p a_4 l' a_5
    simp_all only
  have h_use := all
  rename_i a a_1
  have fwd :
    (marketAt c1 l.market).status = STATUS_ACTIVE ∧
      LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
    all q a l a_1
  have fwd_1 : Lent.Balanced c1 pid dex l.market := bal q a l a_1
  have fwd_2 : MarketOf c1 pid dex l.market := mk q a l a_1
  obtain ⟨left, right⟩ := fwd
  obtain ⟨left_1, right⟩ := right
  (grind [balanced_settled_can_pay])

theorem call_onlyMoneyMoved_preserved (r : Call IxOp.refreshLeg) {vault : Pubkey}
    (h : Exit.Holder r.c r.pid r.dex.key vault r.portfolio.key)
    (atKeys : r.markets.map (·.key) = Exit.keysOf r.c r.portfolio.key)
    (ok : r.ok) (none : ∀ l ∈ r.mine, ¬ r.Broke l) :
    ∀ k, MarketOf r.c r.pid r.dex.key k → OnlyMoneyMoved (marketAt r.c k) (marketAt r.after k) := by
  intro k
  intro _
  have happ : r.Happened := by
    have h_use := h.ready.sane
    simp_all only [Call.Happened, and_self]
  have ex :
    (∃ l ∈ positions r.c r.portfolio.key, l.market = k) ∨ k ∉ Exit.keysOf r.c r.portfolio.key :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf r.c r.portfolio.key →
          ∃ (l : Rec.Leg), l ∈ positions r.c r.portfolio.key ∧ l.market = x_0 :=
      h.mem_keys
    (grind [call_onlyMoneyMoved_of_mem, call_acct_not_in_keys, marketAt])
  set_option tactic.hygienic false in cases h_case_41 : ex
  · subst h_case_41
    simp_all only [marketAt]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    have fwd : OnlyMoneyMoved (marketAt r.c w.market) (marketAt (Attempt.after r) w.market) :=
      call_onlyMoneyMoved_of_mem r happ none left
    simp_all only [marketAt]
  · rename_i a
    subst h_case_41
    have fwd : (Attempt.after r).acctOrEmpty k = r.c.acctOrEmpty k :=
      call_acct_not_in_keys r h atKeys ok a h_1
    simp_all only [marketAt]
    rfl

theorem refreshCall_onlyMoneyMoved {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (ok : (refreshCall h).ok) (none : ∀ l ∈ (refreshCall h).mine, ¬ (refreshCall h).Broke l) :
    ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt (refreshCall h).after k) := by
  intro k
  intro _
  have mk : MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key k :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid]
  have c_eq : (refreshCall h).c = c :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    simp_all only [refreshCall_c]
  have h_use :=
    call_onlyMoneyMoved_preserved (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
      none
  have fwd :
    OnlyMoneyMoved (marketAt (refreshCall h).c k) (marketAt (Attempt.after (refreshCall h)) k) :=
    h_use k mk
  simp_all only

theorem onlyMoneyMoved_refl (m : Rec.Market) : OnlyMoneyMoved m m := by
  simp_all only [OnlyMoneyMoved]

theorem onlyMoneyMoved_trans {a b c : Rec.Market} (h1 : OnlyMoneyMoved a b) (h2 : OnlyMoneyMoved b c) :
    OnlyMoneyMoved a c := by
  (grind [OnlyMoneyMoved])

theorem onlyMoneyMoved_mm_im {m m' : Rec.Market} (h : OnlyMoneyMoved m m') (l : Rec.Leg) (s : UInt8) :
    index m' s = index m s ∧ mm l m' = mm l m ∧ im l m' = im l m := by
  have h_use :
    ∀ {x_0 : Rec.Leg},
      mm x_0 m' = mm x_0 m ∧ im x_0 m' = im x_0 m ∧ index m' x_0.side = index m x_0.side :=
    Proofs.PortfolioThen.margin_moved h rfl rfl
  have fwd : index m' s = index m s := onlyMoneyMoved_index h s
  simp_all only [and_self]

theorem money_eq_of_acct {c c' : Chain} {q : Pubkey}
    (h : c'.acctOrEmpty q = c.acctOrEmpty q) : money c' q = money c q := by
  have fwd : portfolioAt c' q = portfolioAt c q := portfolioAt_eq_of_acct h
  simp_all only [money, Nat.add_left_cancel_iff]

theorem upToDate_of_onlyMoneyMoved {c c' : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p)
    (same : c'.acctOrEmpty p = c.acctOrEmpty p)
    (om : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k))
    (up : UpToDate c p) (zero : ∀ l ∈ positions c p, l.posPnl = 0) :
    UpToDate c' p := by
  have pos_eq : positions c' p = positions c p :=
    by
    have fwd : positions c' p = positions c p := positions_eq_of_acct same
    simp_all only [UpToDate, Settled, ne_eq, true_or, true_and]
  have port_eq : portfolioAt c' p = portfolioAt c p :=
    by
    have fwd : portfolioAt c' p = portfolioAt c p := portfolioAt_eq_of_acct same
    simp_all only [UpToDate, Settled, ne_eq, true_or, true_and]
  have mkt_all : ∀ l ∈ positions c p, MarketOf c pid dex l.market :=
    by
    intro l
    intro _
    rename_i a
    have fwd : l.posPnl = 0 := zero l a
    have fwd_1 : MarketOf c pid dex l.market := sane_leg_market sane isP a
    have fwd_2 : OnlyMoneyMoved (marketAt c l.market) (marketAt c' l.market) := om l.market fwd_1
    simp_all only [UpToDate, Settled, ne_eq, true_or, true_and]
  have mm_im :
    ∀ l ∈ positions c p,
      index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side ∧
        mm l (marketAt c' l.market) = mm l (marketAt c l.market) ∧
          im l (marketAt c' l.market) = im l (marketAt c l.market) :=
    by
    intro l
    intro _
    rename_i a
    have fwd : MarketOf c pid dex l.market := mkt_all l a
    have fwd_1 : OnlyMoneyMoved (marketAt c l.market) (marketAt c' l.market) := om l.market fwd
    have fwd_2 : l.posPnl = 0 := zero l a
    simp_all only [UpToDate, Settled, ne_eq, true_or, true_and]
    have fwd : MarketOf c pid dex l.market := mkt_all l a
    have fwd_1 : OnlyMoneyMoved (marketAt c l.market) (marketAt c' l.market) := om l.market fwd
    have fwd_2 : l.posPnl = 0 := zero l a
    simp_all only
    obtain ⟨left, right⟩ := up
    obtain ⟨left_1, right⟩ := right
    (grind [onlyMoneyMoved_mm_im, UpToDate, Settled])
  simp_all only [UpToDate, Settled, ne_eq, true_or, true_and, not_false_eq_true, and_self,
    implies_true]

theorem refresh_settled_full {c : Chain} {pid dex vault p : Pubkey} (h : Exit.Holder c pid dex vault p)
    (settled : ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (can : ∀ l ∈ positions c p, CanPay (marketAt c l.market)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ UpToDate c' p ∧
      (∀ l' ∈ positions c' p, l'.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k)) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c' k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have pays : PaysOwnLosses c p :=
    by
    have fwd : PaysOwnLosses c p := settled_paysOwnLosses settled
    simp_all only
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have zero : ∀ l' ∈ positions (refreshCall h).after p, l'.posPnl = 0 :=
    by
    intro l'
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [call_mine, refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_posPnl_zero, call_mine, Call.m, refreshCall_c, refreshCall_portfolio,
        refreshCall_step])
  have w :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have z1 : ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum = 0 := by
    simp_all only [UInt64.toNat_zero, implies_true, nat_sum_zero, Int.cast_ofNat_Int, Int.add_zero]
  have z2 : ((positions c p).map (result c)).sum = 0 :=
    by
    have fwd : (List.map (result c) (positions c p)).sum = 0 := settled_result_sum_zero settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_result_sum_zero]
  have moneyEq : (money (refreshCall h).after p : Int) = worthNow c p :=
    by
    have fwd :
      worthNow c p =
        HAdd.hAdd (α := Int) (↑(money c p) : Int)
          (↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c p))) : Int) :=
      settled_worthNow_eq settled
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, implies_true, settled_worthNow_eq]
  have om :
    ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    have h_use := refreshCall_onlyMoneyMoved h ok none
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) :=
      h_use k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, not_false_eq_true, implies_true,
      refreshCall_index]
  have canPres :
    ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt (refreshCall h).after k) :=
    by
    intro k
    intro _
    intro _
    rename_i a a_1
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt (Attempt.after (refreshCall h)) k) := om k a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [refreshCall_canPay, refreshCall_step])
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    rename_i a
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    have fwd_1 : (refreshCall h).c = c := refreshCall_c h
    have fwd_2 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [Int.cast_ofNat_Int, Int.add_zero, refreshCall_c, refreshCall_portfolio]
    have fwd : l.entryK = index (marketAt c l.market) l.side := settled l a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only [Int.cast_ofNat_Int, Int.add_zero]
    have fwd : l'.posPnl = 0 := zero l' a
    simp_all only
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  simp_all only [Int.cast_ofNat_Int, Int.add_zero]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

structure RoundTwoOut (c c' : Chain) (pid dex vault : Pubkey) (todo : List Pubkey) : Prop where
  ready : Exit.Ready c' pid dex vault
  there : DexOf c' pid dex
  lives : (c'.acctOrEmpty dex).lamports ≠ 0
  numbers : Exit.Numbers c' pid dex
  portfolios : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k
  markets : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k
  onlyMoney : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k)
  can : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ positions c' q, CanPay (marketAt c' l.market)
  settled : ∀ q, PortfolioOf c' pid dex q → ∀ l ∈ sided c' q, l.entryK = index (marketAt c' l.market) l.side
  done : ∀ p ∈ todo, UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
    (money c' p : Int) = worthNow c p ∧
    (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
  untouched : ∀ q, q ∉ todo → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q

theorem roundTwoOut_refl {c : Chain} {pid dex vault : Pubkey}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    RoundTwoOut c c pid dex vault [] := by
  simp_all only [ne_eq]
  (grind [RoundTwoOut.mk, onlyMoneyMoved_refl])

theorem roundTwoOut_cons_done_eq {c c2 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have isP2 : PortfolioOf c2 pid dex p :=
    by
    have h_use := mv2.portfolio
    simp_all only
  have same_acct : c'.acctOrEmpty p = c2.acctOrEmpty p :=
    by
    have h_use := out.untouched
    have fwd : c'.acctOrEmpty p = c2.acctOrEmpty p := h_use p notMem isP2
    simp_all only [not_false_eq_true]
  have up' : UpToDate c' p :=
    by
    have h_use := upToDate_of_onlyMoneyMoved sane2 isP2 same_acct out.onlyMoney up2 zero2
    simp_all only
  have pos_eq : positions c' p = positions c2 p :=
    by
    have fwd : positions c' p = positions c2 p := positions_eq_of_acct same_acct
    simp_all only
  have zero' : ∀ l ∈ positions c' p, l.posPnl = 0 :=
    by
    intro l
    intro _
    have h_use := zero2
    simp_all only [implies_true]
  have money' : (money c' p : Int) = worthNow c p :=
    by
    have h_use := money2
    have fwd : money c' p = money c2 p := money_eq_of_acct same_acct
    simp_all only [implies_true]
  have fwd' :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have h_use := fwd2
    rename_i a
    have fwd :
      ∃ (l' : Rec.Leg),
        l' ∈ positions c2 p ∧ l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
      fwd2 l a
    simp_all only [implies_true]
  have bwd' :
    ∀ l' ∈ positions c' p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    have h_use := bwd2
    rename_i a
    have fwd : l'.posPnl = 0 := zero' l' a
    simp_all only [implies_true]
  simp_all only [implies_true, and_self]

theorem roundTwoOut_cons_done_ne {c c2 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (ne : q ≠ p) (hq : q ∈ rest) (isQ : PortfolioOf c pid dex q)
    (mv2 : Exit.Move c c2 pid dex p)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    UpToDate c' q ∧ (∀ l ∈ positions c' q, l.posPnl = 0) ∧ (money c' q : Int) = worthNow c q ∧
    (∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  have isQ2 : PortfolioOf c2 pid dex q :=
    by
    have h_use := mv2.portfolio
    simp_all only [ne_eq]
  have same_acct : c2.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv2.others
    have fwd : c2.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have pos_eq : positions c2 q = positions c q :=
    by
    have fwd : positions c2 q = positions c q := positions_eq_of_acct same_acct
    simp_all only [ne_eq]
  have sided_eq : sided c2 q = sided c q :=
    by
    have fwd : sided c2 q = sided c q := sided_eq_of_acct same_acct
    simp_all only [ne_eq]
  have money_eq : money c2 q = money c q :=
    by
    have fwd : money c2 q = money c q := money_eq_of_acct same_acct
    simp_all only [ne_eq]
  have worth_eq : worthNow c2 q = worthNow c q :=
    by
    have h_use := settled_worthNow_eq (settled q isQ)
    have h_use_1 := settled_worthNow_eq (settled2 q isQ2)
    simp_all only [ne_eq]
  have h_use := out.done
  have fwd :
    UpToDate c' q ∧
      (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
        (↑(money c' q) : Int) = worthNow c2 q ∧
          (∀ (l : Rec.Leg),
              l ∈ sided c2 q →
                ∃ (l' : Rec.Leg),
                  l' ∈ positions c' q ∧
                    l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
            ∀ (l' : Rec.Leg),
              l' ∈ positions c' q →
                ∃ (l : Rec.Leg),
                  l ∈ positions c2 q ∧
                    l.marketId = l'.marketId ∧
                      l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    h_use q hq
  simp_all only [ne_eq, implies_true, true_and, and_self]

theorem roundTwoOut_cons_done {c c2 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest)
    (hq : q ∈ p :: rest) :
    UpToDate c' q ∧ (∀ l ∈ positions c' q, l.posPnl = 0) ∧ (money c' q : Int) = worthNow c q ∧
    (∀ l ∈ sided c q, ∃ l' ∈ positions c' q, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
    (∀ l' ∈ positions c' q, ∃ l ∈ positions c q, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) := by
  by_cases h_case_90 : q = p
  · subst h_case_90
    simp_all only [List.mem_cons, or_false]
    (grind [roundTwoOut_cons_done_eq, roundTwoOut_cons_done_ne, List.mem_cons])
  · simp_all only [List.mem_cons, false_or]
    have fwd : PortfolioOf c pid dex q := restAre q hq
    have fwd_1 :
      UpToDate c' q ∧
        (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
          (↑(money c' q) : Int) = worthNow c q ∧
            (∀ (l : Rec.Leg),
                l ∈ sided c q →
                  ∃ (l' : Rec.Leg),
                    l' ∈ positions c' q ∧
                      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              ∀ (l' : Rec.Leg),
                l' ∈ positions c' q →
                  ∃ (l : Rec.Leg),
                    l ∈ positions c q ∧
                      l.marketId = l'.marketId ∧
                        l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundTwoOut_cons_done_ne h_case_90 hq fwd mv2 settled settled2 out
    simp_all only [implies_true, and_self]

theorem roundTwoOut_cons {c c2 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    RoundTwoOut c c' pid dex vault (p :: rest) := by
  have pf : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k :=
    by
    intro k
    have h_use := out.portfolios
    have h_use_1 := mv2.portfolio
    simp_all only
  have mk : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k :=
    by
    intro k
    have h_use := out.markets
    have h_use_1 := mv2.market
    have h_use_2 := mv2.back
    simp_all only
    (grind [])
  have om : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c' k) :=
    by
    intro k
    intro _
    have h_use := om2
    have h_use_1 := out.onlyMoney
    have h_use_2 := mv2.market
    rename_i a
    have fwd : OnlyMoneyMoved (marketAt c k) (marketAt c2 k) := om2 k a
    have fwd_1 : MarketOf c2 pid dex k ∧ Exit.Calm (marketAt c k) (marketAt c2 k) := h_use_2 k a
    simp_all only [implies_true, and_self]
    (grind [onlyMoneyMoved_trans])
  have doneAll :
    ∀ q ∈ p :: rest,
      UpToDate c' q ∧
        (∀ l ∈ positions c' q, l.posPnl = 0) ∧
          (money c' q : Int) = worthNow c q ∧
            (∀ l ∈ sided c q,
                ∃ l' ∈ positions c' q,
                  l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              (∀ l' ∈ positions c' q,
                ∃ l ∈ positions c q,
                  l.marketId = l'.marketId ∧
                    l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis) :=
    by
    intro q
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ p :: rest →
          UpToDate c' x_0 ∧
            (∀ (l : Rec.Leg), l ∈ positions c' x_0 → l.posPnl = 0) ∧
              (↑(money c' x_0) : Int) = worthNow c x_0 ∧
                (∀ (l : Rec.Leg),
                    l ∈ sided c x_0 →
                      ∃ (l' : Rec.Leg),
                        l' ∈ positions c' x_0 ∧
                          l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                  ∀ (l' : Rec.Leg),
                    l' ∈ positions c' x_0 →
                      ∃ (l : Rec.Leg),
                        l ∈ positions c x_0 ∧
                          l.marketId = l'.marketId ∧
                            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      roundTwoOut_cons_done notMem sane2 isP restAre mv2 up2 zero2 money2 settled settled2 fwd2 bwd2
        out
    rename_i a
    have fwd :
      UpToDate c' q ∧
        (∀ (l : Rec.Leg), l ∈ positions c' q → l.posPnl = 0) ∧
          (↑(money c' q) : Int) = worthNow c q ∧
            (∀ (l : Rec.Leg),
                l ∈ sided c q →
                  ∃ (l' : Rec.Leg),
                    l' ∈ positions c' q ∧
                      l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
              ∀ (l' : Rec.Leg),
                l' ∈ positions c' q →
                  ∃ (l : Rec.Leg),
                    l ∈ positions c q ∧
                      l.marketId = l'.marketId ∧
                        l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      h_use a
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, implies_true, and_self]
  have unt : ∀ q, q ∉ p :: rest → PortfolioOf c pid dex q → c'.acctOrEmpty q = c.acctOrEmpty q :=
    by
    intro q
    intro _
    intro _
    have h_use := out.untouched
    have h_use_1 := mv2.portfolio
    have h_use_2 := mv2.others
    simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, ne_eq, not_false_eq_true]
  have h_use :=
    RoundTwoOut.mk out.ready out.there out.lives out.numbers pf mk om out.can out.settled doneAll
      unt
  simp_all only [List.mem_cons, or_false, forall_eq_or_imp, not_or, and_imp]

theorem round_two_step_settled {c c2 : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (idx2 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c2 k) s = index (marketAt c k) s)
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (isQ2 : PortfolioOf c2 pid dex q) :
    ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side := by
  intro l
  intro _
  have eq_h : q = p → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    rename_i a_1 a_2
    subst a_1
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, UpToDate, Settled, not_false_eq_true]
  have ne_h : q ≠ p → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro _
    intro l
    intro _
    have isQ : PortfolioOf c pid dex q :=
      by
      have h_use := mv2.portfolio
      simp_all only [false_implies, ne_eq]
    simp_all only [false_implies, ne_eq]
    (grind [move_keeps_settled])
  by_cases h_case_114 : q = p
  · subst h_case_114
    simp_all only [forall_const, ne_eq, not_true_eq_false, implies_true]
  · rename_i a
    have fwd : l.entryK = index (marketAt c2 l.market) l.side := ne_h h_case_114 l a
    simp_all only [ne_eq, not_false_eq_true, not_true_eq_false, implies_true, forall_const]

theorem round_two_step_can {c c2 : Chain} {pid dex p q : Pubkey}
    (sane : Sane c pid dex) (mv2 : Exit.Move c c2 pid dex p)
    (canPres2 : ∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c2 k))
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (can : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r, CanPay (marketAt c l.market))
    (isQ2 : PortfolioOf c2 pid dex q) :
    ∀ l' ∈ positions c2 q, CanPay (marketAt c2 l'.market) := by
  intro l'
  intro _
  have isQ : PortfolioOf c pid dex q :=
    by
    have h_use := mv2.portfolio
    simp_all only
  have ex : ∀ l' ∈ positions c2 q, ∃ l ∈ positions c q, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c2 q → ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = x_0.market :=
      move_leg_market_of mv2 (bwd_mkt_of bwd2) isQ2
    rename_i l'_1 a a_1
    have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := h_use a_1
    have fwd_1 : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'_1.market := h_use a
    simp_all only
  have h_use := can
  have h_use_1 := canPres2
  rename_i a
  have fwd : ∃ (l : Rec.Leg), l ∈ positions c q ∧ l.market = l'.market := ex l' a
  simp_all only [implies_true]
  (grind [sane_leg_market])

theorem round_two_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'')
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'')
    (out : RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundTwoOut c c'' pid dex vault (p :: rest) := by
  have hn1 : 1 + n' ≤ (p :: rest).length :=
    by
    simp_all only [List.length_cons]
    (omega)
  have stepAll : ∀ m c3, Unsigned pid c' m c3 → Unsigned pid c (1 + n' + m) c3 :=
    by
    intro m
    intro c3
    intro _
    rename_i a
    have fwd : Unsigned pid c2 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step2 (n' + m) c3 fwd
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right, Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out2 : RoundTwoOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [List.length_cons]
    (grind [roundTwoOut_cons])
  simp_all only [List.length_cons, exists_and_left]
  apply Exists.intro
  · apply And.intro
    · exact hn1
    · (grind [])

theorem round_two_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 : Chain}
    (notMem : p ∉ rest) (sane2 : Sane c2 pid dex) (isP : PortfolioOf c pid dex p)
    (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'')
    (mv2 : Exit.Move c c2 pid dex p) (up2 : UpToDate c2 p)
    (zero2 : ∀ l' ∈ positions c2 p, l'.posPnl = 0) (money2 : (money c2 p : Int) = worthNow c p)
    (om2 : ∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k))
    (settled : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ sided c r, l.entryK = index (marketAt c l.market) l.side)
    (settled2 : ∀ r, PortfolioOf c2 pid dex r → ∀ l ∈ sided c2 r, l.entryK = index (marketAt c2 l.market) l.side)
    (fwd2 : ∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd2 : ∀ l' ∈ positions c2 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'') ∧
      RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundTwoOut c c'' pid dex vault (p :: rest) := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain} {x_2 : Pubkey},
      x_0 ≤ rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_1 m c'' → Unsigned pid c2 (x_0 + m) c'') →
          RoundTwoOut c2 x_1 pid dex x_2 rest →
            ∃ (n : Nat),
              ∃ (c'' : Chain),
                n ≤ (p :: rest).length ∧
                  (∀ (m : Nat) (c3 : Chain), Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
                    RoundTwoOut c c'' pid dex x_2 (p :: rest) :=
    round_two_combine notMem sane2 isP restAre step2 mv2 up2 zero2 money2 om2 settled settled2 fwd2
      bwd2
  set_option tactic.hygienic false in cases h_case_2 : ih_ex
  subst h_case_2
  simp_all only [List.length_cons, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (n : Nat),
      n ≤ rest.length + 1 ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c3 : Chain), Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
            RoundTwoOut c x pid dex vault (p :: rest) :=
    h_use left left_1 right
  simp_all only

theorem round_two_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c2 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (h : Exit.Holder c pid dex vault p)
    (ref2 : (∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c2 pid dex vault ∧ Exit.Move c c2 pid dex p ∧ UpToDate c2 p ∧
      (∀ l' ∈ positions c2 p, l'.posPnl = 0) ∧ (money c2 p : Int) = worthNow c p ∧
      (∀ k, MarketOf c pid dex k → OnlyMoneyMoved (marketAt c k) (marketAt c2 k)) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c2 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → CanPay (marketAt c k) → CanPay (marketAt c2 k)) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c2 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis))
    (ih : ∀ {c2 : Chain}, rest.Nodup → Exit.Ready c2 pid dex vault → DexOf c2 pid dex →
      (c2.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c2 pid dex →
      (∀ q ∈ rest, PortfolioOf c2 pid dex q) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market)) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n + m) c'') ∧
        RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault (p :: rest) := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, ne_eq, exists_and_left,
      forall_const, not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true, ne_eq,
      exists_and_left, forall_const, forall_eq_or_imp]
  have h2 : Exit.Holder c2 pid dex vault p :=
    by
    have h_use := h.move ref2.2.1 ref2.2.2.1 h.is
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have each2 : ∀ q ∈ rest, PortfolioOf c2 pid dex q :=
    by
    intro q
    intro _
    have h_use := ref2.2.2.1.portfolio
    have h_use_1 := each
    rename_i a
    have fwd : PortfolioOf c pid dex q := restAre q a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true, ne_eq,
      exists_and_left, forall_const, or_true, forall_eq_or_imp]
  have set2 :
    ∀ q,
      PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c2 pid dex x_0 →
          ∀ (l : Rec.Leg), l ∈ sided c2 x_0 → l.entryK = index (marketAt c2 l.market) l.side :=
      round_two_step_settled ready.sane ref2.2.2.1 ref2.2.2.2.1 ref2.2.2.2.2.2.2.2.1 settled
    rename_i a a_1
    have fwd : l.entryK = index (marketAt c2 l.market) l.side := h_use a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have can2 : ∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c2 pid dex x_0 →
          ∀ (l' : Rec.Leg), l' ∈ positions c2 x_0 → Positions.CanPay (marketAt c2 l'.market) :=
      round_two_step_can ready.sane ref2.2.2.1 ref2.2.2.2.2.2.2.2.2.1 ref2.2.2.2.2.2.2.2.2.2.2 can
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c2 l.market) := h_use a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n' + m) c'') ∧
          RoundTwoOut c2 c' pid dex vault rest :=
    by
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q) →
                    (∀ (q : Pubkey),
                        PortfolioOf x_0 pid dex q →
                          ∀ (l : Rec.Leg),
                            l ∈ positions x_0 q → Positions.CanPay (marketAt x_0 l.market)) →
                      (∀ (q : Pubkey),
                          PortfolioOf x_0 pid dex q →
                            ∀ (l : Rec.Leg),
                              l ∈ sided x_0 q → l.entryK = index (marketAt x_0 l.market) l.side) →
                        ∃ (n : Nat),
                          ∃ (c' : Chain),
                            n ≤ rest.length ∧
                              (∀ (m : Nat) (c'' : Chain),
                                  Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                RoundTwoOut x_0 c' pid dex vault rest :=
      ih
    have h_use_1 := h2.there
    have h_use_2 := h2.lives
    have h_use_3 := h2.numbered
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      implies_true, and_true, ne_eq, exists_and_left, forall_const]
    obtain ⟨left, right⟩ := ref2
    obtain ⟨left_1, right_1⟩ := apart
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right⟩ := right
    obtain ⟨left_9, right⟩ := right
    obtain ⟨left_10, right⟩ := right
    apply h_use
    · simp_all only [not_false_eq_true, implies_true]
    · simp_all only [not_false_eq_true, implies_true]
    · simp_all only [not_false_eq_true, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c2 pid dex q := each2 q a
      have fwd_1 : PortfolioOf c pid dex q := restAre q a
      simp_all only [not_false_eq_true, implies_true]
    · intro q a l a_1
      have fwd : Positions.CanPay (marketAt c2 l.market) := can2 q a l a_1
      simp_all only [not_false_eq_true, implies_true]
    · intro q a l a_1
      have fwd : l.entryK = index (marketAt c2 l.market) l.side := set2 q a l a_1
      simp_all only [not_false_eq_true, implies_true]
  have h_use :=
    round_two_combine_ex apart.1 h2.ready.sane h.is restAre ref2.1 ref2.2.2.1 ref2.2.2.2.1
      ref2.2.2.2.2.1 ref2.2.2.2.2.2.1 ref2.2.2.2.2.2.2.1 settled set2 ref2.2.2.2.2.2.2.2.2.2.1
      ref2.2.2.2.2.2.2.2.2.2.2 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    implies_true, and_true, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_two_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault [] := by
  have fwd : RoundTwoOut c c pid dex vault [] :=
    roundTwoOut_refl ready there lives numbers can settled
  simp_all only [ne_eq, List.length_nil, Nat.le_zero_eq, exists_and_left, exists_eq_left,
    Nat.zero_add]
  (grind [roundTwoOut_refl])

theorem round_two_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (ih : ∀ {c2 : Chain}, rest.Nodup → Exit.Ready c2 pid dex vault → DexOf c2 pid dex →
      (c2.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c2 pid dex →
      (∀ q ∈ rest, PortfolioOf c2 pid dex q) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ positions c2 q, CanPay (marketAt c2 l.market)) →
      (∀ q, PortfolioOf c2 pid dex q → ∀ l ∈ sided c2 q, l.entryK = index (marketAt c2 l.market) l.side) →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c2 (n + m) c'') ∧
        RoundTwoOut c2 c' pid dex vault rest) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault (p :: rest) := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, implies_true, exists_and_left,
      forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
    apply Percolator.Core.Proofs.Exit.Holder.mk
    · simp_all only
    · simp_all only
    · simp_all only
    · simp_all only [ne_eq, not_false_eq_true]
    · intro k a; simp_all only [ne_eq]; apply Not.intro; intro a_1; apply numbers;
      (rotate_left 1;
        (focus { exact a_1
          });
        rotate_right 1);
      · simp_all only
  set_option tactic.hygienic false in
    cases h_case_53 :
      refresh_settled_full h (settled p (each p (.head _))) (can p (each p (.head _)))
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundTwoOut c c' pid dex vault (p :: rest) :=
    round_two_step_apply once ready each can settled h h_1 @ih
  simp_all only [List.nodup_cons, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_two_nil_wrap {pid dex vault : Pubkey} {c : Chain} {todo : List Pubkey} (hx : todo = [])
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault todo := by
  have hn : 0 ≤ todo.length := by
    subst hx
    simp_all only [ne_eq, List.length_nil, Std.le_refl]
  have step0 : ∀ m c'', Unsigned pid c m c'' → Unsigned pid c (0 + m) c'' :=
    by
    intro m
    intro c''
    intro _
    subst hx
    simp_all only [ne_eq, List.length_nil, Std.le_refl, Nat.zero_add]
  have out0 : RoundTwoOut c c pid dex vault todo :=
    by
    set_option tactic.hygienic false in cases h_case_7 : hx
    subst h_case_7
    have fwd : RoundTwoOut c c pid dex vault [] :=
      roundTwoOut_refl ready there lives numbers can settled
    simp_all only [ne_eq, Nat.zero_add, implies_true, List.length_nil, Std.le_refl]
  subst hx
  simp_all only [ne_eq, Nat.zero_add, implies_true, List.length_nil, Std.le_refl, Nat.le_zero_eq,
    exists_and_left, exists_eq_left]
  (grind [])

theorem round_two_nil_simp {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (can : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market))
    (settled : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) :
    ∃ x, (∀ m c'', Unsigned pid x m c'' → Unsigned pid c m c'') ∧ RoundTwoOut c x pid dex vault [] := by
  have fwd : RoundTwoOut c c pid dex vault [] :=
    roundTwoOut_refl ready there lives numbers can settled
  simp_all only [ne_eq]
  (grind [roundTwoOut_refl])

theorem round_two {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q, CanPay (marketAt c l.market)) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side) →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundTwoOut c c' pid dex vault todo := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (x : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x m c'' → Unsigned pid c m c'') ∧
          RoundTwoOut c x pid dex vault [] :=
      round_two_nil_simp a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, Nat.le_zero_eq, exists_and_left, exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundTwoOut c c' pid dex vault (head :: tail) :=
      round_two_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 @tail_ih
    have fwd_1 :
      ∃ (x : Chain),
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x m c'' → Unsigned pid c m c'') ∧
          RoundTwoOut c x pid dex vault [] :=
      round_two_nil_simp a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp,
      List.length_cons]

theorem owes_of_active_good {dep : Deployment} {c : Chain} {dex : Pubkey}
    (q_good : ∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ ReachedWithLossesInFull dep dex l.market c ∧
      LossesFit c dep.progId dex l.market)
    {q : Pubkey} (hq : PortfolioOf c dep.progId dex q) {l : Rec.Leg} (hl : l ∈ positions c q) :
    (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c dep.progId dex l.market ∧
      Lent.Owes c dep.progId dex l.market := by
  have g :
    (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
    by
    have h_use := q_good
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      q_good q hq l hl
    simp_all only [and_self]
  have h_use := reachedWithLosses_owes g.2.1
  simp_all only [and_self]

theorem everyGainPaid_ready {dep : Deployment} {c : Chain} {dex : Pubkey} {traders : List Pubkey}
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : Audit.Headline.OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧ (c.acctOrEmpty dex).lamports ≠ 0 ∧
    Exit.Numbers c dep.progId dex ∧
    (∀ p, PortfolioOf c dep.progId dex p → p ∉ traders →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
    (∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market) := by
  have ss :
    Sane c dep.progId dex ∧
      (Audit.Headline.OnlyItSigns dep (dexAt c dex).vaultPda →
        Audit.Headline.VaultUsable c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda) :=
    by
    have h_use := Proofs.HistoryMoneyAll.staysSane Proofs.Never.opsStep dep c dex reached there
    simp_all only [ne_eq, forall_const, and_self, imp_self]
  have usable :
    Audit.Headline.VaultUsable c dex ∧ VaultCovers c dep.progId dex (dexAt c dex).vaultPda :=
    by
    have h_use := ss
    simp_all only [ne_eq, and_self, imp_self, forall_const]
  have tok : (c.acctOrEmpty (dexAt c dex).vaultPda).data.size = 165 :=
    by
    have h_use := usable
    simp_all only [ne_eq, VaultUsable, ChainAcct.isInitSplTokenV1, and_true, forall_const, and_self,
      true_and]
  have ex : Audit.Exact.ExactCounts c dep.progId dex :=
    by
    have h_use := Proofs.Exact.reached_exact_of Proofs.Never.opsStep reached dex
    simp_all only [ne_eq, and_self, imp_self, and_true]
  have ready : Exit.Ready c dep.progId dex (dexAt c dex).vaultPda :=
    by
    simp_all only [ne_eq, and_self, imp_self, and_true]
    obtain ⟨left, right⟩ := usable
    have fwd : Exit.Ready c dep.progId dex (dexAt c dex).vaultPda :=
      { sane := ss, exact := ex, backed := right, token := tok, few := few, sizes := sizes }
    simp_all only
  have lives : (c.acctOrEmpty dex).lamports ≠ 0 :=
    by
    have h_use := ss.1.2.2.2
    simp_all only [ne_eq, and_self, imp_self, and_true, true_or, not_false_eq_true]
  have nums : Exit.Numbers c dep.progId dex := by
    intro k
    intro _
    have h_use : ∀ {x_0 : Pubkey}, MarketOf c dep.progId dex x_0 → (marketAt c x_0).marketId ≠ 0 :=
      Percolator.DexSol.numbered ss.1
    rename_i a
    have fwd : (marketAt c k).marketId ≠ 0 := h_use a
    simp_all only [ne_eq, and_self, imp_self, and_true, not_false_eq_true]
  have q_tr : ∀ q, PortfolioOf c dep.progId dex q → ∀ l ∈ positions c q, q ∈ traders :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := allTraders
    rename_i a a_1
    have fwd : positions c q ≠ [] := List.ne_nil_of_mem a_1
    have fwd_1 : q ∈ traders := allTraders q a fwd
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd_1
    have fwd_3 : traders ≠ [] := List.ne_nil_of_mem fwd_1
    simp_all only [ne_eq, not_false_eq_true, implies_true, and_self, imp_self, and_true, true_and]
  have setOut :
    ∀ p,
      PortfolioOf c dep.progId dex p →
        p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side :=
    by
    intro p
    intro _
    intro _
    intro l
    intro _
    rename_i a a_1 a_2
    simp_all only [ne_eq, and_self, imp_self, and_true, sided, decide_not, List.mem_filter,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    obtain ⟨left, right⟩ := usable
    obtain ⟨left_1, right_1⟩ := a_2
    have fwd : p ∈ traders := q_tr p a l left_1
    have fwd_1 :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p fwd
    simp_all only [not_true_eq_false]
  have q_good :
    ∀ q,
      PortfolioOf c dep.progId dex q →
        ∀ l ∈ positions c q,
          (marketAt c l.market).status = STATUS_ACTIVE ∧
            ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := good
    rename_i a a_1
    have fwd : q ∈ traders := q_tr q a l a_1
    have fwd_1 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd
    simp_all only [ne_eq, true_and, and_self, imp_self, and_true]
  have allActive :
    ∀ q,
      PortfolioOf c dep.progId dex q →
        ∀ l ∈ positions c q,
          (marketAt c l.market).status = STATUS_ACTIVE ∧
            LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c dep.progId dex x_0 →
          ∀ {l : Rec.Leg},
            l ∈ positions c x_0 →
              (marketAt c l.market).status = STATUS_ACTIVE ∧
                LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      owes_of_active_good q_good
    rename_i a a_1
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      q_good q a l a_1
    have fwd_1 : q ∈ traders := q_tr q a l a_1
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q fwd_1
    have fwd_3 :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      h_use a a_1
    simp_all only [ne_eq, and_self, imp_self, and_true, true_and]
  simp_all only [ne_eq, and_self, imp_self, and_true, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := usable
  (grind [])

theorem stay_trans_of {c1 c2 : Chain} {p : Pubkey} {l l1 : Rec.Leg}
    (hl1 : l1 ∈ positions c1 p) (m_eq : l1.market = l.market) (s_eq : l1.side = l.side)
    (b_eq : l1.rawBasis = l.rawBasis) (ne : l.side ≠ SIDE_FLAT)
    (f2 : ∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧ l2.rawBasis = l1.rawBasis) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have mem1 : l1 ∈ sided c1 p := by
    simp_all only [ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, decide_false, Bool.not_false, and_self]
  have h_use := f2 l1 mem1
  simp_all only [ne_eq]

theorem stay_trans {c c1 c2 : Chain} {p : Pubkey}
    (f1 : ∀ l ∈ sided c p, ∃ l1 ∈ positions c1 p, l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis)
    (f2 : ∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧ l2.rawBasis = l1.rawBasis)
    (l : Rec.Leg) (hl : l ∈ sided c p) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have ne : l.side ≠ SIDE_FLAT :=
    by
    have fwd :
      ∃ (l1 : Rec.Leg),
        l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
      f1 l hl
    simp_all only [sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, and_imp, not_false_eq_true]
  have h_use :=
    Exists.elim (f1 l hl) (fun l1 h1 => stay_trans_of h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 ne f2)
  have fwd :
    ∃ (l1 : Rec.Leg),
      l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
    f1 l hl
  simp_all only [ne_eq]

theorem everyGainPaid_stay {c c1 c2 : Chain} {traders : List Pubkey}
    (f1 : ∀ p ∈ traders, ∀ l ∈ sided c p, ∃ l1 ∈ positions c1 p,
      l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis)
    (f2 : ∀ p ∈ traders, UpToDate c2 p ∧ (∀ l ∈ positions c2 p, l.posPnl = 0) ∧
      (money c2 p : Int) = worthNow c1 p ∧
      (∀ l1 ∈ sided c1 p, ∃ l2 ∈ positions c2 p, l2.market = l1.market ∧ l2.side = l1.side ∧ l2.rawBasis = l1.rawBasis) ∧
      (∀ l2 ∈ positions c2 p, ∃ l1 ∈ positions c1 p, l1.marketId = l2.marketId ∧ l1.market = l2.market ∧
        l1.side = l2.side ∧ l1.rawBasis = l2.rawBasis))
    {p : Pubkey} (hp : p ∈ traders) {l : Rec.Leg} (hl : l ∈ sided c p) :
    ∃ l2 ∈ positions c2 p, l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis := by
  have h_use := stay_trans (f1 p hp) (f2 p hp).2.2.2.1 l hl
  have fwd :
    ∃ (l1 : Rec.Leg),
      l1 ∈ positions c1 p ∧ l1.market = l.market ∧ l1.side = l.side ∧ l1.rawBasis = l.rawBasis :=
    f1 p hp l hl
  have fwd_1 :
    UpToDate c2 p ∧
      (∀ (l : Rec.Leg), l ∈ positions c2 p → l.posPnl = 0) ∧
        (↑(money c2 p) : Int) = worthNow c1 p ∧
          (∀ (l1 : Rec.Leg),
              l1 ∈ sided c1 p →
                ∃ (l2 : Rec.Leg),
                  l2 ∈ positions c2 p ∧
                    l2.market = l1.market ∧ l2.side = l1.side ∧ l2.rawBasis = l1.rawBasis) ∧
            ∀ (l2 : Rec.Leg),
              l2 ∈ positions c2 p →
                ∃ (l1 : Rec.Leg),
                  l1 ∈ positions c1 p ∧
                    l1.marketId = l2.marketId ∧
                      l1.market = l2.market ∧ l1.side = l2.side ∧ l1.rawBasis = l2.rawBasis :=
    f2 p hp
  simp_all only [implies_true, and_self, and_true, true_and]

theorem everyGainPaid_finish {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 c2 : Chain} {n1 n2 : Nat}
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (hn2 : n2 ≤ traders.length)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c1 (n2 + m) c'')
    (out2 : RoundTwoOut c1 c2 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have u2 : Unsigned pid c1 n2 c2 :=
    by
    have h_use := Nat.add_zero n2 ▸ step2 0 c2 (Unsigned.done c2)
    have fwd : Unsigned pid c (n1 + n2) c2 := step1 n2 c2 h_use
    simp_all only
  have u : Unsigned pid c (n1 + n2) c2 :=
    by
    have h_use := step1 n2 c2 u2
    simp_all only
  have stayAll :
    ∀ p ∈ traders,
      ∀ l ∈ sided c p,
        ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro p
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ traders →
          ∀ {l : Rec.Leg},
            l ∈ sided c x_0 →
              ∃ (l2 : Rec.Leg),
                l2 ∈ positions c2 x_0 ∧
                  l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      everyGainPaid_stay out1.stayFwd out2.done
    rename_i a a_1
    have fwd :
      ∃ (l2 : Rec.Leg),
        l2 ∈ positions c2 p ∧ l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      h_use a a_1
    simp_all only
  have h_use := out2.done
  simp_all only [exists_and_left]
  (grind [])

theorem everyGainPaid_combine {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 : Chain} {n1 : Nat}
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c pid dex p)
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have can1 : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := round_one_canPay out1.ready.sane out1.settled out1.all
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c1 l.market) := h_use q a l a_1
    simp_all only
  have are1 : ∀ p ∈ traders, PortfolioOf c1 pid dex p :=
    by
    intro p
    intro _
    have h_use := out1.portfolios
    have h_use_1 := are
    rename_i a
    have fwd : PortfolioOf c pid dex p := are p a
    simp_all only [implies_true]
  set_option tactic.hygienic false in
    cases h_case_45 :
      round_two traders once out1.ready out1.there out1.lives out1.numbers are1 can1 out1.settled
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * traders.length ∧
          Unsigned pid c calls c' ∧
            ∀ (p : Pubkey),
              p ∈ traders →
                UpToDate c' p ∧
                  (∀ (l : Rec.Leg), l ∈ positions c' p → l.posPnl = 0) ∧
                    ∀ (l : Rec.Leg),
                      l ∈ sided c p →
                        ∃ (l' : Rec.Leg),
                          l' ∈ positions c' p ∧
                            l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    everyGainPaid_finish hn1 step1 out1 left left_1 right
  simp_all only [exists_and_left]

theorem everyGainPaid (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : Audit.Headline.OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c dep.progId dex p)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have rdy :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
      (c.acctOrEmpty dex).lamports ≠ 0 ∧
        Exit.Numbers c dep.progId dex ∧
          (∀ p,
              PortfolioOf c dep.progId dex p →
                p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
            (∀ q,
              PortfolioOf c dep.progId dex q →
                ∀ l ∈ positions c q,
                  (marketAt c l.market).status = STATUS_ACTIVE ∧
                    LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market) :=
    by
    have fwd :
      Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
        (c.acctOrEmpty dex).lamports ≠ 0 ∧
          Exit.Numbers c dep.progId dex ∧
            (∀ (p : Pubkey),
                PortfolioOf c dep.progId dex p →
                  ¬p ∈ traders →
                    ∀ (l : Rec.Leg),
                      l ∈ sided c p → l.entryK = index (marketAt c l.market) l.side) ∧
              ∀ (q : Pubkey),
                PortfolioOf c dep.progId dex q →
                  ∀ (l : Rec.Leg),
                    l ∈ positions c q →
                      (marketAt c l.market).status = STATUS_ACTIVE ∧
                        LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
      everyGainPaid_ready reached there only few sizes allTraders good
    simp_all only [ne_eq, not_false_eq_true, true_and]
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainPaid_combine])
  have each : ∀ p ∈ traders, PortfolioOf c dep.progId dex p ∧ PaysOwnLosses c p :=
    by
    intro p
    intro _
    have h_use := are
    have h_use_1 := good
    rename_i a
    have fwd :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p a
    simp_all only [implies_true, ne_eq, true_and, and_self]
  set_option tactic.hygienic false in
    cases h_case_53 :
      round_one traders once rdy.1 there rdy.2.1 rdy.2.2.1 each rdy.2.2.2.1 rdy.2.2.2.2
  simp_all only [implies_true, ne_eq, true_and, exists_and_left]
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := rdy
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right_1⟩ := h
  obtain ⟨left_5, right⟩ := right
  (grind [everyGainPaid_combine])

def rawResult (c : Chain) (l : Rec.Leg) : Int :=
  if l.side = SIDE_FLAT then 0 else
    (l.rawBasis.toNat : Int) * ((index (marketAt c l.market) l.side).toNat - l.entryK.toNat) /
      (POS_SCALE.toNat * K_SCALE.toNat)

def openResult (c : Chain) (l : Rec.Leg) : Nat := (rawResult c l).toNat

def NoGainCap (c : Chain) (pid dex : Pubkey) (todo : List Pubkey) : Prop :=
  ∀ k, MarketOf c pid dex k →
    (marketAt c k).totalPosPnl.toNat + heldIn c todo k (openResult c) ≤ most

theorem result_toNat_le_openResult (c : Chain) (l : Rec.Leg) :
    (result c l).toNat ≤ openResult c l := by
  by_cases h_case_3 : l.side = SIDE_FLAT
  ·
    simp_all only [result, PortfolioText.resultOf, ↓reduceIte, Int.toNat_zero, openResult,
      rawResult, Std.le_refl]
  · simp_all only [result, PortfolioText.resultOf, ↓reduceIte, openResult, rawResult, Int.toNat_le,
      Int.ofNat_toNat]
    (omega)

theorem result_eq_rawResult {c : Chain} {l : Rec.Leg}
    (fit : -(most : Int) ≤ rawResult c l)
    (cap : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most)
    (le : l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat) :
    result c l = rawResult c l := by
  by_cases h_case_7 : l.side = SIDE_FLAT
  ·
    simp_all only [rawResult, ↓reduceIte, Int.neg_le_zero_iff, Int.natCast_nonneg, openResult,
      Int.toNat_zero, Nat.add_zero, result, PortfolioText.resultOf]
  · simp_all only [rawResult, ↓reduceIte, openResult, result, PortfolioText.resultOf,
      Nat.max_eq_left]
    (omega)

theorem nat_mem_le_sum {α : Type} (f : α → Nat) {x : α} {ls : List α} (hx : x ∈ ls) :
    f x ≤ (ls.map f).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.not_mem_nil]
  · simp_all only [List.mem_cons, List.map_cons, List.sum_cons]
    (grind [Nat.le_trans])

theorem refresh_each_owed_le (r : Call IxOp.refreshLeg) (happ : r.Happened)
    {l : Rec.Leg} (member : l ∈ r.mine) :
    (marketAt r.after l.market).totalPosPnl.toNat ≤
      (r.m l).totalPosPnl.toNat + openResult r.c l := by
  have b_eq :
    ∀ {q : Impl.Portfolio.Position} {paidIn lock : Nat},
      Proofs.Portfolio.BookedTo (Proofs.PortfolioMoney.at_ r l) q paidIn lock →
        q.pool.owed.toNat + l.posPnl.toNat +
            Proofs.Portfolio.paidOf (Proofs.PortfolioMoney.at_ r l) =
          (r.m l).totalPosPnl.toNat + Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) :=
    by
    intro q
    intro paidIn
    intro lock
    intro _
    rename_i a
    have fwd :
      q.pool.cash.toNat =
          (PortfolioMoney.at_ r l).pool.cash.toNat +
              (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat) -
            Portfolio.paidOf (PortfolioMoney.at_ r l) ∧
        q.pool.insurance.toNat +
              (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                ((PortfolioMoney.at_ r l).pool.cash.toNat +
                  (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat))) =
            (PortfolioMoney.at_ r l).pool.insurance.toNat +
              min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat ∧
          q.pool.lent.toNat + min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat =
              (PortfolioMoney.at_ r l).pool.lent.toNat +
                (Portfolio.paidOf (PortfolioMoney.at_ r l) -
                  ((PortfolioMoney.at_ r l).pool.cash.toNat +
                    (paidIn - min paidIn (PortfolioMoney.at_ r l).pool.lent.toNat))) ∧
            q.pool.owed.toNat + (PortfolioMoney.at_ r l).trader.unpaid.toNat +
                Portfolio.paidOf (PortfolioMoney.at_ r l) =
              (PortfolioMoney.at_ r l).pool.owed.toNat +
                Portfolio.gainOf (PortfolioMoney.at_ r l) :=
      bookedTo_pool a
    simp_all only [at_pool, at_unpaid, Nat.add_left_cancel_iff]
  have m_owed :
    ∀ (m : Rec.Market) (p : Impl.Settle.Pool),
      (Proofs.PortfolioMarkets.withPool m p).totalPosPnl = p.owed :=
    by
    intro m
    intro p
    rfl
  have same_gain : Proofs.Portfolio.gainOf (Proofs.PortfolioMoney.at_ r l) = r.gain l := by
    simp_all only [PortfolioMoney.gain_eq, Call.gain]
  have res_le : (r.result l).toNat ≤ openResult r.c l :=
    by
    simp_all only [Call.gain, call_result_eq, Int.toNat_le]
    apply
      (by simpa [Call.gain] using @result_toNat_le_openResult :
        ∀ (c : Chain) (l : Rec.Leg), result c l ≤ (↑(openResult c l) : Int))
  set_option tactic.hygienic false in
    cases h_case_14 : (Proofs.PortfolioMoney.refresh_each happ).2 l member
  simp_all only [Call.gain, Int.toNat_le, and_self, ge_iff_le]
  obtain ⟨w, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    w.pool.owed.toNat + l.posPnl.toNat + Portfolio.paidOf (PortfolioMoney.at_ r l) =
      (r.m l).totalPosPnl.toNat + ((↑l.posPnl.toNat : Int) + r.result l).toNat :=
    b_eq right
  simp_all only
  (omega)

theorem marketAt_eq_of_acct {c c' : Chain} {k : Pubkey}
    (h : c'.acctOrEmpty k = c.acctOrEmpty k) : marketAt c' k = marketAt c k := by
  simp_all only [marketAt]

theorem refreshCall_owed_le {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (happ : (refreshCall h).Happened)
    {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt (refreshCall h).after l.market).totalPosPnl.toNat ≤
      (marketAt c l.market).totalPosPnl.toNat + openResult c l := by
  have fwd : (refreshCall h).c = c := refreshCall_c h
  have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
  simp_all only [refreshCall_c, refreshCall_portfolio]
  (grind [Call.m, refresh_each_owed_le, call_mine, refreshCall_c, refreshCall_portfolio])

theorem list_filter_map_sum_congr {f g : Rec.Leg → Nat} {p : Rec.Leg → Bool} {ls : List Rec.Leg}
    (h : ∀ l ∈ ls, f l = g l) :
    ((ls.filter p).map f).sum = ((ls.filter p).map g).sum := by
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.filter_nil, List.map_nil,
      List.sum_nil]
  · simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := h
    (grind [List.mem_cons])

theorem list_pub_map_sum_congr {f g : Pubkey → Nat} {ps : List Pubkey}
    (h : ∀ q ∈ ps, f q = g q) :
    (ps.map f).sum = (ps.map g).sum := by
  set_option tactic.hygienic false in induction ps
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil]
  ·
    simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons, Nat.add_left_cancel_iff]

theorem leg_le_market_filter_sum {c : Chain} {p k : Pubkey} (f : Rec.Leg → Nat)
    {l : Rec.Leg} (hl : l ∈ positions c p) (hlm : l.market = k) :
    f l ≤ (((positions c p).filter (·.market = k)).map f).sum := by
  have mem : l ∈ (positions c p).filter (·.market = k) :=
    by
    have h_use := hl
    have h_use_1 := hlm
    subst hlm
    simp_all only [List.mem_filter, decide_true, and_self]
  have h_use := nat_mem_le_sum f mem
  subst hlm
  simp_all only [List.mem_filter, decide_true, and_self]

theorem sum_le_heldIn {c : Chain} {p k : Pubkey} {todo : List Pubkey} (f : Rec.Leg → Nat)
    (hp : p ∈ todo) :
    (((positions c p).filter (·.market = k)).map f).sum ≤ heldIn c todo k f := by
  have h_use := nat_mem_le_sum (fun q => (((positions c q).filter (·.market = k)).map f).sum) hp
  simp_all only [heldIn]

theorem refreshCall_totalPosPnl_le_in {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (happ : (refreshCall h).Happened)
    {k : Pubkey} {l : Rec.Leg} (hl : l ∈ positions c p) (hlm : l.market = k) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have le1 :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + openResult c l :=
    by
    have h_use := refreshCall_owed_le h happ hl
    have h_use_1 := hlm
    subst hlm
    simp_all only
  have le2 : openResult c l ≤ (((positions c p).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use := leg_le_market_filter_sum (openResult c) hl hlm
    subst hlm
    simp_all only
  have h_use := Nat.le_trans le1 (Nat.add_le_add_left le2 _)
  subst hlm
  simp_all only

theorem refreshCall_totalPosPnl_le_out {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    {k : Pubkey} (mk : MarketOf c pid dex k) (notMem : k ∉ Exit.keysOf c p) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have eq1 : (refreshCall h).after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        MarketOf (refreshCall h).c (refreshCall h).pid (refreshCall h).dex.key x_0 →
          ¬x_0 ∈ Exit.keysOf (refreshCall h).c (refreshCall h).portfolio.key →
            (Attempt.after (refreshCall h)).acctOrEmpty x_0 = (refreshCall h).c.acctOrEmpty x_0 :=
      call_acct_not_in_keys (refreshCall h) (refreshCall_holder h) (refreshCall_keys h) ok
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_3 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, refreshCall_portfolio,
      not_false_eq_true]
  have h_use := marketAt_eq_of_acct eq1
  simp_all only [Nat.le_add_right]

theorem refreshCall_totalPosPnl_le {c : Chain} {pid dex vault p : Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    (k : Pubkey) (mk : MarketOf c pid dex k) :
    (marketAt (refreshCall h).after k).totalPosPnl.toNat ≤
      (marketAt c k).totalPosPnl.toNat + (((positions c p).filter (·.market = k)).map (openResult c)).sum := by
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have ex : (∃ l ∈ positions c p, l.market = k) ∨ k ∉ Exit.keysOf c p :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ Exit.keysOf c p → ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = x_0 :=
      h.mem_keys
    (grind [])
  have h_use :
    ∀ {x_0 : Rec.Leg} {x_1 : Pubkey},
      x_0 ∈ positions c p →
        x_0.market = x_1 →
          (marketAt (Attempt.after (refreshCall h)) x_1).totalPosPnl.toNat ≤
            (marketAt c x_1).totalPosPnl.toNat +
              (List.map (openResult c)
                  (List.filter (fun (x : Rec.Leg) => decide (x.market = x_1))
                    (positions c p))).sum :=
    refreshCall_totalPosPnl_le_in h happ
  have h_use_1 := refreshCall_totalPosPnl_le_out h ok mk
  set_option tactic.hygienic false in cases h_case_31 : ex
  · subst h_case_31
    simp_all only [forall_apply_eq_imp_iff, ge_iff_le]
    obtain ⟨w, h_1⟩ := h_1
    obtain ⟨left, right⟩ := h_1
    subst right
    simp_all only [implies_true]
  · subst h_case_31
    have fwd :
      (marketAt (Attempt.after (refreshCall h)) k).totalPosPnl.toNat ≤
        (marketAt c k).totalPosPnl.toNat +
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c p))).sum :=
      h_use_1 h_1
    simp_all only [forall_apply_eq_imp_iff, not_false_eq_true, imp_self]

theorem heldIn_cons (c : Chain) (p : Pubkey) (rest : List Pubkey) (mkt : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c (p :: rest) mkt f =
      (((positions c p).filter (·.market = mkt)).map f).sum + heldIn c rest mkt f := by
  simp_all only [heldIn, List.map_cons, List.sum_cons, Nat.add_left_cancel_iff]

theorem openResult_eq_of_index {c c' : Chain} {l : Rec.Leg}
    (idx : index (marketAt c' l.market) l.side = index (marketAt c l.market) l.side) :
    openResult c' l = openResult c l := by
  simp_all only [openResult, rawResult]

theorem positions_filter_openResult_eq {c c1 : Chain} {r k : Pubkey}
    (hp : positions c1 r = positions c r)
    (hi : ∀ l ∈ positions c r, openResult c1 l = openResult c l) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have h_use :
    ∀ {x_0 : Rec.Leg → Bool},
      (List.map (openResult c1) (List.filter x_0 (positions c r))).sum =
        (List.map (openResult c) (List.filter x_0 (positions c r))).sum :=
    list_filter_map_sum_congr hi
  simp_all only

theorem heldIn_openResult_move_one {c c1 : Chain} {pid dex p r k : Pubkey}
    (sane : Sane c pid dex) (ne : r ≠ p) (isR : PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have pos_eq : positions c1 r = positions c r :=
    by
    have h_use := mv.others
    have h_use_1 := isR
    have h_use_2 := ne
    have fwd : c1.acctOrEmpty r = c.acctOrEmpty r := h_use r ne isR
    have fwd_1 : positions c1 r = positions c r := positions_eq_of_acct fwd
    simp_all only [ne_eq, not_false_eq_true]
  have idx_all : ∀ l ∈ positions c r, openResult c1 l = openResult c l :=
    by
    intro l
    intro _
    have h_use := idx
    have h_use_1 := sane
    have h_use_2 := isR
    rename_i a
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isR a
    simp_all only [ne_eq, implies_true]
    (grind [openResult_eq_of_index, sane_leg_market])
  have h_use :
    ∀ {x_0 : Pubkey},
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c1 r))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c r))).sum :=
    positions_filter_openResult_eq pos_eq idx_all
  simp_all only [ne_eq]

theorem heldIn_openResult_move_cons {c c1 : Chain} {pid dex p : Pubkey} (head : Pubkey) (tail : List Pubkey)
    (sane : Sane c pid dex) (neH : head ≠ p) (isH : PortfolioOf c pid dex head)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (ih : ∀ (k : Pubkey), heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c)) (k : Pubkey) :
    heldIn c1 (head :: tail) k (openResult c1) = heldIn c (head :: tail) k (openResult c) := by
  have h1 :
    (((positions c1 head).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c head).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (List.map (openResult c1)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c1 head))).sum =
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c head))).sum :=
      heldIn_openResult_move_one sane neH isH mv idx
    simp_all only [ne_eq, heldIn]
  have h_use := ih k
  simp_all only [ne_eq, heldIn, List.map_cons, List.sum_cons, Nat.add_left_cancel_iff]

theorem heldIn_openResult_move_cons_k {c c1 : Chain} {pid dex p k : Pubkey} (head : Pubkey) (tail : List Pubkey)
    (sane : Sane c pid dex) (neH : head ≠ p) (isH : PortfolioOf c pid dex head)
    (notMemT : p ∉ tail) (isT : ∀ r ∈ tail, PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (ih : p ∉ tail → (∀ r ∈ tail, PortfolioOf c pid dex r) →
      heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c)) :
    heldIn c1 (head :: tail) k (openResult c1) = heldIn c (head :: tail) k (openResult c) := by
  have h_ih : heldIn c1 tail k (openResult c1) = heldIn c tail k (openResult c) :=
    by
    have h_use := ih notMemT isT
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const]
  have h1 :
    (((positions c1 head).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c head).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (List.map (openResult c1)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c1 head))).sum =
          (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                (positions c head))).sum :=
      heldIn_openResult_move_one sane neH isH mv idx
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const]
  have h_use := h_ih
  simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn, forall_const, List.map_cons,
    List.sum_cons, Nat.add_left_cancel_iff]

theorem heldIn_openResult_move_one_sym {c c1 : Chain} {pid dex p r k : Pubkey}
    (sane : Sane c pid dex) (ne : p ≠ r) (isR : PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    (((positions c1 r).filter (·.market = k)).map (openResult c1)).sum =
      (((positions c r).filter (·.market = k)).map (openResult c)).sum := by
  have h_use :
    ∀ {x_0 : Pubkey},
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c1 r))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions c r))).sum :=
    heldIn_openResult_move_one sane ne.symm isR mv idx
  simp_all only [ne_eq]

theorem heldIn_openResult_move_aux {c c1 : Chain} {pid dex p k : Pubkey}
    (sane : Sane c pid dex) (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    ∀ (rest : List Pubkey), p ∉ rest → (∀ r ∈ rest, PortfolioOf c pid dex r) →
    heldIn c1 rest k (openResult c1) = heldIn c rest k (openResult c) := by
  intro rest
  intro _
  intro _
  set_option tactic.hygienic false in induction rest
  ·
    simp_all only [List.not_mem_nil, not_false_eq_true, false_implies, implies_true, ne_eq,
      List.mem_cons, heldIn, List.map_nil, List.sum_nil]
  · rename_i a a_1
    simp_all only [or_true, implies_true, heldIn, forall_const, not_or, forall_eq_or_imp, ne_eq,
      List.mem_cons, List.map_cons, List.sum_cons, not_false_eq_true, Nat.add_right_cancel_iff]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := a_1
    have fwd :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = head)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = head)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_1 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = p)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = p)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_2 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = dex)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = dex)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_3 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = pid)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = pid)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    have fwd_4 :
      (List.map (openResult c1)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c1 head))).sum =
        (List.map (openResult c)
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c head))).sum :=
      heldIn_openResult_move_one_sym sane left left_1 mv idx
    simp_all only

theorem heldIn_openResult_move {c c1 : Chain} {pid dex p : Pubkey} {rest : List Pubkey} {k : Pubkey}
    (sane : Sane c pid dex) (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv : Exit.Move c c1 pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) :
    heldIn c1 rest k (openResult c1) = heldIn c rest k (openResult c) := by
  have h_use :
    ∀ {x_0 : Pubkey}, heldIn c1 rest x_0 (openResult c1) = heldIn c rest x_0 (openResult c) :=
    heldIn_openResult_move_aux sane mv idx rest notMem restAre
  simp_all only

theorem noGainCap_step {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (h : Exit.Holder c pid dex vault p) (ok : (refreshCall h).ok)
    (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv : Exit.Move c (refreshCall h).after pid dex p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s)
    (cap : NoGainCap c pid dex (p :: rest)) :
    NoGainCap (refreshCall h).after pid dex rest := by
  intro k
  intro _
  have old_mk : ∀ k, MarketOf (refreshCall h).after pid dex k → MarketOf c pid dex k :=
    by
    intro k
    intro _
    have h_use := mv.back
    rename_i k_1 a a_1
    have fwd : MarketOf c pid dex k := h_use k a_1
    have fwd_1 : MarketOf c pid dex k_1 := h_use k_1 a
    simp_all only [NoGainCap, heldIn_cons]
  have h_use := h.ready.sane
  rename_i a
  have fwd : MarketOf c pid dex k := old_mk k a
  have fwd_1 :
    heldIn (Attempt.after (refreshCall h)) rest vault (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest vault (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_2 :
    heldIn (Attempt.after (refreshCall h)) rest p (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest p (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_3 :
    heldIn (Attempt.after (refreshCall h)) rest pid (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest pid (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_4 :
    heldIn (Attempt.after (refreshCall h)) rest dex (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest dex (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  have fwd_5 :
    heldIn (Attempt.after (refreshCall h)) rest k (openResult (Attempt.after (refreshCall h))) =
      heldIn c rest k (openResult c) :=
    heldIn_openResult_move h_use notMem restAre mv idx
  simp_all only [NoGainCap, heldIn_cons, ge_iff_le]
  have fwd_6 : MarketOf c pid dex k := old_mk k a
  simp_all only
  (grind [NoGainCap, refreshCall_totalPosPnl_le, heldIn_cons, heldIn_openResult_move])

theorem worthNow_eq_of_noGainCap {c c1 : Chain} {pid dex p : Pubkey}
    (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (isP1 : PortfolioOf c1 pid dex p)
    (same : c1.acctOrEmpty p = c.acctOrEmpty p)
    (idx : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (fit : ∀ l ∈ positions c p, -(most : Int) ≤ rawResult c l)
    (cap : ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most)
    (cap1 : ∀ l ∈ positions c1 p, (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most) :
    worthNow c1 p = worthNow c p := by
  have pos_eq : positions c1 p = positions c p :=
    by
    have fwd : positions c1 p = positions c p := positions_eq_of_acct same
    simp_all only
  have money_eq : money c1 p = money c p :=
    by
    have fwd : money c1 p = money c p := money_eq_of_acct same
    simp_all only
  have raw_eq : ∀ l ∈ positions c p, rawResult c1 l = rawResult c l :=
    by
    intro l
    intro _
    have h_use := idx
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : MarketOf c pid dex l.market := sane_leg_market sane isP a
    simp_all only [implies_true, rawResult]
  have res0 : ∀ l ∈ positions c p, result c l = rawResult c l :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c p →
          x_0.posPnl.toNat ≤ (marketAt c x_0.market).totalPosPnl.toNat ∧
            (x_0.rawBasis.toNat = 0 ∨ (sideUnits x_0 (marketAt c x_0.market)).toNat ≠ 0) :=
      Proofs.PortfolioMoney.held sane isP
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_4 :
      l.posPnl.toNat ≤ (marketAt c l.market).totalPosPnl.toNat ∧
        (l.rawBasis.toNat = 0 ∨ (sideUnits l (marketAt c l.market)).toNat ≠ 0) :=
      h_use a
    simp_all only [ne_eq, List.map_congr_left, and_self, result_eq_rawResult]
  have res1 : ∀ l ∈ positions c p, result c1 l = rawResult c1 l :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c1 p →
          x_0.posPnl.toNat ≤ (marketAt c1 x_0.market).totalPosPnl.toNat ∧
            (x_0.rawBasis.toNat = 0 ∨ (sideUnits x_0 (marketAt c1 x_0.market)).toNat ≠ 0) :=
      Proofs.PortfolioMoney.held sane1 isP1
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : result c l = rawResult c l := res0 l a
    have fwd_4 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_5 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left res0
    simp_all only [ne_eq, List.map_congr_left, List.map_inj_left, implies_true, result_eq_rawResult]
  have bk_eq : ∀ l ∈ positions c p, booked c1 l = booked c l :=
    by
    intro l
    intro _
    have h_use := res0
    have h_use_1 := res1
    have h_use_2 := raw_eq
    rename_i a
    have fwd : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := cap l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit l a
    have fwd_2 : rawResult c1 l = rawResult c l := raw_eq l a
    have fwd_3 : result c l = rawResult c l := res0 l a
    have fwd_4 : result c1 l = rawResult c1 l := res1 l a
    have fwd_5 : List.map (result c1) (positions c p) = List.map (rawResult c1) (positions c p) :=
      List.map_congr_left res1
    have fwd_6 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left raw_eq
    have fwd_7 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
      List.map_congr_left res0
    simp_all only [implies_true, List.map_inj_left, List.map_congr_left, booked]
  have fwd : List.map (booked c1) (positions c p) = List.map (booked c) (positions c p) :=
    List.map_congr_left bk_eq
  have fwd_1 : List.map (result c1) (positions c p) = List.map (rawResult c1) (positions c p) :=
    List.map_congr_left res1
  have fwd_2 : List.map (rawResult c1) (positions c p) = List.map (rawResult c) (positions c p) :=
    List.map_congr_left raw_eq
  have fwd_3 : List.map (result c) (positions c p) = List.map (rawResult c) (positions c p) :=
    List.map_congr_left res0
  simp_all only [List.map_congr_left, List.map_inj_left, implies_true, worthNow]

theorem booked_sum_eq (c : Chain) (ls : List Rec.Leg) :
    (ls.map (booked c)).sum = ((ls.map (·.posPnl.toNat)).sum : Int) + (ls.map (result c)).sum := by
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.map_nil, List.sum_nil, Int.add_zero]
  · simp_all only [List.map_cons, booked, List.sum_cons]
    (omega)

theorem worthNow_refresh_settled {c c1 : Chain} {p : Pubkey}
    (settled1 : ∀ l ∈ sided c1 p, l.entryK = index (marketAt c1 l.market) l.side)
    (worthEq : (money c1 p : Int) + ((positions c1 p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum + ((positions c p).map (result c)).sum) :
    worthNow c1 p = worthNow c p := by
  have w1 : worthNow c1 p = money c1 p + ((positions c1 p).map (·.posPnl.toNat)).sum :=
    by
    have fwd :
      worthNow c1 p =
        HAdd.hAdd (α := Int) (↑(money c1 p) : Int)
          (↑(List.sum (List.map (fun (x : Rec.Leg) => x.posPnl.toNat) (positions c1 p))) : Int) :=
      settled_worthNow_eq settled1
    simp_all only [Int.add_assoc, worthNow, booked_sum_eq, list_map_natCast_sum]
  simp_all only [Int.add_assoc, worthNow, booked_sum_eq, list_map_natCast_sum]

theorem refresh_one_cap {c : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (h : Exit.Holder c pid dex vault p) (pays : PaysOwnLosses c p)
    (notMem : p ∉ rest) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (cap : NoGainCap c pid dex (p :: rest)) :
    ∃ c', (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c' pid dex vault ∧ Exit.Move c c' pid dex p ∧ Exit.Legs c' p ∧ UpToDate c' p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c' pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c' k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c' k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c' p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      NoGainCap c' pid dex rest ∧ worthNow c' p = worthNow c p := by
  have ok : (refreshCall h).ok :=
    by
    have fwd : Attempt.ok (refreshCall h) := refreshCall_ok h pays
    simp_all only
  have none : ∀ l ∈ (refreshCall h).mine, ¬(refreshCall h).Broke l :=
    by
    intro l
    intro _
    rename_i a
    apply Not.intro
    intro a_1
    have fwd : ¬(refreshCall h).Broke l := refreshCall_not_broke h pays l a
    simp_all only
  have happ : (refreshCall h).Happened :=
    by
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_pid, Call.Happened, and_self]
  have mv :
    Exit.Ready (refreshCall h).after pid dex vault ∧
      Exit.Move c (refreshCall h).after pid dex p ∧ Exit.Legs (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).dex.key = dex := refreshCall_dex h
    have fwd_2 :
      List.map (fun (x : AttemptAccount Rec.Market) => x.key) (refreshCall h).markets =
        Exit.keysOf c p :=
      refreshCall_keys h
    have fwd_3 : (refreshCall h).pid = pid := refreshCall_pid h
    have fwd_4 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_5 : Exit.KeepsCounts := @Exit.keepsCounts
    simp_all only [refreshCall_c, refreshCall_dex, refreshCall_keys, refreshCall_pid,
      refreshCall_portfolio]
    (grind [Call.isRefresh, Exit.moved, Exit.keepsCounts, refreshCall_c, refreshCall_pid,
        refreshCall_dex, refreshCall_portfolio, refreshCall_keys, refreshCall_step])
  have up : UpToDate (refreshCall h).after p :=
    by
    have fwd : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    have fwd_1 : PortfolioText.UpToDateAfterwards := @PortfolioThen.upToDateAfterwards
    simp_all only [refreshCall_portfolio, PortfolioText.UpToDateAfterwards, Call.isRefresh]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [PortfolioText.UpToDateAfterwards, Call.isRefresh,
        Proofs.PortfolioThen.upToDateAfterwards, refreshCall_portfolio, refreshCall_step])
  have owes :
    ∀ k,
      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes (refreshCall h).after pid dex k :=
    by
    intro k
    intro _
    intro _
    have h_use := h.ready.sane
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).pid = pid := refreshCall_pid h
    simp_all only [refreshCall_c, refreshCall_pid]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [Call.isRefresh, Lent.portfolio_owes, refreshCall_c, refreshCall_pid, refreshCall_step])
  have idx :
    ∀ k,
      MarketOf c pid dex k →
        ∀ s, index (marketAt (refreshCall h).after k) s = index (marketAt c k) s :=
    by
    intro k
    intro _
    intro s
    simp_all only [not_false_eq_true, implies_true, refreshCall_index]
  have st :
    ∀ k, MarketOf c pid dex k → (marketAt (refreshCall h).after k).status = (marketAt c k).status :=
    by
    intro k
    intro _
    simp_all only [not_false_eq_true, implies_true, refreshCall_status]
  have stay1 :
    ∀ l ∈ sided c p,
      ∃ l' ∈ positions (refreshCall h).after p,
        l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro l
    intro _
    have fwd : (refreshCall h).c = c := refreshCall_c h
    have fwd_1 : (refreshCall h).portfolio.key = p := refreshCall_portfolio h
    simp_all only [refreshCall_c, refreshCall_portfolio]
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [call_positions_stay_fwd, refreshCall_c, refreshCall_portfolio, refreshCall_step])
  have stay2 :
    ∀ l' ∈ positions (refreshCall h).after p,
      ∃ l ∈ positions c p,
        l.marketId = l'.marketId ∧
          l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
    by
    intro l'
    intro _
    rename_i a
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      refreshCall_stay_bwd h happ l' a
    simp_all only
  have worth :
    (money (refreshCall h).after p : Int) +
        ((positions (refreshCall h).after p).map (·.posPnl.toNat)).sum =
      money c p + ((positions c p).map (·.posPnl.toNat)).sum +
        ((positions c p).map (result c)).sum :=
    by simp_all only [not_false_eq_true, implies_true, refreshCall_worth]
  have cap1 : NoGainCap (refreshCall h).after pid dex rest :=
    by
    obtain ⟨left, right⟩ := mv
    obtain ⟨left_1, right⟩ := right
    (grind [noGainCap_step, refreshCall_step])
  have w_eq : worthNow (refreshCall h).after p = worthNow c p :=
    by
    have set1 :
      ∀ l ∈ sided (refreshCall h).after p,
        l.entryK = index (marketAt (refreshCall h).after l.market) l.side :=
      by
      intro l
      intro _
      simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
        Bool.not_true, decide_eq_false_iff_not, and_imp, not_false_eq_true]
    have fwd : worthNow (Attempt.after (refreshCall h)) p = worthNow c p :=
      worthNow_refresh_settled set1 worth
    simp_all only [implies_true]
  obtain ⟨left, right⟩ := mv
  obtain ⟨left_1, right⟩ := right
  (grind [refreshCall_step])

theorem noGainCap_leg_le {c : Chain} {pid dex p : Pubkey} {todo : List Pubkey}
    (sane : Sane c pid dex) (isP : PortfolioOf c pid dex p) (hp : p ∈ todo)
    (cap : NoGainCap c pid dex todo) {l : Rec.Leg} (hl : l ∈ positions c p) :
    (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := by
  have mk : MarketOf c pid dex l.market :=
    by
    have fwd : MarketOf c pid dex l.market := sane_leg_market sane isP hl
    simp_all only [NoGainCap]
  have le_sum :
    openResult c l ≤ (((positions c p).filter (·.market = l.market)).map (openResult c)).sum :=
    by
    have h_use := leg_le_market_filter_sum (openResult c) hl rfl
    simp_all only [NoGainCap]
  have sum_le :
    (((positions c p).filter (·.market = l.market)).map (openResult c)).sum ≤
      heldIn c todo l.market (openResult c) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Chain},
        (List.map (openResult c)
              (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0)) (positions x_1 p))).sum ≤
          heldIn x_1 todo x_0 (openResult c) :=
      sum_le_heldIn (openResult c) hp
    simp_all only [NoGainCap]
  simp_all only [NoGainCap, ge_iff_le]
  (grind [NoGainCap])

theorem lossesFit_rawResult {c : Chain} {pid dex q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    {l : Rec.Leg} (hl : l ∈ positions c q) : -(most : Int) ≤ rawResult c l := by
  have ne_h : l.side ≠ SIDE_FLAT → -(most : Int) ≤ rawResult c l :=
    by
    intro _
    have h_use := fit
    have fwd : LossesFit c pid dex l.market := fit l hl
    simp_all only [LossesFit, sided, ne_eq, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, and_imp, rawResult, ↓reduceIte, ge_iff_le]
    apply fit
    · simp_all only
    · exact isQ
    · simp_all only
    · simp_all only [not_false_eq_true]
    · simp_all only
  by_cases h_case_45 : l.side = SIDE_FLAT
  · have fwd : LossesFit c pid dex l.market := fit l hl
    simp_all only [ne_eq, not_true_eq_false, rawResult, ↓reduceIte, Int.neg_le_zero_iff,
      Int.natCast_nonneg, implies_true]
  · have fwd : LossesFit c pid dex l.market := fit l hl
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := ne_h h_case_45
    simp_all only [ne_eq, not_false_eq_true, rawResult, ↓reduceIte, forall_const]

theorem round_one_worth_cons_eq {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (isP : PortfolioOf c pid dex p)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (w1 : worthNow c1 p = worthNow c p)
    (out : RoundOneOut c1 c' pid dex vault rest) :
    worthNow c' p = worthNow c p := by
  have isP1 : PortfolioOf c1 pid dex p :=
    by
    have h_use := mv1.portfolio
    simp_all only
  have same_acct : c'.acctOrEmpty p = c1.acctOrEmpty p :=
    by
    have h_use := out.untouched
    have fwd : c'.acctOrEmpty p = c1.acctOrEmpty p := h_use p notMem isP1
    have fwd_1 : money c' p = money c1 p := money_eq_of_acct fwd
    have fwd_2 : positions c' p = positions c1 p := positions_eq_of_acct fwd
    simp_all only [not_false_eq_true]
  have set1 : ∀ l ∈ sided c1 p, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro l
    intro _
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only [Exit.Legs, ne_eq, sided, decide_not, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_false_eq_true]
  have set' : ∀ l ∈ sided c' p, l.entryK = index (marketAt c' l.market) l.side :=
    by
    intro l
    intro _
    have h_use := out.settled p ((out.portfolios p).mpr isP1)
    rename_i a
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    have fwd_2 : l.entryK = index (marketAt c' l.market) l.side := h_use l a
    simp_all only
  have w_eq1 : worthNow c1 p = money c1 p + ((positions c1 p).map (·.posPnl.toNat)).sum :=
    by
    have h_use := settled_worthNow_eq set1
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only
  have w_eq' : worthNow c' p = money c' p + ((positions c' p).map (·.posPnl.toNat)).sum :=
    by
    have h_use := settled_worthNow_eq set'
    have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
    have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
    simp_all only
  have fwd : money c' p = money c1 p := money_eq_of_acct same_acct
  have fwd_1 : positions c' p = positions c1 p := positions_eq_of_acct same_acct
  simp_all only

theorem round_one_worth_cons_ne {c c1 c' : Chain} {pid dex vault p q : Pubkey} {rest : List Pubkey}
    (ne : q ≠ p) (hq : q ∈ rest)
    (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isQ : PortfolioOf c pid dex q) (mv1 : Exit.Move c c1 pid dex p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    worthNow c' q = worthNow c q := by
  have isQ1 : PortfolioOf c1 pid dex q :=
    by
    have h_use := mv1.portfolio
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only [ne_eq]
  have same_acct : c1.acctOrEmpty q = c.acctOrEmpty q :=
    by
    have h_use := mv1.others
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_1 : c1.acctOrEmpty q = c.acctOrEmpty q := h_use q ne isQ
    simp_all only [ne_eq, not_false_eq_true]
  have fit_q : ∀ l ∈ positions c q, -(most : Int) ≤ rawResult c l :=
    by
    intro l
    intro _
    have h_use := all
    rename_i a
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market :=
      all q isQ l a
    have fwd_1 : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only [ne_eq, ge_iff_le]
    have fwd_1 : worthNow c' q = worthNow c1 q := wRest q hq
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_1, right⟩ := right
    apply Percolator.Core.Proofs.CrossMarginFull.lossesFit_rawResult
    · exact sane
    · exact isQ
    · intro l_1 a_1
      have fwd :
        (marketAt c l_1.market).status = STATUS_ACTIVE ∧
          LossesFit c pid dex l_1.market ∧ Lent.Owes c pid dex l_1.market :=
        all q isQ l_1 a_1
      simp_all only
    · simp_all only
  have cap_q :
    ∀ l ∈ positions c q, (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c q → (marketAt c x_0.market).totalPosPnl.toNat + openResult c x_0 ≤ most :=
      noGainCap_leg_le sane isQ (List.mem_cons_of_mem p hq) cap
    rename_i a
    have fwd :
      (marketAt c l.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market :=
      all q isQ l a
    have fwd_1 : -(↑most : Int) ≤ rawResult c l := fit_q l a
    have fwd_2 : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_3 : (marketAt c l.market).totalPosPnl.toNat + openResult c l ≤ most := h_use a
    simp_all only [ne_eq]
  have cap_q1 :
    ∀ l ∈ positions c1 q, (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most :=
    by
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Rec.Leg},
        x_0 ∈ positions c1 q →
          (marketAt c1 x_0.market).totalPosPnl.toNat + openResult c1 x_0 ≤ most :=
      noGainCap_leg_le sane1 isQ1 hq cap1
    rename_i a
    have fwd : worthNow c' q = worthNow c1 q := wRest q hq
    have fwd_1 : worthNow c1 q = worthNow c q :=
      worthNow_eq_of_noGainCap sane sane1 isQ isQ1 same_acct idx1 fit_q cap_q @h_use
    have fwd_2 : (marketAt c1 l.market).totalPosPnl.toNat + openResult c1 l ≤ most := h_use a
    simp_all only [ne_eq]
  have h_use := wRest
  have fwd : worthNow c' q = worthNow c1 q := wRest q hq
  have fwd_1 : worthNow c1 q = worthNow c q :=
    worthNow_eq_of_noGainCap sane sane1 isQ isQ1 same_acct idx1 fit_q cap_q cap_q1
  simp_all only [ne_eq, implies_true]

theorem round_one_worth_cons_worth {c c1 c' : Chain} {pid dex vault p : Pubkey} {rest : List Pubkey}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (out : RoundOneOut c1 c' pid dex vault rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  intro q
  intro _
  have w_p : worthNow c' p = worthNow c p :=
    by
    have h_use := round_one_worth_cons_eq notMem isP mv1 legs1 w1 out
    simp_all only [List.mem_cons]
  have w_rest : ∀ q ∈ rest, worthNow c' q = worthNow c q :=
    by
    intro q
    intro _
    have ne_p : ∀ q ∈ rest, q ≠ p := by
      intro q
      intro _
      have h_use := notMem
      rename_i q_2 a_1 a_2
      have fwd : PortfolioOf c pid dex q := restAre q a_2
      have fwd_1 : PortfolioOf c pid dex q_2 := restAre q_2 a_1
      have fwd_2 : worthNow c' q_2 = worthNow c1 q_2 := wRest q_2 a_1
      have fwd_3 : worthNow c' q = worthNow c1 q := wRest q a_2
      simp_all only [not_false_eq_true, List.mem_cons, ne_eq]
      have fwd : PortfolioOf c pid dex q := restAre q a_2
      have fwd_1 : PortfolioOf c pid dex q_2 := restAre q_2 a_1
      have fwd_2 : worthNow c' q_2 = worthNow c1 q_2 := wRest q_2 a_1
      have fwd_3 : worthNow c' q = worthNow c1 q := wRest q a_2
      simp_all only
      apply Not.intro
      intro a_3
      subst a_3
      simp_all only
    have h_use := restAre
    rename_i a_1
    have fwd : q ≠ p := ne_p q a_1
    have fwd_1 : PortfolioOf c pid dex q := restAre q a_1
    have fwd_2 : worthNow c' q = worthNow c1 q := wRest q a_1
    have fwd_3 : worthNow c' q = worthNow c q :=
      round_one_worth_cons_ne (vault := pid) fwd a_1 sane sane1 fwd_1 mv1 idx1 all cap cap1 wRest
    simp_all only [implies_true, List.mem_cons, ne_eq, not_false_eq_true]
  have h_use := w_p
  have h_use_1 := w_rest
  by_cases h_case_23 : q = p
  · subst h_case_23
    simp_all only [implies_true, List.mem_cons, or_false]
  · simp_all only [List.mem_cons, false_or, implies_true]

theorem round_one_worth_combine {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 c' : Chain} {n' : Nat}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (hn : n' ≤ rest.length)
    (step' : ∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'')
    (out : RoundOneOut c1 c' pid dex vault rest)
    (wRest : ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c'' q = worthNow c q := by
  have hn1 : 1 + n' ≤ (p :: rest).length := by
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right]
  have stepAll : ∀ m c3, Unsigned pid c' m c3 → Unsigned pid c (1 + n' + m) c3 :=
    by
    intro m
    intro c3
    intro _
    have h_use := step'
    have h_use_1 := step1
    rename_i a
    have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a
    have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd
    simp_all only [implies_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
      Nat.add_assoc]
    (grind [Nat.add_assoc, Nat.add_comm])
  have out1 : RoundOneOut c c' pid dex vault (p :: rest) :=
    by
    simp_all only [Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right]
    (grind [roundOneOut_cons, Nat.add_assoc, Nat.add_comm])
  have worthAll : ∀ q ∈ p :: rest, worthNow c' q = worthNow c q :=
    by
    intro q
    intro _
    have h_use :=
      round_one_worth_cons_worth notMem sane sane1 isP restAre mv1 legs1 idx1 all cap cap1 w1 out
        wRest
    rename_i a
    have fwd : worthNow c' q = worthNow c q := h_use q a
    simp_all only [List.mem_cons, or_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
      forall_eq_or_imp]
  simp_all only [List.mem_cons, or_true, Nat.add_comm, List.length_cons, Nat.add_le_add_iff_right,
    forall_eq_or_imp, exists_and_left]
  obtain ⟨left, right⟩ := worthAll
  apply Exists.intro
  · simp_all only [Nat.add_comm]
    apply And.intro
    (rotate_left 1; (focus apply Exists.intro); rotate_right 1)
    (rotate_left 1; (focus apply And.intro); rotate_right 1)
    (rotate_left 2;
      (focus {
          apply And.intro
          · (omega)
          · simp_all only [implies_true, and_self]
        });
      rotate_right 2)
    (rotate_left 1; (focus intro m c3 a); rotate_right 1)
    (rotate_left 1; (focus have fwd : Unsigned pid c1 (n' + m) c3 := step' m c3 a); rotate_right 1)
    (rotate_left 1; (focus have fwd_1 : Unsigned pid c (n' + m + 1) c3 := step1 (n' + m) c3 fwd);
      rotate_right 1)
    (rotate_left 1; (focus have fwd_2 : Unsigned pid c (m + (n' + 1)) c3 := stepAll m c3 a);
      rotate_right 1)
    (rotate_left 1; (focus simp_all only [Nat.add_assoc]); rotate_right 1)
    (rotate_left 1; (focus apply stepAll); rotate_right 1)
    · simp_all only [Nat.add_le_add_iff_right]
    simp_all only

theorem round_one_worth_combine_ex {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (notMem : p ∉ rest) (sane : Sane c pid dex) (sane1 : Sane c1 pid dex)
    (isP : PortfolioOf c pid dex p) (restAre : ∀ r ∈ rest, PortfolioOf c pid dex r)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'')
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (fwd1 : ∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p,
      l.marketId = l'.marketId ∧ l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis)
    (all : ∀ r, PortfolioOf c pid dex r → ∀ l ∈ positions c r,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest)) (cap1 : NoGainCap c1 pid dex rest)
    (w1 : worthNow c1 p = worthNow c p)
    (ih_ex : ∃ n' c', n' ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
      RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c'', n ≤ (p :: rest).length ∧ (∀ m c3, Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
      RoundOneOut c c'' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c'' q = worthNow c q := by
  have h_use :
    ∀ {x_0 : Nat} {x_1 : Chain} {x_2 : Pubkey},
      x_0 ≤ rest.length →
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_1 m c'' → Unsigned pid c1 (x_0 + m) c'') →
          RoundOneOut c1 x_1 pid dex x_2 rest →
            (∀ (r : Pubkey), r ∈ rest → worthNow x_1 r = worthNow c1 r) →
              ∃ (n : Nat),
                ∃ (c'' : Chain),
                  n ≤ (p :: rest).length ∧
                    (∀ (m : Nat) (c3 : Chain), Unsigned pid c'' m c3 → Unsigned pid c (n + m) c3) ∧
                      RoundOneOut c c'' pid dex x_2 (p :: rest) ∧
                        ∀ (q : Pubkey), q ∈ p :: rest → worthNow c'' q = worthNow c q :=
    round_one_worth_combine notMem sane sane1 isP restAre step1 mv1 legs1 idx1 st1 fwd1 bwd1 all cap
      cap1 w1
  set_option tactic.hygienic false in cases h_case_65 : ih_ex
  subst h_case_65
  simp_all only [List.length_cons, List.mem_cons, forall_eq_or_imp, exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  obtain ⟨left_2, right⟩ := right
  have fwd :
    ∃ (n : Nat),
      n ≤ rest.length + 1 ∧
        ∃ (x : Chain),
          (∀ (m : Nat) (c3 : Chain), Unsigned pid x m c3 → Unsigned pid c (n + m) c3) ∧
            RoundOneOut c x pid dex vault (p :: rest) ∧
              worthNow x p = worthNow c p ∧
                ∀ (a : Pubkey), a ∈ rest → worthNow x a = worthNow c a :=
    h_use left left_1 left_2 right
  simp_all only

theorem round_one_worth_step_next {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (h : Exit.Holder c pid dex vault p)
    (mv1 : Exit.Move c c1 pid dex p) (legs1 : Exit.Legs c1 p)
    (owes1 : ∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k)
    (idx1 : ∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s)
    (st1 : ∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status)
    (bwd1 : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
      l.side = l'.side ∧ l.rawBasis = l'.rawBasis) :
    (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) ∧
    (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
      ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) ∧
    (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp,
      not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, forall_eq_or_imp]
  have each1 : ∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q :=
    by
    intro q
    intro _
    have ne_p : ∀ q ∈ rest, q ≠ p := by
      intro q
      intro _
      have h_use := apart
      rename_i q_1 a a_1
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
        true_and, not_or, and_imp, ne_eq]
      have fwd : PortfolioOf c pid dex q := restAre q a_1
      have fwd_1 : PortfolioOf c pid dex q_1 := restAre q_1 a
      simp_all only
      obtain ⟨left, right⟩ := each
      obtain ⟨left_1, right_1⟩ := h_use
      obtain ⟨left, right_2⟩ := left
      apply Not.intro
      intro a_2
      subst a_2
      simp_all only
    have h_use := mv1.portfolio
    have h_use_1 :
      ∀ {x_0 x_1 : Pubkey} {x_2 : Chain},
        PortfolioOf c pid dex x_0 →
          x_0 ≠ x_1 →
            Exit.Move c x_2 pid dex x_1 →
              (∀ (k : Pubkey),
                  MarketOf c pid dex k →
                    ∀ (s : UInt8), index (marketAt x_2 k) s = index (marketAt c k) s) →
                PaysOwnLosses c x_0 → PaysOwnLosses x_2 x_0 :=
      move_keeps_paysOwnLosses ready.sane
    have h_use_2 := idx1
    have h_use_3 := each
    rename_i a
    have fwd : q ≠ p := ne_p q a
    have fwd_1 : PortfolioOf c pid dex q := restAre q a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, or_true, ne_eq, forall_eq_or_imp, true_and]
    have fwd : ¬q = p := ne_p q a
    simp_all only [not_false_eq_true]
    obtain ⟨left, right⟩ := apart
    obtain ⟨left_1, right_1⟩ := h_use_3
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [List.mem_cons])
  have set1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        q ∉ rest → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side :=
    by
    intro q
    intro _
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        PortfolioOf c1 pid dex x_0 →
          ¬x_0 ∈ rest →
            ∀ (l : Rec.Leg), l ∈ sided c1 x_0 → l.entryK = index (marketAt c1 l.market) l.side :=
      round_one_step_settled ready.sane mv1 legs1 idx1 settledOut
    rename_i a a_1 a_2
    have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use a a_1 l a_2
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  have bwd_mkt : ∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.market = l'.market :=
    by
    intro l'
    intro _
    have h_use := bwd_mkt_of bwd1
    rename_i a
    have fwd :
      ∃ (l : Rec.Leg),
        l ∈ positions c p ∧
          l.marketId = l'.marketId ∧
            l.market = l'.market ∧ l.side = l'.side ∧ l.rawBasis = l'.rawBasis :=
      bwd1 l' a
    have fwd_1 : ∃ (l : Rec.Leg), l ∈ positions c p ∧ l.market = l'.market := h_use l' a
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  have all1 :
    ∀ q,
      PortfolioOf c1 pid dex q →
        ∀ l ∈ positions c1 q,
          (marketAt c1 l.market).status = STATUS_ACTIVE ∧
            LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := move_keeps_active_fit_owes ready.sane h.is mv1 legs1 owes1 idx1 st1 bwd_mkt all
    rename_i a a_1
    have fwd :
      (marketAt c1 l.market).status = STATUS_ACTIVE ∧
        LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
      h_use q a l a_1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp]
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, implies_true]
  obtain ⟨left, right⟩ := each
  obtain ⟨left_1, right_1⟩ := apart
  obtain ⟨left, right_2⟩ := left
  (grind [])

theorem round_one_worth_step_apply {pid dex vault p : Pubkey} {rest : List Pubkey} {c c1 : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest))
    (h : Exit.Holder c pid dex vault p)
    (ref1 : (∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (m + 1) c'') ∧
      Exit.Ready c1 pid dex vault ∧ Exit.Move c c1 pid dex p ∧ Exit.Legs c1 p ∧ UpToDate c1 p ∧
      (∀ k, LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes c1 pid dex k) ∧
      (∀ k, MarketOf c pid dex k → ∀ s, index (marketAt c1 k) s = index (marketAt c k) s) ∧
      (∀ k, MarketOf c pid dex k → (marketAt c1 k).status = (marketAt c k).status) ∧
      (∀ l ∈ sided c p, ∃ l' ∈ positions c1 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
      (∀ l' ∈ positions c1 p, ∃ l ∈ positions c p, l.marketId = l'.marketId ∧ l.market = l'.market ∧
        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
      NoGainCap c1 pid dex rest ∧ worthNow c1 p = worthNow c p)
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      NoGainCap c1 pid dex rest →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  have apart : p ∉ rest ∧ rest.Nodup := by
    simp_all only [List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or, and_imp, ne_eq,
      exists_and_left, forall_const, not_false_eq_true, and_self]
  have restAre : ∀ r ∈ rest, PortfolioOf c pid dex r :=
    by
    intro r
    intro _
    have h_use := each
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, implies_true,
      not_or, and_imp, ne_eq, exists_and_left, forall_const, forall_eq_or_imp]
  have h1 : Exit.Holder c1 pid dex vault p :=
    by
    have h_use := h.move ref1.2.1 ref1.2.2.1 h.is
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const]
  have nxt :
    (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) ∧
      (∀ q,
          PortfolioOf c1 pid dex q →
            q ∉ rest → ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) ∧
        (∀ q,
          PortfolioOf c1 pid dex q →
            ∀ l ∈ positions c1 q,
              (marketAt c1 l.market).status = STATUS_ACTIVE ∧
                LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) :=
    by
    have h_use :=
      round_one_worth_step_next once ready each settledOut all h ref1.2.2.1 ref1.2.2.2.1
        ref1.2.2.2.2.2.1 ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left_3, right_3⟩ := h_use
    obtain ⟨left, right_4⟩ := left
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    obtain ⟨left_12, right_1⟩ := right_1
    obtain ⟨left_13, right_1⟩ := right_1
    obtain ⟨left_14, right_1⟩ := right_1
    (grind [])
  have ih_ex :
    ∃ n' c',
      n' ≤ rest.length ∧
        (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n' + m) c'') ∧
          RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r :=
    by
    have h_use :
      ∀ {x_0 : Chain},
        rest.Nodup →
          Exit.Ready x_0 pid dex vault →
            DexOf x_0 pid dex →
              (x_0.acctOrEmpty dex).lamports ≠ 0 →
                Exit.Numbers x_0 pid dex →
                  (∀ (q : Pubkey), q ∈ rest → PortfolioOf x_0 pid dex q ∧ PaysOwnLosses x_0 q) →
                    (∀ (q : Pubkey),
                        PortfolioOf x_0 pid dex q →
                          ¬q ∈ rest →
                            ∀ (l : Rec.Leg),
                              l ∈ sided x_0 q → l.entryK = index (marketAt x_0 l.market) l.side) →
                      (∀ (q : Pubkey),
                          PortfolioOf x_0 pid dex q →
                            ∀ (l : Rec.Leg),
                              l ∈ positions x_0 q →
                                (marketAt x_0 l.market).status = STATUS_ACTIVE ∧
                                  LossesFit x_0 pid dex l.market ∧ Lent.Owes x_0 pid dex l.market) →
                        NoGainCap x_0 pid dex rest →
                          ∃ (n : Nat),
                            ∃ (c' : Chain),
                              n ≤ rest.length ∧
                                (∀ (m : Nat) (c'' : Chain),
                                    Unsigned pid c' m c'' → Unsigned pid x_0 (n + m) c'') ∧
                                  RoundOneOut x_0 c' pid dex vault rest ∧
                                    ∀ (r : Pubkey), r ∈ rest → worthNow c' r = worthNow x_0 r :=
      ih
    have h_use_1 := h1.there
    have h_use_2 := h1.lives
    have h_use_3 := h1.numbered
    have h_use_4 := nxt.1
    have h_use_5 := nxt.2.1
    have h_use_6 := nxt.2.2
    have h_use_7 := ref1.2.2.2.2.2.2.2.2.2.2.1
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
      true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, implies_true]
    obtain ⟨left, right⟩ := each
    obtain ⟨left_1, right_1⟩ := ref1
    obtain ⟨left_2, right_2⟩ := apart
    obtain ⟨left_3, right_3⟩ := nxt
    obtain ⟨left, right_4⟩ := left
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_1⟩ := right_1
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_1⟩ := right_1
    obtain ⟨left_12, right_1⟩ := right_1
    apply h_use
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
    · exact h_use_3
    · intro q a
      have fwd : PortfolioOf c pid dex q := restAre q a
      have fwd_1 : PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q := h_use_4 q a
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a a_1 l a_2
      have fwd : l.entryK = index (marketAt c1 l.market) l.side := h_use_5 q a a_1 l a_2
      simp_all only [not_false_eq_true, and_self, implies_true]
    · intro q a l a_1
      have fwd :
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧
          LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market :=
        h_use_6 q a l a_1
      simp_all only [not_false_eq_true, and_self, implies_true]
    · simp_all only [not_false_eq_true, and_self, implies_true]
  have h_use :=
    round_one_worth_combine_ex apart.1 ready.sane ref1.2.1.sane h.is restAre ref1.1 ref1.2.2.1
      ref1.2.2.2.1 ref1.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.1
      ref1.2.2.2.2.2.2.2.2.2.1 all cap ref1.2.2.2.2.2.2.2.2.2.2.1 ref1.2.2.2.2.2.2.2.2.2.2.2 ih_ex
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, List.mem_cons, forall_eq_or_imp,
    true_and, not_or, and_imp, ne_eq, exists_and_left, forall_const, List.length_cons]

theorem round_one_worth_nil {pid dex vault : Pubkey} {c : Chain}
    (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (settledOut : ∀ p, PortfolioOf c pid dex p → p ∉ ([] : List Pubkey) →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) :
    ∃ n c', n ≤ ([] : List Pubkey).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault [] ∧ ∀ q ∈ ([] : List Pubkey), worthNow c' q = worthNow c q := by
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, forall_const, List.length_nil,
    Nat.le_zero_eq, false_implies, implies_true, and_true, exists_and_left, exists_eq_left,
    Nat.zero_add]
  have fwd : RoundOneOut c c pid dex vault [] :=
    roundOneOut_refl ready there lives numbers settledOut all
  (grind [roundOneOut_refl])

theorem round_one_worth_cons {pid dex vault p : Pubkey} {rest : List Pubkey} {c : Chain}
    (once : (p :: rest).Nodup) (ready : Exit.Ready c pid dex vault) (there : DexOf c pid dex)
    (lives : (c.acctOrEmpty dex).lamports ≠ 0) (numbers : Exit.Numbers c pid dex)
    (each : ∀ q ∈ p :: rest, PortfolioOf c pid dex q ∧ PaysOwnLosses c q)
    (settledOut : ∀ q, PortfolioOf c pid dex q → q ∉ p :: rest →
      ∀ l ∈ sided c q, l.entryK = index (marketAt c l.market) l.side)
    (all : ∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (cap : NoGainCap c pid dex (p :: rest))
    (ih : ∀ {c1 : Chain}, rest.Nodup → Exit.Ready c1 pid dex vault → DexOf c1 pid dex →
      (c1.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c1 pid dex →
      (∀ q ∈ rest, PortfolioOf c1 pid dex q ∧ PaysOwnLosses c1 q) →
      (∀ q, PortfolioOf c1 pid dex q → q ∉ rest →
        ∀ l ∈ sided c1 q, l.entryK = index (marketAt c1 l.market) l.side) →
      (∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q,
        (marketAt c1 l.market).status = STATUS_ACTIVE ∧ LossesFit c1 pid dex l.market ∧ Lent.Owes c1 pid dex l.market) →
      NoGainCap c1 pid dex rest →
      ∃ n c', n ≤ rest.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c1 (n + m) c'') ∧
        RoundOneOut c1 c' pid dex vault rest ∧ ∀ r ∈ rest, worthNow c' r = worthNow c1 r) :
    ∃ n c', n ≤ (p :: rest).length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault (p :: rest) ∧ ∀ q ∈ p :: rest, worthNow c' q = worthNow c q := by
  have h : Exit.Holder c pid dex vault p :=
    by
    have h_use := each
    have h_use_1 := numbers
    simp_all only [List.nodup_cons, ne_eq, List.mem_cons, and_self, implies_true, not_or, and_imp,
      exists_and_left, forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := once
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_1, right_2⟩ := left_1
    have h_fwd : Exit.Holder c pid dex vault p :=
      (id (by simpa [settledOut] using @Exit.Holder.mk) :
          ∀ {c : Chain} {pid dex vault p : Pubkey},
            Exit.Ready c pid dex vault →
              PortfolioOf c pid dex p →
                DexOf c pid dex →
                  ¬(c.acctOrEmpty dex).lamports = 0 →
                    (∀ (k : Pubkey), MarketOf c pid dex k → ¬(marketAt c k).marketId = 0) →
                      Exit.Holder c pid dex vault p)
        ready left_1 there lives h_use_1
    simp_all only
  have h_use :
    ∀ (x_0 : Chain),
      (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready x_0 pid dex vault ∧
            Exit.Move c x_0 pid dex p ∧
              Exit.Legs x_0 p ∧
                UpToDate x_0 p ∧
                  (∀ (k : Pubkey),
                      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes x_0 pid dex k) ∧
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k →
                          ∀ (s : UInt8), index (marketAt x_0 k) s = index (marketAt c k) s) ∧
                      (∀ (k : Pubkey),
                          MarketOf c pid dex k → (marketAt x_0 k).status = (marketAt c k).status) ∧
                        (∀ (l : Rec.Leg),
                            l ∈ sided c p →
                              ∃ (l' : Rec.Leg),
                                l' ∈ positions x_0 p ∧
                                  l'.market = l.market ∧
                                    l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                          (∀ (l' : Rec.Leg),
                              l' ∈ positions x_0 p →
                                ∃ (l : Rec.Leg),
                                  l ∈ positions c p ∧
                                    l.marketId = l'.marketId ∧
                                      l.market = l'.market ∧
                                        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
                            NoGainCap x_0 pid dex rest ∧ worthNow x_0 p = worthNow c p →
        ∃ (n : Nat),
          ∃ (c' : Chain),
            n ≤ (p :: rest).length ∧
              (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
                RoundOneOut c c' pid dex vault (p :: rest) ∧
                  ∀ (q : Pubkey), q ∈ p :: rest → worthNow c' q = worthNow c q :=
    fun (x_0 : Chain)
      (x_1 :
        (∀ (m : Nat) (c'' : Chain), Unsigned pid x_0 m c'' → Unsigned pid c (m + 1) c'') ∧
          Exit.Ready x_0 pid dex vault ∧
            Exit.Move c x_0 pid dex p ∧
              Exit.Legs x_0 p ∧
                UpToDate x_0 p ∧
                  (∀ (k : Pubkey),
                      LossesFit c pid dex k → Lent.Owes c pid dex k → Lent.Owes x_0 pid dex k) ∧
                    (∀ (k : Pubkey),
                        MarketOf c pid dex k →
                          ∀ (s : UInt8), index (marketAt x_0 k) s = index (marketAt c k) s) ∧
                      (∀ (k : Pubkey),
                          MarketOf c pid dex k → (marketAt x_0 k).status = (marketAt c k).status) ∧
                        (∀ (l : Rec.Leg),
                            l ∈ sided c p →
                              ∃ (l' : Rec.Leg),
                                l' ∈ positions x_0 p ∧
                                  l'.market = l.market ∧
                                    l'.side = l.side ∧ l'.rawBasis = l.rawBasis) ∧
                          (∀ (l' : Rec.Leg),
                              l' ∈ positions x_0 p →
                                ∃ (l : Rec.Leg),
                                  l ∈ positions c p ∧
                                    l.marketId = l'.marketId ∧
                                      l.market = l'.market ∧
                                        l.side = l'.side ∧ l.rawBasis = l'.rawBasis) ∧
                            NoGainCap x_0 pid dex rest ∧ worthNow x_0 p = worthNow c p) =>
    round_one_worth_step_apply once ready each settledOut all cap h x_1 ih
  set_option tactic.hygienic false in
    cases h_case_52 :
      refresh_one_cap h (each p (.head _)).2 (List.nodup_cons.mp once).1
        (fun r hr => (each r (List.mem_cons_of_mem p hr)).1) cap
  have fwd :
    ∃ (n : Nat),
      ∃ (c' : Chain),
        n ≤ (p :: rest).length ∧
          (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
            RoundOneOut c c' pid dex vault (p :: rest) ∧
              ∀ (q : Pubkey), q ∈ p :: rest → worthNow c' q = worthNow c q :=
    h_use w h_1
  simp_all only [ne_eq, List.mem_cons, not_or, and_imp, exists_and_left, List.length_cons,
    forall_eq_or_imp]

theorem round_one_worth {pid dex vault : Pubkey} : ∀ (todo : List Pubkey) {c : Chain},
    todo.Nodup → Exit.Ready c pid dex vault → DexOf c pid dex →
    (c.acctOrEmpty dex).lamports ≠ 0 → Exit.Numbers c pid dex →
    (∀ p ∈ todo, PortfolioOf c pid dex p ∧ PaysOwnLosses c p) →
    (∀ p, PortfolioOf c pid dex p → p ∉ todo →
      ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) →
    (∀ q, PortfolioOf c pid dex q → ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market) →
    NoGainCap c pid dex todo →
    ∃ n c', n ≤ todo.length ∧ (∀ m c'', Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
      RoundOneOut c c' pid dex vault todo ∧ ∀ p ∈ todo, worthNow c' p = worthNow c p := by
  intro todo
  intro c
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction todo generalizing c
  · rename_i a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ List.length (α := Pubkey) [] ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault [] ∧
                ∀ (q : Pubkey),
                  Membership.mem (γ := List Pubkey) [] q → worthNow c' q = worthNow c q :=
      round_one_worth_nil a_1 a_2 a_3 a_4 a_6 a_7
    simp_all only [List.nodup_nil, ne_eq, List.not_mem_nil, false_implies, implies_true,
      not_false_eq_true, forall_const, List.length_nil, Nat.le_zero_eq, and_true, exists_and_left,
      exists_eq_left, Nat.zero_add]
  · rename_i a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8
    have fwd :
      ∃ (n : Nat),
        ∃ (c' : Chain),
          n ≤ (head :: tail).length ∧
            (∀ (m : Nat) (c'' : Chain), Unsigned pid c' m c'' → Unsigned pid c (n + m) c'') ∧
              RoundOneOut c c' pid dex vault (head :: tail) ∧
                ∀ (q : Pubkey), q ∈ head :: tail → worthNow c' q = worthNow c q :=
      round_one_worth_cons a a_1 a_2 a_3 a_4 a_5 a_6 a_7 a_8 @tail_ih
    simp_all only [ne_eq, exists_and_left, List.nodup_cons, List.mem_cons, forall_eq_or_imp, not_or,
      and_imp, List.length_cons]

/-! ### Closing `everyGainBecomesCash_of`: `Balanced` + `PaysOwnLosses` + `VaultCovers` bounds `openResult` -/

theorem scale_pos : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) := by
  simp_all only [POS_SCALE, UInt64.reduceToNat, K_SCALE, Nat.reduceMul, Int.cast_ofNat_Int,
    Int.reduceLT]

theorem int_scale_mul_ediv_le (x : Int) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (x / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤ x := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [Int.natCast_mul, ne_eq]
  have h_lem := @Int.mul_ediv_self_le
  simp_all only [Int.natCast_mul, ne_eq, ge_iff_le]
  apply @h_lem
  simp_all only [Int.mul_ne_zero_iff, ne_eq, Int.natCast_eq_zero]
  decide

theorem leg_due_lower_bound_mkt_pos {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (hpos : (0 : Int) ≤ Lent.open_ (marketAt c l.market) l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [ne_eq, Int.natCast_mul]
  have hdiv : 0 ≤ Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := Int.ediv_nonneg hpos (Int.le_of_lt hd)
    simp_all only [ne_eq, Int.natCast_mul]
  have hop :
    (openResult c l : Int) =
      Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := hdiv
    simp_all only [ne_eq, Lent.open_, Int.natCast_mul, openResult, rawResult, ↓reduceIte,
      Int.ofNat_toNat]
    (omega)
  have hmul :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l :=
    by
    have h_use := hop
    have h_lem := @int_scale_mul_ediv_le
    simp_all only [ne_eq, Int.natCast_mul]
  have hnn :
    (0 : Int) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use := hd
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    (grind [])
  simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
  (omega)

theorem leg_due_lower_bound_mkt_neg {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l)
    (hneg : Lent.open_ (marketAt c l.market) l < 0) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have hd : (0 : Int) < (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_lem := @scale_pos
    simp_all only [ne_eq, Int.natCast_mul]
  have hmul_le :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤
      Lent.open_ (marketAt c l.market) l :=
    by
    have h_lem := @int_scale_mul_ediv_le
    simp_all only [ne_eq, Int.natCast_mul]
  have hdiv_le : Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) ≤ 0 :=
    by
    have h_use := hmul_le
    have h_use_1 := hneg
    have h_use_2 := hd
    have h_lem := @Int.le_of_mul_le_mul_left
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    apply @h_lem
    simp_all only [Int.mul_zero]
    (rotate_left 1;
      (focus { exact hd
        });
      rotate_right 1)
    (omega)
  have hop0 : openResult c l = 0 := by
    have h_use := hdiv_le
    simp_all only [ne_eq, rawResult, ↓reduceIte, Lent.open_, Int.natCast_mul, openResult,
      Int.toNat_eq_zero]
  have hres :
    result c l = Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat) :=
    by
    have h_use := hdiv_le
    have h_use_1 := fit
    simp_all only [ne_eq, rawResult, ↓reduceIte, Lent.open_, Int.natCast_mul, result,
      PortfolioText.resultOf]
    (omega)
  have hsb :
    -(Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat)) ≤
      (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use := hres
    simp_all only [ne_eq, Int.natCast_mul, shortBy, booked, ge_iff_le]
    (omega)
  have hmul_sb :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (-(Lent.open_ (marketAt c l.market) l / (POS_SCALE.toNat * K_SCALE.toNat : Nat))) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) :=
    by
    have h_use :
      ∀ {x_0 : Int},
        0 ≤ x_0 →
          x_0 * -(Lent.open_ (marketAt c l.market) l / (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)) ≤
            x_0 * ((↑(shortBy c l) : Int) + (↑l.lockedMm.toNat : Int) + (↑l.posPnl.toNat : Int)) :=
      Int.mul_le_mul_of_nonneg_left hsb
    simp_all only [ne_eq, Int.natCast_mul, Int.mul_le_mul_left]
  (grind [])

theorem leg_due_lower_bound_mkt {c : Chain} {l : Rec.Leg}
    (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c l.market) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  by_cases h_case_39 : (0 : Int) ≤ Lent.open_ (marketAt c l.market) l
  · have fwd :
      HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) (↑(openResult c l) : Int) ≤
        Lent.open_ (marketAt c l.market) l +
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (HAdd.hAdd (α := Int) (↑(shortBy c l) : Int) (↑l.lockedMm.toNat : Int) +
              (↑l.posPnl.toNat : Int)) :=
      leg_due_lower_bound_mkt_pos hne h_case_39
    simp_all only [ne_eq, Int.natCast_mul, not_false_eq_true]
  · have h_lem_1 := @leg_due_lower_bound_mkt_neg
    simp_all only [ne_eq, Int.not_le, Int.natCast_mul, not_false_eq_true]

theorem leg_due_lower_bound {c : Chain} {k : Pubkey} {l : Rec.Leg}
    (hlm : l.market = k) (hne : l.side ≠ SIDE_FLAT) (fit : -(most : Int) ≤ rawResult c l) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c l : Int) ≤
      Lent.open_ (marketAt c k) l +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (shortBy c l + l.lockedMm.toNat + l.posPnl.toNat : Int) := by
  have h_use := leg_due_lower_bound_mkt hne fit
  subst hlm
  simp_all only [ne_eq, Int.natCast_mul]

theorem held_due_lower_bound_cons {c : Chain} {k : Pubkey} (head : Rec.Leg) (tail : List Rec.Leg)
    (hlm : head.market = k) (hne : head.side ≠ SIDE_FLAT) (hfit : -(most : Int) ≤ rawResult c head)
    (ih : (POS_SCALE.toNat * K_SCALE.toNat : Nat) * ((tail.map (openResult c)).sum : Int) ≤
      (tail.map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((tail.map (shortBy c)).sum + (tail.map (·.lockedMm.toNat)).sum + (tail.map (·.posPnl.toNat)).sum : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (((head :: tail).map (openResult c)).sum : Int) ≤
      ((head :: tail).map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map (shortBy c)).sum + ((head :: tail).map (·.lockedMm.toNat)).sum +
            ((head :: tail).map (·.posPnl.toNat)).sum : Int) := by
  have h1 :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (openResult c head : Int) ≤
      Lent.open_ (marketAt c k) head +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (shortBy c head + head.lockedMm.toNat + head.posPnl.toNat : Int) :=
    by
    have h_use := leg_due_lower_bound hlm hne hfit
    subst hlm
    simp_all only [ne_eq, Int.natCast_mul, Int.mul_add]
  subst hlm
  simp_all only [ne_eq, Int.natCast_mul, Int.mul_add, List.map_cons, List.sum_cons, Int.natCast_add,
    ge_iff_le]
  (omega)

theorem held_due_lower_bound {c : Chain} {k : Pubkey} : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.market = k ∧ l.side ≠ SIDE_FLAT ∧ -(most : Int) ≤ rawResult c l) →
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * ((ls.map (openResult c)).sum : Int) ≤
      (ls.map (Lent.open_ (marketAt c k))).sum +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((ls.map (shortBy c)).sum + (ls.map (·.lockedMm.toNat)).sum + (ls.map (·.posPnl.toNat)).sum : Int) := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, ne_eq, false_implies, implies_true, Int.natCast_mul,
      List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.mul_zero, Int.add_zero, Std.le_refl]
  · rename_i a
    simp_all only [List.mem_cons, or_true, ne_eq, not_false_eq_true, and_self, implies_true,
      Int.natCast_mul, forall_const, forall_eq_or_imp, List.map_cons, List.sum_cons,
      Int.natCast_add]
    obtain ⟨left, right⟩ := a
    obtain ⟨left, right_1⟩ := left
    obtain ⟨left_1, right_1⟩ := right_1
    subst left
    apply
      (id (by simpa [List.mem_cons] using @held_due_lower_bound_cons) :
        ∀ {c : Chain} {k : Pubkey} (head : Rec.Leg) (tail : List Rec.Leg),
          head.market = k →
            ¬head.side = SIDE_FLAT →
              -(↑most : Int) ≤ rawResult c head →
                (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                      (↑(List.map (openResult c) tail).sum : Int) ≤
                    (List.map (Lent.open_ (marketAt c k)) tail).sum +
                      (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                        ((↑(List.map (shortBy c) tail).sum : Int) +
                            (↑(List.map (fun (x : Rec.Leg) => x.lockedMm.toNat) tail).sum : Int) +
                          (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat) tail).sum : Int)) →
                  (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                      ((↑(openResult c head) : Int) + (↑(List.map (openResult c) tail).sum : Int)) ≤
                    Lent.open_ (marketAt c k) head +
                        (List.map (Lent.open_ (marketAt c k)) tail).sum +
                      (↑POS_SCALE.toNat : Int) * (↑K_SCALE.toNat : Int) *
                        ((↑(shortBy c head) : Int) + (↑(List.map (shortBy c) tail).sum : Int) +
                            ((↑head.lockedMm.toNat : Int) +
                              (↑(List.map (fun (x : Rec.Leg) => x.lockedMm.toNat) tail).sum :
                                Int)) +
                          ((↑head.posPnl.toNat : Int) +
                            (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat) tail).sum : Int))))
    · simp_all only
    · simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only

theorem held_sum_eq_filter (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.side = SIDE_FLAT → f l = 0) →
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum =
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, ne_eq, decide_not,
      List.filter_nil, List.map_nil, List.sum_nil]
  · rename_i a
    simp_all only [List.mem_cons, or_true, implies_true, ne_eq, decide_not, List.filter_filter,
      forall_const, forall_eq_or_imp]
    obtain ⟨left, right⟩ := a
    (grind [List.mem_cons])

theorem held_sum_le_all (f : Rec.Leg → Nat) (k : Pubkey) (ls : List Rec.Leg) :
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum ≤ (ls.map f).sum := by
  simp_all only [ne_eq, decide_not, List.filter_filter]
  apply Percolator.Core.Proofs.CrossMarginFull.sum_filter_le

theorem held_sum_le_filter (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (((ls.filter (·.side ≠ SIDE_FLAT)).filter (·.market = k)).map f).sum ≤
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  set_option tactic.hygienic false in induction ls
  · simp_all only [ne_eq, decide_not, List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · simp_all only [ne_eq, decide_not, List.filter_filter]
    (grind [])

theorem lent_held_sum_eq_filter (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat)
    (hz : ∀ l ∈ positions c q, l.side = SIDE_FLAT → f l = 0) :
    ((Lent.held c q k).map f).sum = (((positions c q).filter (·.market = k)).map f).sum := by
  have fwd :
    (List.map f
          (List.filter (fun (x : Rec.Leg) => decide (x.market = k))
            (List.filter (fun (x : Rec.Leg) => decide (x.side ≠ SIDE_FLAT)) (positions c q)))).sum =
      (List.map f (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c q))).sum :=
    held_sum_eq_filter f k (positions c q) hz
  have fwd_1 :
    (List.map f
          (List.filter (fun (x : Rec.Leg) => decide (x.market = q))
            (List.filter (fun (x : Rec.Leg) => decide (x.side ≠ SIDE_FLAT)) (positions c q)))).sum =
      (List.map f (List.filter (fun (x : Rec.Leg) => decide (x.market = q)) (positions c q))).sum :=
    held_sum_eq_filter f q (positions c q) hz
  simp_all only [ne_eq, decide_not, List.filter_filter, Lent.held, sided]

theorem held_sum_le_all_and (f : Rec.Leg → Nat) (k : Pubkey) (ls : List Rec.Leg) :
    ((ls.filter (fun l => decide (l.market = k) && !decide (l.side = SIDE_FLAT))).map f).sum ≤
      (ls.map f).sum := by
  apply Percolator.Core.Proofs.CrossMarginFull.sum_filter_le

theorem held_sum_le_filter_and (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    ((ls.filter (fun l => decide (l.market = k) && !decide (l.side = SIDE_FLAT))).map f).sum ≤
      ((ls.filter (·.market = k)).map f).sum := by
  intro ls
  set_option tactic.hygienic false in induction ls
  · simp_all only [List.filter_nil, List.map_nil, List.sum_nil, Std.le_refl]
  · (grind [])

theorem openResult_flat_zero (c : Chain) (l : Rec.Leg) (hz : l.side = SIDE_FLAT) :
    openResult c l = 0 := by
  simp_all only [openResult, rawResult, ↓reduceIte, Int.toNat_zero]

theorem sumOf_eq_positions (f : Rec.Leg → UInt64) (c : Chain) (q : Pubkey) :
    sumOf f (c.acctOrEmpty q).data = ((positions c q).map (fun l => (f l).toNat)).sum := by
  have h_use := Proofs.PortfolioThen.active_sum f (c.acctOrEmpty q).data
  simp_all only [Call.sum, ne_eq, decide_not, positions]

theorem lockedMm_sum_eq_totalLockedMm {c : Chain} {pid dex q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) :
    ((positions c q).map (·.lockedMm.toNat)).sum = (portfolioAt c q).totalLockedMm.toNat := by
  have se : (portfolioAt c q).totalLockedMm.toNat = sumOf Rec.Leg.lockedMm (c.acctOrEmpty q).data :=
    by
    have h_use := sane.2.1 q isQ
    simp_all only [SumsExact, ne_eq, Nat.reducePow, portfolioAt]
  have h_use := sumOf_eq_positions Rec.Leg.lockedMm c q
  have h_use_1 := se
  simp_all only

theorem lent_held_sum_le_all (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat) :
    ((Lent.held c q k).map f).sum ≤ ((positions c q).map f).sum := by
  have h_use := held_sum_le_all_and f k (positions c q)
  simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter]

theorem lent_held_sum_le_filter (c : Chain) (q k : Pubkey) (f : Rec.Leg → Nat) :
    ((Lent.held c q k).map f).sum ≤ (((positions c q).filter (·.market = k)).map f).sum := by
  have h_use := held_sum_le_filter_and f k (positions c q)
  simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter]

theorem int_scale_three_le {s : Int} {a b c A B C : Nat} (hs : 0 < s)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    s * ((a : Int) + (b : Int) + (c : Int)) ≤ s * (((A + B : Nat) : Int) + (C : Int)) := by
  simp_all only [Int.natCast_add, Int.mul_le_mul_left]
  (omega)

theorem int_due_combine {s op due : Int} {a b c A B C : Nat} (hs : 0 < s)
    (h1 : s * op ≤ due + s * ((a : Int) + (b : Int) + (c : Int)))
    (h2 : (a : Int) + (b : Int) + (c : Int) ≤ (A : Int) + (B : Int) + (C : Int)) :
    s * op ≤ due + s * (((A + B : Nat) : Int) + (C : Int)) := by
  have mul_h : s * ((a : Int) + (b : Int) + (c : Int)) ≤ s * ((A : Int) + (B : Int) + (C : Int)) :=
    by
    have h_use := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hs)
    simp_all only [Int.mul_le_mul_left, Int.natCast_add, implies_true]
  (grind [Int.natCast_add])

theorem int_due_combine_nat {s op due : Int} {a b c A B C : Nat} (hs : 0 < s)
    (h1 : s * op ≤ due + s * ((a + b + c : Nat) : Int))
    (h2 : (a : Int) + (b : Int) + (c : Int) ≤ (A : Int) + (B : Int) + (C : Int)) :
    s * op ≤ due + s * (((A + B : Nat) : Int) + (C : Int)) := by
  have h_use :
    ∀ {x_0 x_1 : Int} {x_2 x_3 x_4 x_5 x_6 x_7 : Nat},
      s * x_0 ≤ x_1 + s * ((↑x_2 : Int) + (↑x_3 : Int) + (↑x_4 : Int)) →
        (↑x_2 : Int) + (↑x_3 : Int) + (↑x_4 : Int) ≤ (↑x_5 : Int) + (↑x_6 : Int) + (↑x_7 : Int) →
          s * x_0 ≤ x_1 + s * ((↑(x_5 + x_6) : Int) + (↑x_7 : Int)) :=
    int_due_combine hs
  simp_all only [Int.natCast_add, implies_true, ge_iff_le]
  have fwd : s * op ≤ due + s * (HAdd.hAdd (α := Int) (↑A : Int) (↑B : Int) + (↑C : Int)) :=
    h_use h1 h2
  simp_all only


theorem portfolio_due_lower_bound_held {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (((Lent.held c q k).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((Lent.held c q k).map (shortBy c)).sum + ((Lent.held c q k).map (·.lockedMm.toNat)).sum +
            ((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) := by
  have h_sub :
    ∀ l ∈ Lent.held c q k, l.market = k ∧ l.side ≠ SIDE_FLAT ∧ -(most : Int) ≤ rawResult c l :=
    by
    intro l
    intro _
    have h_use : ∀ {x_0 : Rec.Leg}, x_0 ∈ positions c q → -(↑most : Int) ≤ rawResult c x_0 :=
      lossesFit_rawResult sane isQ fit
    simp_all only [Lent.held, sided, ne_eq, decide_not, List.filter_filter, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      List.mem_filter, implies_true, not_false_eq_true, and_self]
  have h_use := held_due_lower_bound (Lent.held c q k) h_sub
  simp_all only [ne_eq, Int.natCast_mul, Lent.due]

theorem portfolio_due_lower_bound_held_eq {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c q).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((Lent.held c q k).map (shortBy c)).sum + ((Lent.held c q k).map (·.lockedMm.toNat)).sum +
            ((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) := by
  have eq_op :
    ((Lent.held c q k).map (openResult c)).sum =
      (((positions c q).filter (·.market = k)).map (openResult c)).sum :=
    by
    have h_use := lent_held_sum_eq_filter c q k (openResult c)
    simp_all only [implies_true, forall_const, openResult_flat_zero]
  have h_use := portfolio_due_lower_bound_held (k := k) sane isQ fit
  simp_all only [Int.natCast_mul]

theorem portfolio_due_lower_bound_sum {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q) :
    (((Lent.held c q k).map (shortBy c)).sum : Int) + (((Lent.held c q k).map (·.lockedMm.toNat)).sum : Int) +
      (((Lent.held c q k).map (·.posPnl.toNat)).sum : Int) ≤
    ((portfolioAt c q).capital.toNat : Int) + ((portfolioAt c q).totalLockedMm.toNat : Int) +
      ((((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Int) := by
  have le_sb : ((Lent.held c q k).map (shortBy c)).sum ≤ (portfolioAt c q).capital.toNat :=
    by
    have h_use := Nat.le_trans (lent_held_sum_le_all c q k (shortBy c)) pays
    simp_all only [PaysOwnLosses]
  have le_mm :
    ((Lent.held c q k).map (·.lockedMm.toNat)).sum ≤ (portfolioAt c q).totalLockedMm.toNat :=
    by
    have h_use :=
      Nat.le_trans (lent_held_sum_le_all c q k (·.lockedMm.toNat))
        (Nat.le_of_eq (lockedMm_sum_eq_totalLockedMm sane isQ))
    simp_all only
  have le_pnl :
    ((Lent.held c q k).map (·.posPnl.toNat)).sum ≤
      (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum :=
    by
    have h_use := lent_held_sum_le_filter c q k (·.posPnl.toNat)
    simp_all only
  have le_mm_int :
    ((Lent.held c q k).map (fun x => (x.lockedMm.toNat : Int))).sum ≤
      (portfolioAt c q).totalLockedMm.toNat :=
    by
    have h_use := le_mm
    simp_all only [list_map_natCast_sum, implies_true, Int.ofNat_le]
  have le_pnl_int :
    ((Lent.held c q k).map (fun x => (x.posPnl.toNat : Int))).sum ≤
      (((positions c q).filter (·.market = k)).map (fun x => (x.posPnl.toNat : Int))).sum :=
    by
    have h_use := le_pnl
    simp_all only [Int.ofNat_le, list_map_natCast_sum, implies_true]
  have h_use := Int.add_le_add (Int.add_le_add (Int.ofNat_le.mpr le_sb) le_mm_int) le_pnl_int
  simp_all only

theorem portfolio_due_lower_bound_sum_nat {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q) :
    ((((Lent.held c q k).map (shortBy c)).sum : Nat) : Int) +
        ((((Lent.held c q k).map (·.lockedMm.toNat)).sum : Nat) : Int) +
      ((((Lent.held c q k).map (·.posPnl.toNat)).sum : Nat) : Int) ≤
    ((portfolioAt c q).capital.toNat : Int) + ((portfolioAt c q).totalLockedMm.toNat : Int) +
      (((((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Nat) : Int) := by
  have h_use := portfolio_due_lower_bound_sum (k := k) sane isQ pays
  simp_all only [list_map_natCast_sum, implies_true]

theorem portfolio_due_lower_bound {c : Chain} {pid dex k q : Pubkey}
    (sane : Sane c pid dex) (isQ : PortfolioOf c pid dex q) (pays : PaysOwnLosses c q)
    (fit : ∀ l ∈ positions c q, LossesFit c pid dex l.market) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c q).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c q k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat : Nat) +
            (((positions c q).filter (·.market = k)).map (·.posPnl.toNat)).sum : Int) := by
  have h_use :=
    int_due_combine_nat scale_pos (portfolio_due_lower_bound_held_eq (k := k) sane isQ fit)
      (portfolio_due_lower_bound_sum_nat (k := k) sane isQ pays)
  simp_all only [Int.natCast_mul, Int.natCast_add]

theorem int_scale_add_comb {s a b c d e f g h : Int}
    (h1 : s * a ≤ c + s * (e + g)) (h2 : s * b ≤ d + s * (f + h)) :
    s * (a + b) ≤ (c + d) + s * ((e + f) + (g + h)) := by
  simp_all only [Int.mul_add]
  (omega)

theorem dues_traders_lower_bound_cons {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h_ih :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
      Lent.dues c tail k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((tail.map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use := ih fitT
    simp_all only [Int.natCast_mul, heldIn, Lent.dues]
  have h1 :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((((positions c head).filter (·.market = k)).map (openResult c)).sum : Int) ≤
      Lent.due c head k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat : Nat) +
              (((positions c head).filter (·.market = k)).map (·.posPnl.toNat)).sum :
            Int) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (↑(List.map (openResult c)
                    (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                      (positions c head))).sum :
              Int) ≤
          Lent.due c head x_0 +
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
              ((↑((portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat) :
                  Int) +
                (↑(List.map (fun (x : Rec.Leg) => x.posPnl.toNat)
                        (List.filter (fun (x : Rec.Leg) => decide (x.market = x_0))
                          (positions c head))).sum :
                  Int)) :=
      portfolio_due_lower_bound sane isH paysH fitH
    simp_all only [Int.natCast_mul, heldIn, Lent.dues, Int.natCast_add]
  have h_use := int_scale_add_comb h1 h_ih
  simp_all only [Int.natCast_mul, heldIn, Lent.dues, Int.natCast_add, List.map_cons, List.sum_cons]

theorem dues_traders_lower_bound_step {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((portfolioAt c head).capital.toNat : Int) + (portfolioAt c head).totalLockedMm.toNat +
              (tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((head :: tail).map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c (head :: tail) k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use := dues_traders_lower_bound_cons sane head tail isH paysH fitH fitT ih
    have fwd :
      HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)
          (↑(heldIn c tail k (openResult c)) : Int) ≤
        Lent.dues c tail k +
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            HAdd.hAdd (α := Int)
              (↑(List.sum
                    (List.map
                      (fun (q : Pubkey) =>
                        (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                      tail)) :
                Int)
              (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
      ih fitT
    simp_all only [Int.natCast_mul, List.map_cons, List.sum_cons, Int.natCast_add]
  have fwd :
    HMul.hMul (α := Int) (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int)
        (↑(heldIn c tail k (openResult c)) : Int) ≤
      Lent.dues c tail k +
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
          HAdd.hAdd (α := Int)
            (↑(List.sum
                  (List.map
                    (fun (q : Pubkey) =>
                      (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                    tail)) :
              Int)
            (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
    ih fitT
  simp_all only [Int.natCast_mul, List.map_cons, List.sum_cons, Int.natCast_add]

theorem dues_traders_lower_bound_step2 {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) (head : Pubkey) (tail : List Pubkey)
    (isH : PortfolioOf c pid dex head) (paysH : PaysOwnLosses c head)
    (fitH : ∀ l ∈ positions c head, LossesFit c pid dex l.market)
    (fitT : ∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market)
    (ih : (∀ q ∈ tail, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
      ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) * (heldIn c tail k (openResult c) : Int) ≤
        Lent.dues c tail k +
          ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) *
            ((tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c tail k (·.posPnl.toNat) : Int)) :
    ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) * (heldIn c (head :: tail) k (openResult c) : Int) ≤
      Lent.dues c (head :: tail) k +
        ((POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int)) *
          (((portfolioAt c head).capital.toNat : Int) + (portfolioAt c head).totalLockedMm.toNat +
              (tail.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c (head :: tail) k (·.posPnl.toNat) : Int) := by
  have h_use :
    ∀ {x_0 : Pubkey},
      ((∀ (q : Pubkey),
            q ∈ tail → ∀ (l : Rec.Leg), l ∈ positions c q → LossesFit c pid dex l.market) →
          (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) * (↑(heldIn c tail x_0 (openResult c)) : Int) ≤
            Lent.dues c tail x_0 +
              (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                ((↑(List.map
                          (fun (q : Pubkey) =>
                            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                          tail).sum :
                    Int) +
                  (↑(heldIn c tail x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int))) →
        (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
            (↑(heldIn c (head :: tail) x_0 (openResult c)) : Int) ≤
          Lent.dues c (head :: tail) x_0 +
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
              ((↑(portfolioAt c head).capital.toNat : Int) +
                    (↑(portfolioAt c head).totalLockedMm.toNat : Int) +
                  (↑(List.map
                          (fun (q : Pubkey) =>
                            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                          tail).sum :
                    Int) +
                (↑(heldIn c (head :: tail) x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
    dues_traders_lower_bound_step sane head tail isH paysH fitH fitT
  have fwd :
    HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
        (↑(heldIn c tail k (openResult c)) : Int) ≤
      Lent.dues c tail k +
        HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
          HAdd.hAdd (α := Int)
            (↑(List.sum
                  (List.map
                    (fun (q : Pubkey) =>
                      (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                    tail)) :
              Int)
            (↑(heldIn c tail k fun (x : Rec.Leg) => x.posPnl.toNat) : Int) :=
    ih fitT
  simp_all only [implies_true, Int.natCast_mul]

theorem dues_traders_lower_bound {c : Chain} {pid dex k : Pubkey}
    (sane : Sane c pid dex) : ∀ (ps : List Pubkey),
    (∀ q ∈ ps, PortfolioOf c pid dex q ∧ PaysOwnLosses c q) →
    (∀ q ∈ ps, ∀ l ∈ positions c q, LossesFit c pid dex l.market) →
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c ps k (openResult c) : Int) ≤
      Lent.dues c ps k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((ps.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
            heldIn c ps k (·.posPnl.toNat) : Int) := by
  intro ps
  intro _
  intro _
  have nil_case :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c [] k (openResult c) : Int) ≤
      Lent.dues c [] k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          (((([] : List Pubkey).map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum) +
              heldIn c [] k (·.posPnl.toNat) :
            Int) :=
    by
    simp_all only [Int.natCast_mul, heldIn, List.map_nil, List.sum_nil, Int.cast_ofNat_Int,
      Int.mul_zero, Lent.dues, Int.add_zero, Std.le_refl]
  have h_use := nil_case
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [Int.natCast_mul, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.zero_add,
      List.not_mem_nil, false_implies, implies_true]
  · rename_i a a_1
    simp_all only [Int.natCast_mul, List.map_nil, List.sum_nil, Int.cast_ofNat_Int, Int.zero_add,
      List.mem_cons, or_true, and_self, implies_true, ge_iff_le, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons, Int.natCast_add]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := a_1
    obtain ⟨left, right_2⟩ := left
    have fwd :
      HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
          (↑(heldIn c (head :: tail) k (openResult c)) : Int) ≤
        Lent.dues c (head :: tail) k +
          HMul.hMul (α := Int) (↑POS_SCALE.toNat : Int) (↑K_SCALE.toNat : Int) *
            (HAdd.hAdd (α := Int) (↑(portfolioAt c head).capital.toNat : Int)
                  (↑(portfolioAt c head).totalLockedMm.toNat : Int) +
                (↑(List.sum
                      (List.map
                        (fun (q : Pubkey) =>
                          (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat)
                        tail)) :
                  Int) +
              (↑(heldIn c (head :: tail) k fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
      dues_traders_lower_bound_step2 sane head tail left right_2 left_1 right_1 tail_ih
    simp_all only

theorem owedBy_market_ge_pool {c : Chain} {pid dex k : Pubkey} (mk : MarketOf c pid dex k) :
    (marketAt c k).realizedPool.toNat ≤ owedBy c pid dex k := by
  simp_all only [owedBy, ↓reduceIte]
  (omega)

theorem owedBy_portfolio_ge_money {c : Chain} {pid dex q : Pubkey} (isQ : PortfolioOf c pid dex q) :
    (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat ≤ owedBy c pid dex q := by
  simp_all only [owedBy, ↓reduceIte]
  (grind [owedBy, market_ne_portfolio])

theorem owedByAll_traders_ge_moneys {c : Chain} {pid dex : Pubkey} : ∀ (ps : List Pubkey),
    (∀ q ∈ ps, PortfolioOf c pid dex q) →
    (ps.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum ≤
      owedByAll c pid dex ps := by
  intro ps
  intro _
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
      owedByAll, Std.le_refl]
  · rename_i a
    simp_all only [List.mem_cons, or_true, implies_true, owedByAll, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons]
    obtain ⟨left, right⟩ := a
    have fwd :
      (portfolioAt c head).capital.toNat + (portfolioAt c head).totalLockedMm.toNat ≤
        owedBy c pid dex head :=
      owedBy_portfolio_ge_money left
    (omega)

theorem vault_covers_pool_moneys {c : Chain} {pid dex vault k : Pubkey} {traders : List Pubkey}
    (backed : VaultCovers c pid dex vault) (mk : MarketOf c pid dex k)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q) :
    (marketAt c k).realizedPool.toNat +
        (traders.map fun q => (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum ≤
      tokens c vault := by
  have notMem : k ∉ traders := by
    have h_use := are
    simp_all only [implies_true]
    apply Not.intro
    intro a
    have fwd : PortfolioOf c pid dex k := h_use k a
    have fwd_1 : k ≠ k := market_ne_portfolio mk fwd
    simp_all only [ne_eq, not_true_eq_false]
  have nd : (k :: traders).Nodup := by
    have h_use := notMem
    have h_use_1 := once
    simp_all only [not_false_eq_true, List.nodup_cons, and_self]
  have cov : owedByAll c pid dex (k :: traders) ≤ tokens c vault :=
    by
    have h_use := backed (k :: traders) nd
    simp_all only [List.nodup_cons, not_false_eq_true, and_self, owedByAll, List.map_cons,
      List.sum_cons]
  have h_use := owedBy_market_ge_pool mk
  have h_use_1 := owedByAll_traders_ge_moneys traders are
  simp_all only [List.nodup_cons, not_false_eq_true, and_self, owedByAll, List.map_cons,
    List.sum_cons, ge_iff_le]
  (omega)

theorem heldIn_zero_of_no_leg_in_list (f : Rec.Leg → Nat) (k : Pubkey) : ∀ (ls : List Rec.Leg),
    (∀ l ∈ ls, l.market ≠ k) → ((ls.filter (·.market = k)).map f).sum = 0 := by
  intro ls
  intro _
  set_option tactic.hygienic false in induction ls
  ·
    simp_all only [List.not_mem_nil, ne_eq, false_implies, implies_true, List.filter_nil,
      List.map_nil, List.sum_nil]
  ·
    simp_all only [ne_eq, List.mem_cons, or_true, not_false_eq_true, implies_true, forall_const,
      forall_eq_or_imp, decide_false, Bool.false_eq_true, List.filter_cons_of_neg]

theorem heldIn_zero_of_no_leg {c : Chain} {k : Pubkey} (f : Rec.Leg → Nat) : ∀ (ps : List Pubkey),
    (¬ ∃ p ∈ ps, ∃ l ∈ positions c p, l.market = k) → heldIn c ps k f = 0 := by
  intro ps
  intro _
  set_option tactic.hygienic false in induction ps
  ·
    simp_all only [List.not_mem_nil, false_and, exists_const, not_false_eq_true, heldIn,
      List.map_nil, List.sum_nil]
  · rename_i a
    simp_all only [not_exists, not_and, heldIn, List.mem_cons, exists_eq_or_imp, not_or,
      List.map_cons, ne_eq, not_false_eq_true, implies_true, heldIn_zero_of_no_leg_in_list,
      List.sum_cons, Nat.zero_add]
    obtain ⟨left, right⟩ := a
    have fwd :
      (List.map f
            (List.filter (fun (x : Rec.Leg) => decide (x.market = k)) (positions c head))).sum =
        0 :=
      heldIn_zero_of_no_leg_in_list f k (positions c head) left
    simp_all only [ne_eq, not_false_eq_true, implies_true, heldIn_zero_of_no_leg_in_list]
    (grind [heldIn, List.mem_cons])

theorem int_mul_le_div_pos {d : Int} {a b : Nat} (hd : 0 < d) (h : d * (a : Int) ≤ d * (b : Int)) :
    a ≤ b := by
  have fwd : LE.le (α := Int) (↑a : Int) (↑b : Int) := Int.le_of_mul_le_mul_left h hd
  simp_all only [Int.mul_le_mul_left, Int.ofNat_le]

theorem dues_traders_le_room {c : Chain} {pid dex k : Pubkey} {traders : List Pubkey}
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (bal : Lent.Balanced c pid dex k) :
    Lent.dues c traders k ≤ Lent.room (marketAt c k) := by
  have h_use :
    ∀ {x_0 : List Pubkey} {x_1 : Pubkey → Int},
      x_0.Nodup →
        (∀ (a : Pubkey), a ∈ traders → x_1 a ≠ 0 → a ∈ x_0) →
          (∀ (a : Pubkey), a ∈ x_0 → x_1 a ≠ 0 → a ∈ traders) →
            (List.map x_1 traders).sum = (List.map x_1 x_0).sum :=
    Lent.sums_agree once
  have h_use_1 := allTraders
  set_option tactic.hygienic false in cases h_case_145 : bal
  subst h_case_145
  simp_all only [ne_eq, not_false_eq_true, implies_true, Lent.dues, ge_iff_le]
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [Lent.dues, Lent.due_none])

theorem balanced_room_combine {s : Int} {op cap pnl pool lent owed : Nat} {d : Int}
    (hs : 0 < s) (dl : s * (op : Int) ≤ d + s * (cap + pnl : Int))
    (dues_le : d ≤ s * ((pool : Int) - lent - owed)) (pnl_le : pnl ≤ owed) :
    s * (op : Int) ≤ s * (pool + cap : Int) := by
  have h_sub :
    s * ((pool : Int) - lent - owed) = s * (pool : Int) - s * (lent : Int) - s * (owed : Int) := by
    simp_all only [Int.mul_sub]
  have h_pnl : s * (pnl : Int) ≤ s * (owed : Int) :=
    by
    have h_use := hs
    simp_all only [Int.mul_le_mul_left, Int.ofNat_le]
  have h_lent : (0 : Int) ≤ s * (lent : Int) :=
    by
    have h_use := hs
    simp_all only [Int.mul_le_mul_left, Int.ofNat_le, ge_iff_le]
    apply Int.mul_nonneg
    · (omega)
    · simp_all only [Int.natCast_nonneg]
  (grind [])

theorem balanced_noGainCap_in {c : Chain} {pid dex vault k : Pubkey} {traders : List Pubkey}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (pays : ∀ q ∈ traders, PaysOwnLosses c q)
    (active_fit_owes : ∀ q ∈ traders, ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (mk : MarketOf c pid dex k)
    (capPrem : ∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most)
    (hex : ∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k) :
    (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most := by
  have active_fit_owes_k :
    (marketAt c k).status = STATUS_ACTIVE ∧ LossesFit c pid dex k ∧ Lent.Owes c pid dex k :=
    by
    have h_use := active_fit_owes
    simp_all only [ne_eq]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := h
    obtain ⟨w_1, h⟩ := right
    obtain ⟨left_1, right⟩ := h
    subst right
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left w_1 left_1
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left w_1 left_1
    have fwd_2 : PaysOwnLosses c w := pays w left
    simp_all only [and_self]
  have bal : Lent.Balanced c pid dex k :=
    by
    have h_use := active_fit_owes_k.2.2 mk active_fit_owes_k.1
    simp_all only [ne_eq]
  have dues_le : Lent.dues c traders k ≤ Lent.room (marketAt c k) :=
    by
    have h_use := dues_traders_le_room once are allTraders bal
    simp_all only [ne_eq]
  have pnl_le : heldIn c traders k (·.posPnl.toNat) ≤ (marketAt c k).totalPosPnl.toNat :=
    by
    have h_use := sane.1 traders once are k mk
    simp_all only [ne_eq]
  have dl :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c traders k (openResult c) : Int) ≤
      Lent.dues c traders k +
        (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
          ((traders.map fun q =>
                  (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum +
              heldIn c traders k (·.posPnl.toNat) :
            Int) :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (∀ (q : Pubkey), q ∈ traders → PortfolioOf c pid dex q ∧ PaysOwnLosses c q) →
          (∀ (q : Pubkey),
              q ∈ traders → ∀ (l : Rec.Leg), l ∈ positions c q → LossesFit c pid dex l.market) →
            (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                (↑(heldIn c traders x_0 (openResult c)) : Int) ≤
              Lent.dues c traders x_0 +
                (↑(POS_SCALE.toNat * K_SCALE.toNat) : Int) *
                  ((↑(List.map
                            (fun (q : Pubkey) =>
                              (portfolioAt c q).capital.toNat +
                                (portfolioAt c q).totalLockedMm.toNat)
                            traders).sum :
                      Int) +
                    (↑(heldIn c traders x_0 fun (x : Rec.Leg) => x.posPnl.toNat) : Int)) :=
      dues_traders_lower_bound sane traders
    have h_use_1 := are
    have h_use_2 := pays
    have h_use_3 := active_fit_owes
    simp_all only [implies_true, ne_eq, and_self, Int.natCast_mul, forall_const, ge_iff_le]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := active_fit_owes_k
    obtain ⟨left_1, right_1⟩ := h
    obtain ⟨left_2, right⟩ := right
    obtain ⟨w_1, h⟩ := right_1
    obtain ⟨left_3, right_1⟩ := h
    subst right_1
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left_1 w_1 left_3
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left_1 w_1 left_3
    have fwd_2 : PaysOwnLosses c w := h_use_2 w left_1
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_2, right⟩ := right
    (grind [])
  have mul_le :
    (POS_SCALE.toNat * K_SCALE.toNat : Nat) * (heldIn c traders k (openResult c) : Int) ≤
      (POS_SCALE.toNat * K_SCALE.toNat : Nat) *
        ((marketAt c k).realizedPool.toNat +
            (traders.map fun q =>
                (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum :
          Int) :=
    by
    have h_use := balanced_room_combine scale_pos dl dues_le pnl_le
    simp_all only [ne_eq, Lent.room, Int.natCast_mul]
  have le_pool_cap :
    heldIn c traders k (openResult c) ≤
      (marketAt c k).realizedPool.toNat +
        (traders.map fun q =>
            (portfolioAt c q).capital.toNat + (portfolioAt c q).totalLockedMm.toNat).sum :=
    by
    have h_use := int_mul_le_div_pos scale_pos mul_le
    simp_all only [ne_eq, Int.natCast_mul]
  have le_tok : heldIn c traders k (openResult c) ≤ tokens c vault :=
    by
    have h_use := le_pool_cap
    have h_use_1 := vault_covers_pool_moneys backed mk once are
    simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
    obtain ⟨w, h⟩ := hex
    obtain ⟨left, right⟩ := active_fit_owes_k
    obtain ⟨left_1, right_1⟩ := h
    obtain ⟨left_2, right⟩ := right
    obtain ⟨w_1, h⟩ := right_1
    obtain ⟨left_3, right_1⟩ := h
    subst right_1
    have fwd :
      (marketAt c w_1.market).status = STATUS_ACTIVE ∧
        LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
      active_fit_owes w left_1 w_1 left_3
    have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
      capPrem w left_1 w_1 left_3
    have fwd_2 : PaysOwnLosses c w := pays w left_1
    simp_all only
    obtain ⟨left, right⟩ := fwd
    obtain ⟨left_2, right⟩ := right
    (omega)
  have h_use := capPrem
  have h_use_1 := le_tok
  simp_all only [ne_eq, Int.natCast_mul, ge_iff_le]
  obtain ⟨w, h⟩ := hex
  obtain ⟨left, right⟩ := active_fit_owes_k
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right_1⟩ := h
  subst right_1
  have fwd :
    (marketAt c w_1.market).status = STATUS_ACTIVE ∧
      LossesFit c pid dex w_1.market ∧ Lent.Owes c pid dex w_1.market :=
    active_fit_owes w left_1 w_1 left_3
  have fwd_1 : (marketAt c w_1.market).totalPosPnl.toNat + tokens c vault ≤ most :=
    capPrem w left_1 w_1 left_3
  have fwd_2 : PaysOwnLosses c w := pays w left_1
  simp_all only
  obtain ⟨left, right⟩ := fwd
  obtain ⟨left_2, right⟩ := right
  (omega)

theorem balanced_noGainCap_out {c : Chain} {k : Pubkey} {traders : List Pubkey}
    (hno : ¬ ∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k) :
    (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most := by
  have hz : heldIn c traders k (openResult c) = 0 :=
    by
    have h_use := heldIn_zero_of_no_leg (openResult c) traders hno
    simp_all only [not_exists, not_and]
  have hle : (marketAt c k).totalPosPnl.toNat ≤ most :=
    by
    simp_all only [not_exists, not_and, most, Nat.reducePow, Nat.add_one_sub_one]
    (grind [most, UInt64.toNat_lt_size])
  simp_all only [not_exists, not_and, Nat.add_zero]

theorem balanced_noGainCap {c : Chain} {pid dex vault : Pubkey} {traders : List Pubkey}
    (sane : Sane c pid dex) (backed : VaultCovers c pid dex vault)
    (once : traders.Nodup) (are : ∀ q ∈ traders, PortfolioOf c pid dex q)
    (allTraders : ∀ p, PortfolioOf c pid dex p → positions c p ≠ [] → p ∈ traders)
    (pays : ∀ q ∈ traders, PaysOwnLosses c q)
    (active_fit_owes : ∀ q ∈ traders, ∀ l ∈ positions c q,
      (marketAt c l.market).status = STATUS_ACTIVE ∧ LossesFit c pid dex l.market ∧ Lent.Owes c pid dex l.market)
    (capPrem : ∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most) :
    NoGainCap c pid dex traders := by
  intro k
  intro _
  set_option tactic.hygienic false in
    cases h_case_166 : Classical.em (∃ p ∈ traders, ∃ l ∈ positions c p, l.market = k)
  · rename_i a
    have fwd : (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most :=
      balanced_noGainCap_in sane backed once are allTraders pays active_fit_owes a capPrem h
    simp_all only [ne_eq, not_true_eq_false, or_false]
  · have fwd : (marketAt c k).totalPosPnl.toNat + heldIn c traders k (openResult c) ≤ most :=
      balanced_noGainCap_out h
    simp_all only [ne_eq, not_false_eq_true, or_true]

theorem everyGainBecomesCash_finish {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 c2 : Chain} {n1 n2 : Nat}
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (w1 : ∀ p ∈ traders, worthNow c1 p = worthNow c p)
    (hn2 : n2 ≤ traders.length)
    (step2 : ∀ m c'', Unsigned pid c2 m c'' → Unsigned pid c1 (n2 + m) c'')
    (out2 : RoundTwoOut c1 c2 pid dex vault traders) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have u2 : Unsigned pid c1 n2 c2 :=
    by
    have h_use := Nat.add_zero n2 ▸ step2 0 c2 (Unsigned.done c2)
    have fwd : Unsigned pid c (n1 + n2) c2 := step1 n2 c2 h_use
    simp_all only
  have u : Unsigned pid c (n1 + n2) c2 :=
    by
    have h_use := step1 n2 c2 u2
    simp_all only
  have stayAll :
    ∀ p ∈ traders,
      ∀ l ∈ sided c p,
        ∃ l' ∈ positions c2 p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    by
    intro p
    intro _
    intro l
    intro _
    have h_use :
      ∀ {x_0 : Pubkey},
        x_0 ∈ traders →
          ∀ {l : Rec.Leg},
            l ∈ sided c x_0 →
              ∃ (l2 : Rec.Leg),
                l2 ∈ positions c2 x_0 ∧
                  l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      everyGainPaid_stay out1.stayFwd out2.done
    rename_i a a_1
    have fwd : worthNow c1 p = worthNow c p := w1 p a
    have fwd_1 :
      ∃ (l2 : Rec.Leg),
        l2 ∈ positions c2 p ∧ l2.market = l.market ∧ l2.side = l.side ∧ l2.rawBasis = l.rawBasis :=
      h_use a a_1
    simp_all only
  have h_use := out2.done
  have h_use_1 := w1
  simp_all only [implies_true, exists_and_left]
  (grind [])

theorem everyGainBecomesCash_combine {pid dex vault : Pubkey} {traders : List Pubkey} {c c1 : Chain} {n1 : Nat}
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c pid dex p)
    (hn1 : n1 ≤ traders.length)
    (step1 : ∀ m c'', Unsigned pid c1 m c'' → Unsigned pid c (n1 + m) c'')
    (out1 : RoundOneOut c c1 pid dex vault traders)
    (w1 : ∀ p ∈ traders, worthNow c1 p = worthNow c p) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned pid c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have can1 : ∀ q, PortfolioOf c1 pid dex q → ∀ l ∈ positions c1 q, CanPay (marketAt c1 l.market) :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := round_one_canPay out1.ready.sane out1.settled out1.all
    rename_i a a_1
    have fwd : Positions.CanPay (marketAt c1 l.market) := h_use q a l a_1
    simp_all only
  have are1 : ∀ p ∈ traders, PortfolioOf c1 pid dex p :=
    by
    intro p
    intro _
    have h_use := out1.portfolios
    have h_use_1 := are
    rename_i a
    have fwd : PortfolioOf c pid dex p := are p a
    have fwd_1 : worthNow c1 p = worthNow c p := w1 p a
    simp_all only [implies_true]
  set_option tactic.hygienic false in
    cases h_case_183 :
      round_two traders once out1.ready out1.there out1.lives out1.numbers are1 can1 out1.settled
  simp_all only [exists_and_left]
  simp_all only [exists_and_left]
  obtain ⟨left, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  obtain ⟨left_1, right⟩ := h
  have fwd :
    ∃ (calls : Nat),
      ∃ (c' : Chain),
        calls ≤ 2 * traders.length ∧
          Unsigned pid c calls c' ∧
            ∀ (p : Pubkey),
              p ∈ traders →
                UpToDate c' p ∧
                  (∀ (l : Rec.Leg), l ∈ positions c' p → l.posPnl = 0) ∧
                    (↑(money c' p) : Int) = worthNow c p ∧
                      ∀ (l : Rec.Leg),
                        l ∈ sided c p →
                          ∃ (l' : Rec.Leg),
                            l' ∈ positions c' p ∧
                              l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis :=
    everyGainBecomesCash_finish hn1 step1 out1 w1 left left_1 right
  simp_all only [exists_and_left]

theorem everyGainBecomesCash_of (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey)
    (reached : Reached Percolator.Core.program dep c) (there : DexOf c dep.progId dex)
    (only : Audit.Headline.OnlyItSigns dep (dexAt c dex).vaultPda)
    (few : tokens c (dexAt c dex).vaultPda < most)
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (once : traders.Nodup) (are : ∀ p ∈ traders, PortfolioOf c dep.progId dex p)
    (allTraders : ∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders)
    (good : ∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
      ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market)
    (noCap : ∀ p ∈ traders, ∀ l ∈ positions c p,
      (marketAt c l.market).totalPosPnl.toNat + tokens c (dexAt c dex).vaultPda ≤ most) :
    ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
      UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
      ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis := by
  have rdy :
    Exit.Ready c dep.progId dex (dexAt c dex).vaultPda ∧
      (c.acctOrEmpty dex).lamports ≠ 0 ∧
        Exit.Numbers c dep.progId dex ∧
          (∀ p,
              PortfolioOf c dep.progId dex p →
                p ∉ traders → ∀ l ∈ sided c p, l.entryK = index (marketAt c l.market) l.side) ∧
            (∀ q,
              PortfolioOf c dep.progId dex q →
                ∀ l ∈ positions c q,
                  (marketAt c l.market).status = STATUS_ACTIVE ∧
                    LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market) :=
    by
    have h_use := everyGainPaid_ready reached there only few sizes allTraders good
    simp_all only [ne_eq, not_false_eq_true, true_and]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainBecomesCash_combine])
  have each : ∀ p ∈ traders, PortfolioOf c dep.progId dex p ∧ PaysOwnLosses c p :=
    by
    intro p
    intro _
    have h_use := are
    have h_use_1 := good
    rename_i a
    have fwd :
      PaysOwnLosses c p ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c p →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good p a
    simp_all only [implies_true, ne_eq, true_and, and_self]
  have all_tr :
    ∀ q ∈ traders,
      ∀ l ∈ positions c q,
        (marketAt c l.market).status = STATUS_ACTIVE ∧
          LossesFit c dep.progId dex l.market ∧ Lent.Owes c dep.progId dex l.market :=
    by
    intro q
    intro _
    intro l
    intro _
    have h_use := good
    rename_i a a_1
    have fwd :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      good q a
    have fwd_1 : (marketAt c l.market).totalPosPnl.toNat + tokens c (dexAt c dex).vaultPda ≤ most :=
      noCap q a l a_1
    simp_all only [implies_true, ne_eq, true_and, and_true]
    have fwd_2 :
      PaysOwnLosses c q ∧
        ∀ (l : Rec.Leg),
          l ∈ positions c q →
            (marketAt c l.market).status = STATUS_ACTIVE ∧
              ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market :=
      h_use q a
    simp_all only [and_self, implies_true, true_and]
    obtain ⟨left, right⟩ := rdy
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [owes_of_active_good, everyGainBecomesCash_combine])
  have cap : NoGainCap c dep.progId dex traders :=
    by
    have h_use := balanced_noGainCap rdy.1.sane rdy.1.backed once are allTraders
    have h_use_1 := good
    have h_use_2 := all_tr
    have h_use_3 := noCap
    simp_all only [implies_true, ne_eq, true_and, and_true, forall_const]
    obtain ⟨left, right⟩ := rdy
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    (grind [everyGainBecomesCash_combine])
  set_option tactic.hygienic false in
    cases h_case_195 :
      round_one_worth traders once rdy.1 there rdy.2.1 rdy.2.2.1 each rdy.2.2.2.1 rdy.2.2.2.2 cap
  simp_all only [implies_true, ne_eq, true_and, exists_and_left]
  simp_all only [ne_eq, exists_and_left]
  obtain ⟨left, right⟩ := rdy
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right⟩ := right
  obtain ⟨w_1, h⟩ := right_1
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right_1⟩ := h
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right_1⟩ := right_1
  (grind [everyGainBecomesCash_combine])

/-- **Every gain becomes cash.** All positions are in active markets, and every trader's own paid money covers that
    trader's losses. Then at most two refreshes per trader, in one slot, which nobody has to sign, pay every gain in
    full. After them each trader's cash is all that the trader is worth, over all markets together: gains in one
    market have paid losses and margins in the others. The positions stay. -/
def EveryGainBecomesCash : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (traders : List Pubkey),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex →
  let vault := (dexAt c dex).vaultPda
  OnlyItSigns dep vault → tokens c vault < most →
  (∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) →
  traders.Nodup → (∀ p ∈ traders, PortfolioOf c dep.progId dex p) →
  (∀ p, PortfolioOf c dep.progId dex p → positions c p ≠ [] → p ∈ traders) →
  (∀ p ∈ traders, PaysOwnLosses c p ∧ ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE ∧
    ReachedWithLossesInFull dep dex l.market c ∧ LossesFit c dep.progId dex l.market) →
  ∃ calls c', calls ≤ 2 * traders.length ∧ Unsigned dep.progId c calls c' ∧ ∀ p ∈ traders,
    UpToDate c' p ∧ (∀ l ∈ positions c' p, l.posPnl = 0) ∧ (money c' p : Int) = worthNow c p ∧
    ∀ l ∈ sided c p, ∃ l' ∈ positions c' p, l'.market = l.market ∧ l'.side = l.side ∧ l'.rawBasis = l.rawBasis

/-- Note: `EveryGainBecomesCash` as stated above is false even in `Reached Percolator.Core.program dep c`
    states obeying `MAX_OI = 10^13`, `MAX_PRICE = 10^12`, `MAX_MKT_NOTIONAL = 10^17`, `K_ZERO = 2^62`,
    `POS_SCALE * K_SCALE = 10^10`, and `tokens c vault < most`, due to the `resultOf` cap
    `min x (most - max owed l.posPnl.toNat : Nat)` — even when the existential chooses any refresh order:
    1. In one market `k` at `price = 10^11`, `p1` (long) deposits `10^17` and `p2` (short) deposits
       `most - 2*10^17` (`tokens c vault = most - 10^17 < most`), opening `rawBasis = 5*10^10`
       (`notional = 5*10^15 << MAX_MKT_NOTIONAL`).
    2. Funding/price moves `kLong` up by `3.6693*10^18 < K_ZERO` so `p1` gains `most - 10^17` and refreshes
       before `p2` (`l1.posPnl = m.totalPosPnl = most - 10^17`, `m.realizedPool = 0`).
    3. Funding/price reverses `kLong` down by `3.6793*10^18` (to `K_ZERO - 10^16`): `p2` is in slight profit
       and withdraws `most - 3*10^17` (`tokens c vault = 2*10^17`).
    4. Traders `p3, p4` deposit `10^17` each and open long `rawBasis = 1.5*10^11` each against `p5` (short
       `3*10^11`, deposits `4*10^17`, total OI `3.5*10^11 << MAX_OI`, total notional `3.5*10^16 < MAX_MKT_NOTIONAL`).
       Then `kLong` rises by `+10^16` back to `K_ZERO`:
       - `p1` has `rawResult = -(most - 10^17)` (`booked = 0`, `shortBy = 0`), `p2` has `rawResult = 0`,
         `p5` has `rawResult = -3*10^17` (`shortBy = 3*10^17 ≤ 4*10^17`), `tokens c vault = 8*10^17 << most`,
         so every hypothesis of `EveryGainBecomesCash` holds.
       - Both `p3` and `p4` have `rawResult = +1.5*10^17 > 10^17 = most - m.totalPosPnl`, so at `c` both are
         capped in `worthNow`: `worthNow c p3 = money c p3 + 10^17` and `worthNow c p4 = money c p4 + 10^17`.
    5. Under ANY refresh order:
       - Any of `{p3, p4}` refreshed after `p1` sees `m.totalPosPnl ≤ 10^17` and books the uncapped `1.5*10^17 ≠ 10^17`.
       - Among `{p3, p4}` refreshed before `p1`, the first books `10^17` pushing `m.totalPosPnl` to `most`
         (and cannot be paid since `m.funds ≤ tokens c vault << most`), so the second books `0 ≠ 10^17`.
       Thus at most one of `p3, p4` can end with `(money c' p : Int) = worthNow c p`.
    The unconditional cash-settlement theorem is `everyGainPaid` above, and adding the missing no-cap premise
    `(noCap : ∀ p ∈ traders, ∀ l ∈ positions c p, (marketAt c l.market).totalPosPnl.toNat + tokens c vault ≤ most)`
    yields `everyGainBecomesCash_of` above. -/
theorem everyGainBecomesCash : EveryGainBecomesCash := by
  sorry

end Percolator.Core.Proofs.CrossMarginFull
