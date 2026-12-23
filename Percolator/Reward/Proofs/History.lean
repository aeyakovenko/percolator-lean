import Percolator.Reward.Proofs.HistoryStart
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Reward.Proofs.HistoryRest

/-!
# Percolator.Reward.Proofs.History

The sentences of `Percolator.Reward.Audit.History`: each instruction, the removal of empty accounts and time keep the
invariant and every reward's fixed fields, so histories do.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.History

/-- One instruction of the history treats every account as `Fine` says. -/
theorem step_fine {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {c c' : Chain} {e : TxEntry}
    (step : Step dep c e c') (inv : Inv dep.progId c) (k : Pubkey) : Fine dep.progId c c' k := by
  by_cases own : (c.acctOrEmpty k).owner = dep.progId
  case neg => exact fine_foreign own step.2
  obtain ⟨run, -⟩ := step
  cases e with
  | ours ms sg ix calls =>
    revert inv own
    refine ours_cases (P := fun c c' => Inv dep.progId c → (c.acctOrEmpty k).owner = dep.progId →
      Fine dep.progId c c' k) same run ?_ ?_ ?_ ?_ ?_
    all_goals
      intro d _ is ok inv own
      rw [← is] at inv own program notSystem ⊢
    · exact init_fine d ok inv k
    · exact start_fine d ok inv k own
    · exact bid_fine d ok program k own
    · exact settle_fine d ok program k own
    · exact claim_fine d ok program notSystem k own
  | other p =>
    cases run with
    | other notOurs rules _ =>
      cases get : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at own
        exact absurd own.symm notSystem
      | some a =>
        have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [before] at own
        obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get fun h => notOurs (h.symm.trans own)
        refine fine_lamports (l := lamports) ?_ (before ▸ more)
        rw [before]
        simp only [Chain.acctOrEmpty, now]

/-- Removing the accounts without lamports. -/
theorem reap_fine {pid : Pubkey} (notSystem : pid ≠ systemProgId) (c : Chain) (k : Pubkey) :
    Fine pid c (reapZeroLamportAccounts c) k := by
  cases get : c.accts k with
  | none =>
    have after : (reapZeroLamportAccounts c).accts k = none := by
      cases now : (reapZeroLamportAccounts c).accts k with
      | none => rfl
      | some a => exact absurd ((reapZeroLamportAccounts_accts_some.mp now).1.symm.trans get) (by simp)
    exact fine_same (by simp only [Chain.acctOrEmpty, get, after])
  | some a =>
    by_cases empty : a.lamports = 0
    · have after := reapZeroLamportAccounts_accts_none_of_zero get empty
      have gone : ((reapZeroLamportAccounts c).acctOrEmpty k).owner = systemProgId ∧
          ((reapZeroLamportAccounts c).acctOrEmpty k).data.size = 0 := by
        simp only [Chain.acctOrEmpty, after]
        exact ⟨rfl, rfl⟩
      have old : (c.acctOrEmpty k).lamports = 0 := by simpa only [Chain.acctOrEmpty, get] using empty
      refine ⟨fun is => absurd old is.1, fun is => ?_, fun _ own => ?_⟩
      · exact absurd (is.1.symm.trans gone.1) notSystem
      · exact absurd (own.symm.trans gone.1) notSystem
    · have after := reapZeroLamportAccounts_accts_some.mpr ⟨get, empty⟩
      exact fine_same (by simp only [Chain.acctOrEmpty, get, after])

theorem inv_of_fine {pid : Pubkey} {c c' : Chain} (inv : Inv pid c) (fine : ∀ k, Fine pid c c' k) : Inv pid c' := by
  intro k
  refine ⟨(fine k).dex (inv k).1, fun looks => ?_⟩
  rcases (fine k).new looks with ⟨before, same⟩ | sound
  · exact ((inv k).2 before).same same
  · exact sound

/-- What holds at both ends of a stretch of history: the invariant, and each reward of the start as it was. -/
structure Kept (pid : Pubkey) (c c' : Chain) : Prop where
  inv : Inv pid c'
  rewards : ∀ k, IsReward c pid k → IsReward c' pid k ∧ SameReward (rewardAt c k) (rewardAt c' k)

theorem Kept.of_fine {pid : Pubkey} {a b c : Chain} (first : Kept pid a b) (fine : ∀ k, Fine pid b c k) :
    Kept pid a c := by
  refine ⟨inv_of_fine first.inv fine, fun k is => ?_⟩
  obtain ⟨there, same⟩ := first.rewards k is
  obtain ⟨still, more⟩ := (fine k).keep there
  exact ⟨still, same.trans more⟩

theorem kept_of_history {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {a b c : Chain}
    {es : List TxEntry} (path : HistoryPath (Step dep) b es c) (before : Kept dep.progId a b) :
    Kept dep.progId a c := by
  induction path with
  | nil => exact before
  | entry step _ ih => exact ih (before.of_fine fun k => step_fine same notSystem program step before.inv k)
  | reap _ ih => exact ih (before.of_fine fun k => reap_fine notSystem _ k)
  | time slot accts _ ih =>
    refine ih (before.of_fine fun k => fine_same ?_)
    simp only [Chain.acctOrEmpty, accts]

theorem inv_of_began {dep : Deployment} {c : Chain} (began : Began dep c) : Inv dep.progId c := by
  obtain ⟨same, notSystem, program, c₀, history, fresh, path⟩ := began
  have start : Inv dep.progId c₀ := fun k =>
    ⟨fun own => absurd own (fresh k), fun looks => absurd looks.1 (fresh k)⟩
  exact (kept_of_history same notSystem program path (a := c₀) ⟨start, fun k is => absurd is.2.1 (fresh k)⟩).inv

theorem rewardFixed : RewardFixed := by
  intro dep c c' history cfg began path is
  have inv := inv_of_began began
  obtain ⟨same, notSystem, program, -⟩ := began
  exact (kept_of_history same notSystem program path (a := c) ⟨inv, fun _ is => ⟨is, .refl _⟩⟩).rewards cfg is

theorem escrowNeverHanded : EscrowNeverHanded := by
  intro dep d began program is ok call member writable signer has
  have allowed := StartEpoch.onlyIf.1 d ok
  have sound : Sound d.pid d.config.key d.config.before := by
    rw [program]
    exact (inv_of_began began d.config.key).2 ⟨is.2.1, is.2.2.1, is.2.2.2⟩
  have escrow : (rewardAt d.c d.config.key).targetEscrow = d.config.before.targetEscrow := rfl
  rw [escrow] at has
  have claims := StartEpoch.claimsWhatAccrued d ok
  split at claims
  · rw [claims] at member
    exact nomatch member
  obtain ⟨made, calls, -, accounts, -⟩ := claims
  rw [calls, List.mem_singleton] at member
  subst member
  unfold CpiCall.hasAccount at has
  rw [accounts] at has
  obtain ⟨a, listed, same⟩ := List.mem_map.mp has
  have key : a.1 = d.config.before.targetEscrow := pubkeyToBytes_injective (congrArg Prod.fst same)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  obtain ⟨-, dex, market, quoteMint, quoteVault, token⟩ := allowed.accounts
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sound.dex (key.symm.trans dex)
  · exact sound.market (key.symm.trans market)
  · have matched := allowed.authority
    rw [show d.authority.key = d.config.before.targetEscrow from key, sound.authority] at matched
    exact Bool.false_ne_true matched
  · exact sound.quoteMint (key.symm.trans quoteMint)
  · exact allowed.notEscrow key
  · exact sound.quoteVault (key.symm.trans quoteVault)
  · exact sound.token (key.symm.trans token)

theorem all : Promises := ⟨rewardFixed, escrowNeverHanded⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.History."

end Percolator.Reward.Proofs.History
