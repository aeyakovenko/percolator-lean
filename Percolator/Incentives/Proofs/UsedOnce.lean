import Percolator.Incentives.Proofs.TargetOnce
import Percolator.Incentives.Proofs.Follows
import Percolator.Incentives.Proofs.Applied

/-!
# Percolator.Incentives.Proofs.UsedOnce

A proposal is put into force at most once. Governance keeps the proposal of a number where it is, with its kind and its
end of voting. Two applies are then stopped by the mark, two new targets by the target's record.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- What a use shows of the chain before it. -/
structure Used (inc gov : Deployment) (cfg : Pubkey) (number : UInt64) (kind : UInt8) (c : Chain) (prop : Pubkey) :
    Prop where
  record : IsRecord (c.acctOrEmpty cfg) inc.progId IncentiveConfig.size CONFIG
  names : (configAt c cfg).govProgram = gov.progId
  is : IsGovProposal c gov.progId prop
  passed : (govProposalAt c prop).passed = PASSED
  realm : (govProposalAt c prop).realm = (configAt c cfg).govRealm
  number : (govProposalAt c prop).proposalId = number
  kind : (govProposalAt c prop).actionKind = kind

/-- Two uses of one number are of one proposal, which has not changed its kind or its end of voting. -/
theorem same_proposal {inc gov : Deployment} {cfg : Pubkey} {number : UInt64} {kind₁ kind₂ : UInt8}
    {c₁ c₂ : Chain} {p₁ p₂ : Pubkey} {es : List TxEntry} (reached : Reached entry inc c₁)
    (onChain : Percolator.Governance.Audit.OnChain gov c₁) (path : HistoryPath (JoinedStep inc gov) c₁ es c₂)
    (first : Used inc gov cfg number kind₁ c₁ p₁) (second : Used inc gov cfg number kind₂ c₂ p₂) :
    p₂ = p₁ ∧ kind₂ = kind₁ ∧ (govProposalAt c₂ p₂).votingEndSlot = (govProposalAt c₁ p₁).votingEndSlot := by
  obtain ⟨⟨_, incPath⟩, ⟨_, govPath⟩⟩ := joinedSees path
  have keeps := keepsAlong gov onChain govPath
  have fixed := (scheduleFixed inc c₁ c₂ _ cfg reached incPath first.record).2
  have realm : (configAt c₂ cfg).govRealm = (configAt c₁ cfg).govRealm := by rw [fixed]
  obtain ⟨one, same⟩ := keeps.oneProposalPerNumber p₁ p₂ first.is second.is
    (first.realm.trans (realm.symm.trans second.realm.symm)) (first.number.trans second.number.symm)
  have fields := same.same
  refine ⟨one.symm, ?_, ?_⟩
  · rw [← first.kind, ← second.kind, fields]
  · rw [fields]

theorem rate_used {inc gov : Deployment} {d : ApplyRate} (ok : d.ok) (program : d.pid = inc.progId)
    (names : d.cfg.before.govProgram = gov.progId) :
    Used inc gov d.cfg.key d.prop.before.proposalId SET_RATE d.c d.prop.key := by
  obtain ⟨-, -, -, -, -, -, -, -, record, ⟨owner, size, live, magic, realm, passed, -⟩, -⟩ := applyRate_onlyIf d ok
  exact ⟨program ▸ record, names, ⟨live, owner.trans names, size, magic⟩, passed, realm, rfl, oneOpPerKind.1 d ok⟩

theorem weight_used {inc gov : Deployment} {d : ApplyWeight} (ok : d.ok) (program : d.pid = inc.progId)
    (names : d.cfg.before.govProgram = gov.progId) :
    Used inc gov d.cfg.key d.prop.before.proposalId SET_WEIGHT d.c d.prop.key := by
  obtain ⟨-, -, -, -, -, -, -, -, record, ⟨owner, size, live, magic, realm, passed, -⟩, -⟩ := applyWeight_onlyIf d ok
  exact ⟨program ▸ record, names, ⟨live, owner.trans names, size, magic⟩, passed, realm, rfl, oneOpPerKind.2.1 d ok⟩

theorem target_used {inc gov : Deployment} {d : AddTarget} (ok : d.ok) (program : d.pid = inc.progId)
    (names : d.cfg.before.govProgram = gov.progId) :
    Used inc gov d.cfg.key d.prop.before.proposalId ADD_TARGET d.c d.prop.key := by
  obtain ⟨-, -, -, -, -, -, -, -, record, ⟨owner, size, live, magic, realm, passed, -⟩, -⟩ := addTarget_onlyIf d ok
  exact ⟨program ▸ record, names, ⟨live, owner.trans names, size, magic⟩, passed, realm, rfl, oneOpPerKind.2.2.1 d ok⟩

/-- A joined run succeeded, maybe with other handlers for its calls. -/
theorem joined_ran {op : UInt8} {n : Nat} {inc gov : Deployment} {d : Attempt entry op n} (same : inc.entrypoint
    = entry)
    (run : JoinedRun inc gov d) :
    ∃ cpi linked returns policy unlinked,
      (withCallees d cpi linked returns policy unlinked).ok ∧
      (withCallees d cpi linked returns policy unlinked).committed = d.committed ∧
      Stepped inc (withCallees d cpi linked returns policy unlinked) := by
  obtain ⟨program, step⟩ := run
  cases step with
  | incentives one _ => exact stepped_ran same ⟨program, one⟩

/-- What a use leaves in the path: its own step. -/
theorem Uses.step {inc gov : Deployment} {cfg : Pubkey} {number : UInt64} {c c' : Chain}
    (use : Uses inc gov cfg number c c') : ∃ ms sg data calls, JoinedStep inc gov c (.ours ms sg data calls) c' := by
  cases use with
  | rate d run => exact ⟨_, _, _, _, run.2⟩
  | weight d run => exact ⟨_, _, _, _, run.2⟩
  | target d run => exact ⟨_, _, _, _, run.2⟩

/-- What each use shows: its kind, and for an apply the mark, for a new target the step itself. -/
theorem Uses.used {inc gov : Deployment} {cfg : Pubkey} {number : UInt64} {c c' : Chain}
    (same : inc.entrypoint = entry) (notSystem : inc.progId ≠ systemProgId)
    (use : Uses inc gov cfg number c c') :
    (∃ prop p, Used inc gov cfg number SET_RATE c prop ∧ p = govProposalAt c prop ∧
      Applies inc c c' cfg prop p) ∨
    (∃ prop p, Used inc gov cfg number SET_WEIGHT c prop ∧ p = govProposalAt c prop ∧
      Applies inc c c' cfg prop p) ∨
    (∃ d : AddTarget, d.c = c ∧ d.committed = c' ∧ d.ok ∧ Stepped inc d ∧ d.cfg.key = cfg ∧
      d.cfg.before.govProgram = gov.progId ∧ d.prop.before.proposalId = number ∧
      Used inc gov cfg number ADD_TARGET c d.prop.key) := by
  cases use with
  | rate d run of names is =>
    obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran same run
    subst of is
    let d' := withCallees d cpi linked returns policy unlinked
    exact .inl ⟨d.prop.key, _, rate_used (d := d') ok stepped.1 names, rfl,
      after ▸ applyRate_applies (d := d') stepped ok notSystem⟩
  | weight d run of names is =>
    obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran same run
    subst of is
    let d' := withCallees d cpi linked returns policy unlinked
    exact .inr (.inl ⟨d.prop.key, _, weight_used (d := d') ok stepped.1 names, rfl,
      after ▸ applyWeight_applies (d := d') stepped ok notSystem⟩)
  | target d run of names is =>
    obtain ⟨cpi, linked, returns, policy, unlinked, ok, after, stepped⟩ := joined_ran same run
    subst of is
    let d' := withCallees d cpi linked returns policy unlinked
    exact .inr (.inr ⟨d', rfl, after, ok, stepped, rfl, names, rfl, target_used (d := d') ok stepped.1 names⟩)

theorem proposalUsedOnce : ProposalUsedOnce := by
  intro inc gov cfg number c₁ c₁' c₂ c₂' between reached onChain use₁ use₂ path
  obtain ⟨_, _, _, _, step₁⟩ := use₁.step
  have one : ∃ e, EntryStep inc c₁ e c₁' := by
    cases step₁ with
    | incentives run _ => exact ⟨_, run⟩
  obtain ⟨_, one⟩ := one
  have whole := HistoryPath.entry step₁ path
  have first : HistoryPath (JoinedStep inc gov) c₁ [_] c₁' := .entry step₁ (.nil _)
  obtain ⟨⟨_, incFirst⟩, _⟩ := joinedSees first
  obtain ⟨⟨_, incBetween⟩, _⟩ := joinedSees path
  have next : Reached entry inc c₁' := reached_after reached incFirst
  have later : Reached entry inc c₂ := reached_after next incBetween
  rcases use₁.used reached.1 reached.2.1 with
    ⟨p₁, _, u₁, rfl, applies₁⟩ | ⟨p₁, _, u₁, rfl, applies₁⟩ |
    ⟨d₁, rfl, rfl, ok₁, stepped₁, of₁, names₁, is₁, u₁⟩ <;>
  rcases use₂.used reached.1 reached.2.1 with
    ⟨p₂, _, u₂, rfl, applies₂⟩ | ⟨p₂, _, u₂, rfl, applies₂⟩ |
    ⟨d₂, rfl, rfl, ok₂, stepped₂, of₂, names₂, is₂, u₂⟩
  all_goals obtain ⟨prop, kind, ends⟩ := same_proposal reached onChain whole u₁ u₂
  all_goals first
    | exact absurd kind (by decide)
    | (subst prop; exact not_twice reached one incBetween applies₁ applies₂ ends)
    | (have govFirst := keepsAlong gov onChain (joinedSees first).2.choose_spec
       have onNext := onChain_after onChain (joinedSees first).2.choose_spec
       exact oneTarget_of_keeps inc d₁ d₂ _ reached stepped₁ stepped₂ (names₁ ▸ govFirst)
         (names₁ ▸ governed inc gov path onNext) (of₁.trans of₂.symm) (is₁.trans is₂.symm))

#print axioms proposalUsedOnce

end Percolator.Incentives
