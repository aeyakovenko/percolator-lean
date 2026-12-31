import Percolator.Incentives.Proofs.VetoInTime
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.EpochOps

/-!
# Percolator.Incentives.Proofs.TwoPeriods

A change starts at least two voting periods after it was applied.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify Percolator.GovernanceModule
open Percolator.Governance.Proofs Percolator.Governance.Proofs.History Percolator.Governance.Audit

/-- The realm that `Init` looked at keeps its voting period. -/
theorem period_kept {gov : Deployment} {c c' : Chain} {es : List TxEntry} {r : Pubkey}
    (onChain : OnChain gov c) (path : HistoryPath (EntryStep gov) c es c')
    (owner : (c.acctOrEmpty r).owner = gov.progId) (size : (c.acctOrEmpty r).data.size = GovRealm.size.toNat)
    (tag : byteArrayReadU32 (c.acctOrEmpty r).data 0 = GOV_REALM_MAGIC) :
    (realmAt c' r).votingPeriodSlots = (realmAt c r).votingPeriodSlots := by
  have there : at_ gov.progId c r = .realm (realmAt c r) := look_realm ⟨owner, size, tag⟩
  have kept := History.OnChain.keeps onChain ⟨es, path⟩
    (fun f _ => ∃ S, f r = .realm S ∧ S.votingPeriodSlots = (realmAt c r).votingPeriodSlots)
    (fun a b _ _ change held => by
      obtain ⟨R, was, period⟩ := held
      obtain ⟨S, now, onward⟩ := Change.realm change was
      exact ⟨S, now, (congrArg GovRealm.votingPeriodSlots onward.1).trans period⟩)
    (fun _ _ _ _ held => held) ⟨_, there, rfl⟩
  obtain ⟨S, now, period⟩ := kept
  unfold at_ look at now
  split at now
  · obtain rfl := Percolator.Governance.Proofs.History.Rec.realm.inj now
    exact period
  all_goals
    repeat' split at now
    all_goals cases now

/-- After the `Init` of a distributor, at any later time: its delay is at least two voting periods of its realm. -/
theorem waits_long {inc gov : Deployment} {op : UInt8} {n : Nat} {d₁ : Init} {between : List TxEntry}
    {d : Attempt entry op n} (later : VetoedLater inc gov d₁ between d) (ok : d₁.ok)
    {cfg : Pubkey} (mine : cfg = d₁.cfg.key)
    (names : (configAt d.c cfg).govProgram = gov.progId) :
    2 * (realmAt d.c (configAt d.c cfg).govRealm).votingPeriodSlots.toNat ≤
      (configAt d.c cfg).activationDelayEpochs.toNat * (configAt d.c cfg).epochLenSlots.toNat := by
  obtain ⟨reached, onChain, ⟨pid, step⟩, path, -⟩ := later
  subst mine
  have allowed := init_onlyIf d₁ ok
  obtain ⟨-, -, -, -, -, record, -, -, -, -, -, -, -, -, key, owner, size, tag, waits, -⟩ := allowed
  obtain ⟨only, mark, -, -, -, -, program, realm, -, -, -, len, delay, -⟩ := init_effect d₁ ok
  have written := rec_written ok record only mark
  have building : IsRecord (d₁.committed.acctOrEmpty d₁.cfg.key) inc.progId IncentiveConfig.size BUILDING :=
    ⟨written.2, written.1.1.trans pid, written.1.2.1, written.1.2.2⟩
  have after : configAt d₁.committed d₁.cfg.key = d₁.cfg.after := by
    unfold configAt
    rw [now_data ok only]
    rfl
  obtain ⟨⟨_, incPath⟩, ⟨_, govPath⟩⟩ := joinedSees path
  have wait := waitKept inc d₁.committed d.c _ d₁.cfg.key reached.1 reached.2.1 incPath BUILDING (.inr rfl) building
  rw [after] at wait
  obtain ⟨sameProgram, sameRealm, sameDelay, sameLen⟩ := wait
  have arg : byteArrayReadPubkey d₁.ix 49 = gov.progId := program.symm.trans (sameProgram.symm.trans names)
  obtain ⟨_, seen⟩ := step.governanceSees
  have period := period_kept (r := d₁.realm.key) onChain (path_append seen govPath) (owner.trans arg) size tag
  rw [sameRealm, sameDelay, sameLen, realm, delay, len, ← key, period]
  exact waits

/-- What `TimeToVeto` covers takes in two voting periods. -/
theorem within_delay {r : GovRealm} {c : IncentiveConfig} {applied slot : UInt64}
    (within : WithinTwoVotingPeriods r applied slot)
    (long : 2 * r.votingPeriodSlots.toNat ≤ c.activationDelayEpochs.toNat * c.epochLenSlots.toNat) :
    WithinDelay c applied slot :=
  ⟨within.1, Nat.le_trans within.2 (Nat.add_le_add_left long _)⟩

theorem twoVotingPeriodsBeforeAChange : TwoVotingPeriodsBeforeAChange := by
  intro inc gov d₁ between period
  refine ⟨fun d started later ok mine names slot within => ?_, fun d started later ok mine names slot within => ?_,
    fun d started later ok mine names slot within => ?_⟩
  · have long := waits_long later started mine names
    exact timeToVeto.1 d ok slot (within_delay within long)
  · have long := waits_long later started mine names
    exact timeToVeto.2.1 d ok slot (within_delay within long)
  · have long := waits_long later started mine names
    exact timeToVeto.2.2 d ok slot (within_delay within long)

#print axioms twoVotingPeriodsBeforeAChange

end Percolator.Incentives
