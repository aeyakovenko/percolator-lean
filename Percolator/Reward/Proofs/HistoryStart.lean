import Percolator.Reward.Proofs.HistoryInit
import Percolator.Reward.Proofs.StartEpochWorks

/-!
# Percolator.Reward.Proofs.HistoryStart

`StartEpoch` in a history. Its call goes to the Core that the config records, which is another program, so it takes
nothing from the program's accounts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Reward.Audit.StartEpoch

/-- Apart from the config and the epoch it takes nothing from an account of the program. -/
theorem start_rest (d : Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey) (own : (d.c.acctOrEmpty k).owner = d.pid)
    (isConfig : k ≠ d.config.key) (isEpoch : k ≠ d.epoch.key) : Only d.c d.committed k := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have other : d.core.key ≠ d.pid := by
    rw [allowed.accounts.1]
    exact ((inv d.config.key).2 ⟨allowed.config.1.2.1, allowed.config.1.2.2⟩).core
  obtain ⟨x, a, b, r⟩ := StartEpoch.ran d ok
  have routed : RanCalling startEpochEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩ := d.ran ok
    rw [StartEpoch.dispatch_eq d.fits same d.opcode.1 d.opcode.2] at run
    exact ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
      recorded⟩
  obtain ⟨-, inner⟩ := RanCalling.exactly d.fits routed (by decide)
  have called : RanCalling StartEpoch.startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    rw [← show handleStartEpoch = StartEpoch.startEntry from funext StartEpoch.handle_eq]
    exact inner
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_ours (fun _ => StartEpoch.startChecks)
    (fun _ => StartEpoch.start_safe _)
    (fun _ => StartEpoch.start_bounded _) StartEpoch.claim_sized (unsigned := fun _ _ _ => rfl) d.fits called
  have inputs := r.isInputs count
  have program : x.key claimCall.progSlot = d.core.key := r.named.core
  obtain ⟨⟨c₁, wrote, ours, -⟩, -⟩ := kept (inputs ▸ program.symm ▸ other)
  refine Only.of_untouched wrote ours (fun listed => ?_) own
  obtain ⟨p, member, is⟩ := List.mem_map.mp listed
  obtain ⟨i, rfl⟩ := (List.mem_ofFn ..).mp member
  rw [← inputs] at is
  revert is
  match i with
  | 0 => exact fun h => isConfig (h.symm.trans r.named.config)
  | 1 => exact fun h => isEpoch (h.symm.trans r.named.epoch)

theorem start_fine (d : Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey) (own : (d.c.acctOrEmpty k).owner = d.pid) :
    Fine d.pid d.c d.committed k := by
  have allowed := StartEpoch.onlyIf.1 d ok
  have changes := StartEpoch.nothingElseChanges d ok
  have opened := StartEpoch.opensTheNextEpoch d ok
  have config : d.committed.acctOrEmpty d.config.key = d.config.new :=
    (d.after_survivor ok changes.2.2.1.1).symm
  have epoch : d.committed.acctOrEmpty d.epoch.key = d.epoch.new :=
    (d.after_survivor ok opened.2.1).symm
  by_cases isConfig : k = d.config.key
  · subst isConfig
    have new : IsReward d.committed d.pid d.config.key := by
      unfold IsReward
      rw [config]
      exact changes.2.2.1
    refine fine_config allowed.config.1 new ?_ ?_
    all_goals
      have after : rewardAt d.committed d.config.key = d.config.after := by
        unfold rewardAt
        rw [config]
        rfl
      have before : rewardAt d.c d.config.key = d.config.before := rfl
      rw [after, before, changes.1]
    · rfl
    · exact id
  by_cases isEpoch : k = d.epoch.key
  · subst isEpoch
    have new := opened.2
    refine fine_other ?_ ?_ fun _ => ?_
    · rw [show (d.c.acctOrEmpty d.epoch.key).data.size = Reward.Rec.Epoch.size.toNat from allowed.blank.2.2.1]
      decide
    · rw [epoch, new.2.2.1]
      decide
    · rw [epoch, new.2.2.2]
      decide
  exact (start_rest d ok inv k own isConfig isEpoch).fine

end Percolator.Reward.Proofs.History
