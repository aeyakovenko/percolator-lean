import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Lock
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import Percolator.Governance.Proofs.Vote
import Percolator.Verify.HandlerExternal

/-!
# Governance leaves Core's accounts and the vault of Core alone

All ten ops, also the two that move coins, the vote that creates a record, and the three that close an account.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.CoreRely
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ExitViewAuto
open Percolator.Governance.Audit Percolator.GovernanceModule Percolator.Verify.HandlerExternal
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition

theorem openRealm_changed (d : OpenRealm) (ok : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, data, only, -⟩ := OpenRealm.effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data ok _ _ ((OpenRealm.whoCan d).mp ok).realm.2.2.2.1 data

theorem lock_changed (d : LockCoins) (ok : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨allowed, moved, -, data, only, -⟩ := Lock.lock_effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine kept_data ok _ _ ?_ data
    have escrow := allowed.escrow.2
    split at escrow
    · exact escrow.2.2.1
    · exact escrow.1.2.1
  · exact kept_source moved (d.apart_of_distinct allowed.accounts.1 allowed.accounts.2 (by decide))
  · exact kept_destination moved

theorem unlock_changed (d : UnlockCoins) (ok : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨allowed, moved, -, data, only, -⟩ := Lock.unlock_effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data ok _ _ allowed.escrow.2.1.2.1 data
  · exact kept_destination moved
  · exact kept_source moved (d.apart_of_distinct allowed.accounts.1 allowed.accounts.2 (by decide))

theorem propose_changed (d : Propose) (ok : d.ok) : Changed d.pid d.c d.committed := by
  have allowed := (Propose.whoCan d).mp ok
  obtain ⟨-, -, proposal, realm, only, -⟩ := Propose.effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data ok _ _ allowed.realm.2.2.1 realm
  · exact kept_data ok _ _ allowed.proposal.2.2.2.1 proposal

theorem vote_changed (d : Vote) (ok : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨allowed, made⟩ := Vote.vote_made d ok
  obtain ⟨-, proposal, -, escrow, new, -, -, -, paid, only, -⟩ := Vote.vote_effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact kept_data ok _ _ allowed.proposal.2.2.1 proposal
  · exact kept_data ok _ _ allowed.escrow.2.2.1 escrow
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid fun short => made.created.payerSystem (Nat.lt_of_sub_pos short)

theorem finalize_changed (d : Finalize) (ok : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, data, only, -⟩ := Decide.finalize_effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data ok _ _ ((Decide.finalize_whoCan d).mp ok).proposal.2.2.1 data

theorem veto_changed (d : Veto) (ok : d.ok) : Changed d.pid d.c d.committed := by
  have allowed := (Decide.veto_whoCan d).mp ok
  obtain ⟨-, -, veto, proposal, only, -⟩ := Decide.veto_effect d ok
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data ok _ _ allowed.veto.2.2.1 veto
  · exact kept_data ok _ _ allowed.proposal.2.2.1 proposal

/-- A close: one record of the program is gone, and one account got its lamports. -/
theorem close_changed {op : UInt8} {n : Nat} {d : Attempt dispatch op n} (ok : d.ok) {i j : Fin n} {R S : Type}
    {read : ByteArray → R} {read' : ByteArray → S} {size : UInt64} {tag : UInt32}
    (record : IsRecord (d.account i read).old d.pid size tag)
    (closed : ClosedTo (d.account i read) (d.account j read'))
    (only : d.OnlyChanges [(d.account i read).key, (d.account j read').key]) :
    Changed d.pid d.c d.committed := by
  obtain ⟨gone, same, sum⟩ := closed
  refine ⟨_, only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_closed _ _ record.2.1 gone
  · exact kept_gain ok _ _ sum (lamports_pos record) same

theorem closeEscrow_changed (d : CloseEscrow) (ok : d.ok) : Changed d.pid d.c d.committed :=
  have effect := Close.escrow_effect d ok
  close_changed ok ((Close.escrow_whoCan d).mp ok).escrow.2 effect.1 effect.2.1

theorem closeRecord_changed (d : CloseRecord) (ok : d.ok) : Changed d.pid d.c d.committed :=
  have effect := Vote.record_effect d ok
  close_changed ok ((Vote.record_whoCan d).mp ok).record.2 effect.1 effect.2.1

theorem closeProposal_changed (d : CloseProposal) (ok : d.ok) : Changed d.pid d.c d.committed :=
  have effect := Close.proposal_effect d ok
  close_changed ok ((Close.proposal_whoCan d).mp ok).proposal.2 effect.1 effect.2.1

/-- **An instruction of the module keeps what Core relies on**, whatever its op. -/
theorem coreRely {w : TypedWorld} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} (ids : ProgramIds w.progId pid) (policy : CpiPolicyNested pid hCpi)
    (bounds : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid dispatch ms sg ix hCpi) := by
  refine coreRely_of_rows Lock.dispatch_eq ids policy bounds live ?_
  simp only [rows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨_, _, _, OpenRealm.row_eq, by decide, fun d _ => openRealm_changed d⟩,
    ⟨_, _, _, Lock.lock_eq, by decide, fun d _ => lock_changed d⟩,
    ⟨_, _, _, Lock.unlock_eq, by decide, fun d _ => unlock_changed d⟩,
    ⟨_, _, _, Propose.row_eq, by decide, fun d _ => propose_changed d⟩,
    ⟨_, _, _, Vote.vote_eq, by decide, fun d _ => vote_changed d⟩,
    ⟨_, _, _, Decide.finalize_eq, by decide, fun d _ => finalize_changed d⟩,
    ⟨_, _, _, Close.escrow_eq, by decide, fun d _ => closeEscrow_changed d⟩,
    ⟨_, _, _, Vote.record_eq, by decide, fun d _ => closeRecord_changed d⟩,
    ⟨_, _, _, Close.proposal_eq, by decide, fun d _ => closeProposal_changed d⟩,
    ⟨_, _, _, Decide.veto_eq, by decide, fun d _ => veto_changed d⟩⟩

end Percolator.Governance.Proofs.CoreRely

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs.CoreRely."
