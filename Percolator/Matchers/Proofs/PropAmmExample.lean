import Percolator.Matchers.Proofs.PropAmmHistory

/-! # The premises of the history sentence hold: a context set up from a blank account, then updated -/
set_option autoImplicit false

namespace Percolator.PropAmm.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.PropAmm Percolator.PropAmm.Audit Percolator.PropAmm.Proofs

def dep : Deployment := Deployment.anyone progKey entry (fun _ => False) (fun _ => False)

private theorem stepped {op : UInt8} {n : Nat} (d : Attempt entry op n) (ours : d.pid = progKey) (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls
    rw [run]
  rw [committed, calls]
  refine EntryStep.ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k _ => Or.inl ⟨trivial, id⟩) d.fits d.unlinked ?_ rfl
  · show CpiPolicyNested progKey d.cpi
    exact ours ▸ d.policy
  · show entry ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix progKey d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← ours]
    exact run

private theorem set_up : setup.ok := init_works setup setup_allowed

/-- What `InitPropAmm` left: a context of `ownerKey`, and the owner's account as it was. -/
private theorem set_up_left :
    IsContext (setup.committed.acctOrEmpty contextKey) progKey ∧
    (view (setup.committed.acctOrEmpty contextKey).data).owner = ownerKey ∧
    (view (setup.committed.acctOrEmpty contextKey).data).halfSpreadBps = 10 ∧
    (setup.committed.acctOrEmpty contextKey).data.size = 272 ∧
    setup.committed.acctOrEmpty ownerKey = ownerAcct := by
  obtain ⟨effect, data, only, -⟩ := initEffect setup set_up
  have was : setup.context.old = blankAcct := rfl
  have other : ownerKey ∉ [setup.context.key] := by decide +kernel
  have ownerNow : setup.committed.acctOrEmpty ownerKey = ownerAcct := (only ownerKey other).trans rfl
  obtain ⟨marker, state, -⟩ := effect
  obtain ⟨live, same, size⟩ := data
  have lives : (setup.context.new).lamports ≠ 0 := by
    rw [same, was]
    change (1 : UInt64) ≠ 0
    decide
  have after : setup.context.new = setup.committed.acctOrEmpty contextKey := setup.after_survivor set_up lives
  rw [after] at marker state same size
  rw [was] at same size
  have long : (setup.committed.acctOrEmpty contextKey).data.size = 272 := size.trans List.length_replicate
  refine ⟨⟨?_, ?_, long, marker⟩, ?_, ?_, long, ownerNow⟩
  · rw [same]
    change (1 : UInt64) ≠ 0
    decide
  · rw [same]
    rfl
  · rw [state]
    rfl
  · rw [state]
    change byteArrayReadU64 initIx 4 = 10
    decide +kernel

/-- Spread 20 bps now; the rest as before. -/
def secondIx : ByteArray :=
  ⟨#[1, 0, 0, 0] ++ (u64ToLeBytes 20).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 100).toArray⟩

private def second : Audit.Update where
  c := setup.committed
  pid := progKey
  sg := [ownerKey]
  ix := secondIx
  metas := [⟨contextKey, true⟩, ⟨ownerKey, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 2
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 2 ≤ _ by decide) (by decide) fun m member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (setup.committed.acctOrEmpty contextKey).data.size ≤ _
      rw [set_up_left.2.2.2.1]
      decide
    · change (setup.committed.acctOrEmpty ownerKey).data.size ≤ _
      rw [set_up_left.2.2.2.2]
      decide
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested progKey
  unlinked := unlinked_nil

private theorem second_ok : second.ok := by
  have old : second.context.old = setup.committed.acctOrEmpty contextKey := rfl
  refine update_works second ?_
  unfold Audit.Update.Allowed Attempt.Distinct
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, old ▸ set_up_left.1, .head _, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [old, set_up_left.2.1]
  rfl

/-- The premises of `OwnerStays`, for a context that `InitPropAmm` made from a blank account, over a history in which
    its settings change. -/
theorem ownerStaysPremises : ∃ (dep : Deployment) (c0 c c' : Chain) (made : TxEntry) (history : List TxEntry)
    (k : Pubkey), dep.entrypoint = entry ∧ byteArrayReadU32 (c0.acctOrEmpty k).data 0 = 0 ∧
      EntryStep dep c0 made c ∧ HistoryPath (EntryStep dep) c history c' ∧ IsContext (c.acctOrEmpty k) dep.progId ∧
      (view (c'.acctOrEmpty k).data).halfSpreadBps ≠ (view (c.acctOrEmpty k).data).halfSpreadBps := by
  have now : (view (second.committed.acctOrEmpty contextKey).data).halfSpreadBps = 20 := by
    obtain ⟨effect, data, -⟩ := Proofs.effect second second_ok
    have lives : (second.context.new).lamports ≠ 0 := by
      rw [data.2.1]
      exact set_up_left.1.1
    have after : second.context.new = second.committed.acctOrEmpty contextKey := second.after_survivor second_ok lives
    have state := effect.2.1
    rw [after] at state
    rw [state]
    change byteArrayReadU64 secondIx 4 = 20
    decide +kernel
  refine ⟨dep, setup.c, setup.committed, second.committed, _, _, contextKey, rfl, by decide +kernel,
    stepped setup rfl set_up, .entry (stepped second rfl second_ok) (.nil _), set_up_left.1, ?_⟩
  rw [now, set_up_left.2.2.1]
  decide

end Percolator.PropAmm.Proofs.Example

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.PropAmm.Proofs.Example."
