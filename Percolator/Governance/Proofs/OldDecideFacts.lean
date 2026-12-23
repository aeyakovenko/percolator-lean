import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.OldSteps

/-!
# Ops 5 and 10 in the older model

The promises about all opcodes speak of `govOk` and `runGov`. What they need to know about the two decisions follows
from the promises in `Governance/Audit/Decide.lean`.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit

/-- An account of which only the data changes keeps its size. -/
theorem size_of_ends {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) {c' : Chain}
    (ends : Ends d.c d.committed c') {i : Fin n} {R : Type} {read : ByteArray → R}
    (data : (d.account i read).OnlyDataChanges) {a : ChainAcct} (there : c'.accts (d.key i) = some a) :
    a.data.size = (d.c.acctOrEmpty (d.key i)).data.size := by
  have live : (d.after.acctOrEmpty (d.key i)).lamports ≠ 0 := by
    change (d.account i read).new.lamports ≠ 0
    rw [data.2.1]
    exact data.1
  rw [ends.some there, ← d.after_survivor ok live]
  exact data.2.2

theorem finalize_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 5) : 3 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := attempt_of_old_exactly Decide.finalize_member bounds long tag ok
  exact d.enough

theorem veto_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 10) : 4 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := attempt_of_old_exactly Decide.veto_member bounds long tag ok
  exact d.enough

structure FinalizeStepFacts (c : Chain) (pid : Pubkey) (prop realm mint : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  propPostSz : ∀ a, (runGov c pid (prop :: realm :: mint :: rest) sg ix).accts prop.key = some a →
    a.data.size = GovProposal.size.toNat
  frame : ∀ k, k ≠ prop.key →
    let c' := runGov c pid (prop :: realm :: mint :: rest) sg ix
    c'.accts k = c.accts k ∨ (c'.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem finalize_step_facts {c : Chain} {pid : Pubkey} {prop realm mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c (prop :: realm :: mint :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hOk : govOk c pid (prop :: realm :: mint :: rest) sg ix = true) :
    FinalizeStepFacts c pid prop realm mint rest sg ix := by
  obtain ⟨(d : Audit.Finalize), rfl, rfl, metas, rfl, rfl, ok, ends⟩ :=
    attempt_of_old_exactly Decide.finalize_member hB.1 hPos hOp hOk
  have propKey : d.key 0 = prop.key := by
    change (d.metas[0]'_).key = _
    simp only [metas, List.getElem_cons_zero]
  have size : (d.c.acctOrEmpty (d.key 0)).data.size = GovProposal.size.toNat :=
    ((Decide.finalize_whoCan d).mp ok).proposal.2.2.2.1
  obtain ⟨-, data, only, -⟩ := Decide.finalize_effect d ok
  exact {
    propSz := propKey ▸ size
    propPostSz := fun _ there => (size_of_ends d ok ends data (propKey.symm ▸ there)).trans size
    frame := fun k other => ends.frame (only k fun listed => other ((List.mem_singleton.mp listed).trans propKey)) }

structure VetoStepFacts (c : Chain) (pid : Pubkey) (veto prop realm mint : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  vetoSz : (c.acctOrEmpty veto.key).data.size = GovProposal.size.toNat
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat
  vetoPostSz : ∀ a, (runGov c pid (veto :: prop :: realm :: mint :: rest) sg ix).accts veto.key = some a →
    a.data.size = GovProposal.size.toNat
  propPostSz : ∀ a, (runGov c pid (veto :: prop :: realm :: mint :: rest) sg ix).accts prop.key = some a →
    a.data.size = GovProposal.size.toNat
  frame : ∀ k, k ≠ veto.key → k ≠ prop.key →
    let c' := runGov c pid (veto :: prop :: realm :: mint :: rest) sg ix
    c'.accts k = c.accts k ∨ (c'.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem veto_step_facts {c : Chain} {pid : Pubkey} {veto prop realm mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c (veto :: prop :: realm :: mint :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 10)
    (hOk : govOk c pid (veto :: prop :: realm :: mint :: rest) sg ix = true) :
    VetoStepFacts c pid veto prop realm mint rest sg ix := by
  obtain ⟨(d : Audit.Veto), rfl, rfl, metas, rfl, rfl, ok, ends⟩ :=
    attempt_of_old_exactly Decide.veto_member hB.1 hPos hOp hOk
  have vetoKey : d.key 0 = veto.key := by
    change (d.metas[0]'_).key = _
    simp only [metas, List.getElem_cons_zero]
  have propKey : d.key 1 = prop.key := by
    change (d.metas[1]'_).key = _
    simp only [metas, List.getElem_cons_succ, List.getElem_cons_zero]
  have allowed := (Decide.veto_whoCan d).mp ok
  have vetoSize : (d.c.acctOrEmpty (d.key 0)).data.size = GovProposal.size.toNat := allowed.veto.2.2.2.1
  have propSize : (d.c.acctOrEmpty (d.key 1)).data.size = GovProposal.size.toNat := allowed.proposal.2.2.2.1
  obtain ⟨-, -, vetoData, propData, only, -⟩ := Decide.veto_effect d ok
  exact {
    vetoSz := vetoKey ▸ vetoSize
    propSz := propKey ▸ propSize
    vetoPostSz := fun _ there => (size_of_ends d ok ends vetoData (vetoKey.symm ▸ there)).trans vetoSize
    propPostSz := fun _ there => (size_of_ends d ok ends propData (propKey.symm ▸ there)).trans propSize
    frame := fun k notVeto notProp => ends.frame (only k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun eq => notVeto (eq.trans vetoKey), fun eq => notProp (eq.trans propKey)⟩)) }

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
