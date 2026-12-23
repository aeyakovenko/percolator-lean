import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.GovernanceHelpers
import Percolator.Governance.Proofs.OldSteps

/-!
# Ops 7 and 9 in the older model

The promises about all opcodes speak of `govOk` and `runGov`. What they need to know about the two closes follows from
the promises in `Governance/Audit/Close.lean`.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator.GovernanceModule Percolator.Governance.Audit

/-- `closed` is gone, `receiver` got lamports, and nothing else changed. -/
structure Drained (c c' : Chain) (closed receiver : Pubkey) : Prop where
  gone : c'.accts closed = none
  live : ∀ a, c.accts receiver = some a → a.lamports ≠ 0 →
    ∃ a', c'.accts receiver = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a'.lamports ≠ 0
  data : ∀ a', c'.accts receiver = some a' →
    a'.owner = (c.acctOrEmpty receiver).owner ∧ a'.data = (c.acctOrEmpty receiver).data
  frame : ∀ k, k ≠ closed → k ≠ receiver →
    c'.accts k = c.accts k ∨ (c'.accts k = none ∧ (c.acctOrEmpty k).lamports = 0)

theorem Drained.of {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) {c' : Chain}
    (ends : Ends d.c d.committed c') {i j : Fin n} {R S : Type} {read : ByteArray → R} {read' : ByteArray → S}
    (closed : ClosedTo (d.account i read) (d.account j read'))
    (only : d.OnlyChanges [(d.account i read).key, (d.account j read').key])
    (funded : (d.c.acctOrEmpty (d.key i)).lamports ≠ 0) : Drained d.c c' (d.key i) (d.key j) := by
  obtain ⟨⟨empty, -, -⟩, same, sum⟩ := closed
  have positive : (d.after.acctOrEmpty (d.key j)).lamports ≠ 0 := fun zero => by
    change (d.after.acctOrEmpty (d.key j)).lamports.toNat =
      (d.c.acctOrEmpty (d.key j)).lamports.toNat + (d.c.acctOrEmpty (d.key i)).lamports.toNat at sum
    rw [zero] at sum
    simp only [UInt64.toNat_zero] at sum
    exact funded (UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_zero]
      omega))
  have after := d.after_survivor ok positive
  have owner : (d.committed.acctOrEmpty (d.key j)).owner = (d.c.acctOrEmpty (d.key j)).owner := by
    rw [← after]
    have := congrArg ChainAcct.owner same
    exact this
  have bytes : (d.committed.acctOrEmpty (d.key j)).data = (d.c.acctOrEmpty (d.key j)).data := by
    rw [← after]
    have := congrArg ChainAcct.data same
    exact this
  refine ⟨?_, fun a there _ => ?_, fun a' there => ?_, fun k notI notJ => ends.frame (only k ?_)⟩
  · cases there : c'.accts (d.key i) with
    | none => rfl
    | some a =>
      exfalso
      have is := ends.some there
      rcases ends (d.key i) with eq | ⟨-, before⟩
      · rw [there] at eq
        cases found : d.committed.accts (d.key i) with
        | none =>
          rw [found] at eq
          cases eq
        | some b =>
          have zero : b.lamports = 0 := by
            have := empty
            change (d.committed.acctOrEmpty (d.key i)).lamports = 0 at this
            simpa only [Chain.acctOrEmpty, found] using this
          rw [found, reaped, zero] at eq
          cases eq
      · refine funded ?_
        have := empty
        change (d.committed.acctOrEmpty (d.key i)).lamports = 0 at this
        rw [Chain.acctOrEmpty, before] at this
        exact this
  · have old : d.c.acctOrEmpty (d.key j) = a := by simp only [Chain.acctOrEmpty, there]
    exact ⟨_, ends.live (after ▸ positive), owner.trans (congrArg ChainAcct.owner old),
      bytes.trans (congrArg ChainAcct.data old), after ▸ positive⟩
  · rw [ends.some there]
    exact ⟨owner, bytes⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notI, notJ⟩

theorem closeEscrow_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 7) : 2 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := attempt_of_old_exactly Close.escrow_member bounds long tag ok
  exact d.enough

theorem closeProp_min {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (bounds : AgaveTxBounds c ms sg ix) (long : 0 < ix.size) (ok : govOk c pid ms sg ix = true)
    (tag : byteArrayRead ix 0 = 9) : 3 ≤ ms.length := by
  obtain ⟨d, _, _, rfl, _⟩ := attempt_of_old_exactly Close.proposal_member bounds long tag ok
  exact d.enough

structure CloseEscrowStepFacts (c : Chain) (pid : Pubkey) (escrow owner : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop extends
    Drained c (runGov c pid (escrow :: owner :: rest) sg ix) escrow.key owner.key where
  ownerSig : owner.key ∈ sg
  escSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat
  escMagic : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = GOV_ESCROW_MAGIC
  escOwner : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).owner = owner.key
  escAmt0 : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount = 0
  escUnlocked : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot ≤ c.slot

theorem closeEscrow_step_facts {c : Chain} {pid : Pubkey} {escrow owner : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c (escrow :: owner :: rest) sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 7) (hOk : govOk c pid (escrow :: owner :: rest) sg ix = true) :
    CloseEscrowStepFacts c pid escrow owner rest sg ix := by
  obtain ⟨(d : Audit.CloseEscrow), rfl, rfl, metas, rfl, rfl, ok, ends⟩ :=
    attempt_of_old_exactly Close.escrow_member hB.1 hPos hOp hOk
  have key (i : Fin 2) : d.key i = ((escrow :: owner :: rest)[i.val]'(by
      simp only [List.length_cons]
      omega)).key := by
    change (d.metas[i.val]'_).key = _
    simp only [metas]
  have escrowKey : d.key 0 = escrow.key := key 0
  have ownerKey : d.key 1 = owner.key := key 1
  have allowed := (Close.escrow_whoCan d).mp ok
  obtain ⟨closed, only, -⟩ := Close.escrow_effect d ok
  have drained := Drained.of d ok ends closed only allowed.escrow.2.1
  have same : d.escrow.old = d.c.acctOrEmpty escrow.key := congrArg d.c.acctOrEmpty escrowKey
  have record : d.escrow.before = VoteEscrow.readBytes (d.c.acctOrEmpty escrow.key).data :=
    congrArg (fun a : ChainAcct => VoteEscrow.readBytes a.data) same
  rw [escrowKey, ownerKey] at drained
  exact {
    toDrained := drained
    ownerSig := ownerKey ▸ allowed.owner.1
    escSz := same ▸ allowed.escrow.2.2.2.1
    escMagic := same ▸ allowed.escrow.2.2.2.2
    escOwner := record ▸ allowed.owner.2.2.trans ownerKey
    escAmt0 := record ▸ allowed.empty
    escUnlocked := record ▸ allowed.over }

structure ClosePropStepFacts (c : Chain) (pid : Pubkey) (prop realm dest : TxAccMeta) (rest : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Prop extends
    Drained c (runGov c pid (prop :: realm :: dest :: rest) sg ix) prop.key dest.key where
  propSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat

theorem closeProp_step_facts {c : Chain} {pid : Pubkey} {prop realm dest : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : GovTxBounds c (prop :: realm :: dest :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 9)
    (hOk : govOk c pid (prop :: realm :: dest :: rest) sg ix = true) :
    ClosePropStepFacts c pid prop realm dest rest sg ix := by
  obtain ⟨(d : Audit.CloseProposal), rfl, rfl, metas, rfl, rfl, ok, ends⟩ :=
    attempt_of_old_exactly Close.proposal_member hB.1 hPos hOp hOk
  have key (i : Fin 3) : d.key i = ((prop :: realm :: dest :: rest)[i.val]'(by
      simp only [List.length_cons]
      omega)).key := by
    change (d.metas[i.val]'_).key = _
    simp only [metas]
  have propKey : d.key 0 = prop.key := key 0
  have destKey : d.key 2 = dest.key := key 2
  have allowed := (Close.proposal_whoCan d).mp ok
  obtain ⟨closed, only, -⟩ := Close.proposal_effect d ok
  have drained := Drained.of d ok ends closed only allowed.proposal.2.1
  have same : d.proposal.old = d.c.acctOrEmpty prop.key := congrArg d.c.acctOrEmpty propKey
  rw [propKey, destKey] at drained
  exact { toDrained := drained, propSz := same ▸ allowed.proposal.2.2.2.1 }

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
