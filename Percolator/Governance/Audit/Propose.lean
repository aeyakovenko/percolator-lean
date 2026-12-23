import Percolator.Governance.Audit.Vocabulary

/-!
# Op 3: CreateProposal

A proposal says what should change, and until when the coins of the realm can vote on it. Data: the op, the kind of
action, the kind of target, the new value (8 bytes), the target (32 bytes), the receipt program (32 bytes).
-/
set_option autoImplicit false

namespace Percolator.Governance.Audit
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule

/-- The four kinds of proposals. -/
def IsKind (kind : UInt8) : Prop := kind = ADD_TARGET ∨ kind = SET_WEIGHT ∨ kind = SET_RATE ∨ kind = VETO

/-- 1. A proposal that is opened holds exactly what the instruction says, has no votes, and has not passed. Its kind is
    one of the four that exist. It can be voted on for the whole voting period of its realm, counted from now. The
    period comes from the realm, not from the instruction, and the end does not wrap past the largest slot. Its number
    is the next one of the realm, so no two proposals of a realm have the same number. The account signed, was unused,
    and stays an account of this program. The recorded supply is the number of coins that exist now. Burning coins
    during the vote does not lower the majority that `FinalizeProposal` asks for, and minting coins raises it: it takes
    the larger of the recorded supply and the supply at that time. Nothing else changes, in particular no other
    proposal and nothing else in the realm. -/
def ProposalIsAsAsked : Prop := ∀ pid signers data c c' realm proposal mint,
  Did pid 3 [realm, proposal, mint] signers data c c' →
  let r := realmAt c realm
  let supply := (c.acctOrEmpty mint).splSupply
  75 ≤ data.size ∧ IsKind (byteArrayRead data 1) ∧ proposal ∈ signers ∧
  IsRealm pid c realm ∧ mint = r.mint ∧ 0 < supply ∧ (proposalAt c proposal).magic = 0 ∧
  IsProposal pid c' proposal ∧ proposalAt c' proposal =
    { magic := GOV_PROP_MAGIC, passed := 0, realm := realm, proposalId := r.nextProposalId
      actionKind := byteArrayRead data 1, targetKind := byteArrayRead data 2, newValue := byteArrayReadU64 data 3
      targetKey := byteArrayReadPubkey data 11, receiptProgram := byteArrayReadPubkey data 43
      votingEndSlot := c.slot + r.votingPeriodSlots, snapshotSupply := supply, yesVotes := 0 } ∧
  c.slot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 ∧
  realmAt c' realm = { r with nextProposalId := r.nextProposalId + 1 } ∧ r.nextProposalId.toNat + 1 < 2 ^ 64 ∧
  OnlyData c c' realm ∧ OnlyData c c' proposal ∧ OnlyChanges c c' [realm, proposal]

/-- 2. Anyone can open a proposal of the four kinds at any time: no key of the realm, no coins and no other proposal
    are needed. They bring an unused account of this program that signs. So opening is free apart from the rent of that
    account, and a list of proposals can be filled with junk. That does not change any vote or what passes. -/
def AnyoneCanPropose : Prop := ∀ pid signers metas data c realm proposal mint,
  let accounts := [realm, proposal, mint]
  let r := realmAt c realm
  UsualCall c 3 accounts [realm, proposal] signers metas data → 75 ≤ data.size →
  IsKind (byteArrayRead data 1) → proposal ∈ signers →
  IsRealm pid c realm → mint = r.mint → (c.acctOrEmpty mint).data.size = 82 → 0 < (c.acctOrEmpty mint).splSupply →
  (c.acctOrEmpty proposal).lamports ≠ 0 → (c.acctOrEmpty proposal).owner = pid →
  (c.acctOrEmpty proposal).data.size = GovProposal.size.toNat → (proposalAt c proposal).magic = 0 →
  c.slot.toNat + r.votingPeriodSlots.toNat < 2 ^ 64 → r.nextProposalId.toNat + 1 < 2 ^ 64 →
  Accepted pid 3 signers metas data c

def ProposePromises : Prop := ProposalIsAsAsked ∧ AnyoneCanPropose

/-- One proposal that is opened. -/
def ProposePromisesNV : Prop := ∃ pid realm proposal mint signers data c c',
  Did pid 3 [realm, proposal, mint] signers data c c'

end Percolator.Governance.Audit
