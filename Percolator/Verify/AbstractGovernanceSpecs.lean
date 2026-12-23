import Percolator.Governance.Proofs.GovDslEq
import Percolator.Governance.Proofs.Close
import Percolator.Governance.Proofs.Decide
import Percolator.Governance.Proofs.Helpers
import Percolator.Governance.Proofs.LockPromises
import Percolator.Governance.Proofs.OpenRealm
import Percolator.Governance.Proofs.Propose
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.TxEnv
import Percolator.Verify.AbstractGovernanceSpecsCore
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule
namespace Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Governance.Proofs (Close.proposal_whoCan Decide.finalize_whoCan Decide.finalize_effect
  Lock.lock_effect Lock.unlock_effect Lock.unlock_works
  OpenRealm.whoCan OpenRealm.effect Propose.whoCan Propose.effect)
open Percolator.Governance.Audit (Finalize.WhoCan Finalize.Effect LockCoins.Effect UnlockCoins.Effect
  OpenRealm.WhoCan OpenRealm.Effect
  Propose.WhoCan Propose.Effect)
/-! ## 4. Record allocation: System-program calls only -/
/-- One System-program call: the trace grows by one invocation whose program key is `sysProg.key`. -/
abbrev SystemCall (sysProg : AccountView) (spent : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat - spent ≤ t.stackSp.toNat ∧ ∃ inv, t.cpiTrace = s.cpiTrace ++ [inv] ∧ inv.progKeyPtr = keyPtr sysProg
set_option hygiene false in
/-- Closes `SystemCall` after `svm_symexec`: the preparation writes keep the CPI trace and the stack pointer of
    the allocation, and the successful invocation appends one entry whose program key is the header's. -/
local macro "system_call " defs:ident* : tactic => `(tactic| (
  unfold $defs* at run
  svm_symexec run
  repeat cases ‹_ = SvmStep.ok () _›
  subst_vars
  have sp : (s.stackSp - _).toNat - 0 ≤ _ := hstack.1
  exact ⟨by omega, _, (sysInvokeSignedC_cpiTrace_spec _ _ _ _ _ _ _ _ hcpi).1 rfl,
    (memReadU64_eq_readU64 ..).trans hwriteInstruction_1.program⟩))
theorem transfer_trace {sysProg a b : AccountView} {l : UInt64} {s t : SvmState} (room : 200 ≤ s.stackSp.toNat)
    (run : systemTransfer sysProg a b l s = .ok () t) : SystemCall sysProg 200 s t := by
  system_call systemTransfer
theorem allocate_trace {sysProg a : AccountView} {size seeds : UInt64} {s t : SvmState}
    (room : 144 ≤ s.stackSp.toNat) (run : Token2022.systemAllocateWithSeeds sysProg a size seeds 4 s = .ok () t) :
    SystemCall sysProg 144 s t := by
  system_call Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup
theorem assign_trace {sysProg a : AccountView} {owner seeds : UInt64} {s t : SvmState}
    (room : 168 ≤ s.stackSp.toNat) (run : Token2022.systemAssignWithSeeds sysProg a owner seeds 4 s = .ok () t) :
    SystemCall sysProg 168 s t := by
  system_call Token2022.systemAssignWithSeeds Token2022.writeSignerGroup
/-- `allocTail` invokes only the System program: every invocation it appends to the CPI trace names
    `sysProg.key` as its program. -/
theorem allocTail_system_only {payer acc sysProg : AccountView} {progId buf : Ptr} {size lamports : UInt64}
    {s t : SvmState} (room : 512 ≤ s.stackSp.toNat)
    (run : allocTail payer acc sysProg progId size lamports buf s = .ok () t) :
    ∃ invs, t.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg := by
  unfold allocTail at run
  split at run
  case' isTrue =>
    obtain ⟨_, u, paid, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp, inv, grown, prog⟩ := transfer_trace (by omega) paid
  all_goals
    obtain ⟨_, w, sized, owned⟩ := (bind_ok_iff ..).mp run
    obtain ⟨sp₂, inv₂, grown₂, prog₂⟩ := allocate_trace (by omega) sized
    obtain ⟨-, inv₃, grown₃, prog₃⟩ := assign_trace (by omega) owned
  · exact ⟨[inv, inv₂, inv₃], by simp [*], by simp [*]⟩
  · exact ⟨[inv₂, inv₃], by simp [*], by simp [*]⟩
/-- What a successful record allocation checked in `s`, left untouched up to `mid` (the state handed to the
    System program) and invoked up to `s'`. The System program is pinned by its all-zero key, the record sits at
    the canonical program address of `[tag, k1, k2]`, the prefix writes no byte of the account input region (no
    realm, escrow, config, pool or token account) and invokes nothing, and every invocation of the whole
    instruction names `sysProg.key` as its program: no token-program call, so no `MintTo` and no transfer. -/
abbrev Allocated (s mid s' : SvmState) (acc sysProg : AccountView) (progId : Ptr) (tag : UInt32) (k1 k2 : Ptr)
    (len : UInt64) : Prop :=
  accKey s sysProg = systemProgId ∧ AtCanonicalPda s acc progId tag k1 k2 len ∧ WritesOnly s mid [] ∧
  mid.cpiTrace = s.cpiTrace ∧
  ∃ invs, s'.cpiTrace = s.cpiTrace ++ invs ∧ ∀ inv ∈ invs, inv.progKeyPtr = keyPtr sysProg
theorem allocated {payer acc sysProg : AccountView} {progId k1 k2 buf : Ptr} {tag : UInt32}
    {len size lamports : UInt64} {s mid s' : SvmState} (hLo : 616 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pre : allocPrefix acc sysProg progId tag k1 k2 len s = .ok buf mid)
    (tail : allocTail payer acc sysProg progId size lamports buf mid = .ok () s') :
    Allocated s mid s' acc sysProg progId tag k1 k2 len := by
  have run := pre
  unfold allocPrefix at pre run
  svm_symexec pre
  obtain ⟨-, run⟩ := SymExec.step_checkSystemProg run
  obtain ⟨b, u, derive, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  have quiet : mid.cpiTrace = s.cpiTrace := hpost ▸ derivePda_trace ⟨by omega, hHi⟩ derive
  exact ⟨hsysProg, atCanonicalPda (len := len) hF₁ hHi hderivePda hreq, fun x high _ =>
    input_mem_kept hF₁ hHi x (by omega), quiet, quiet ▸ allocTail_system_only (Nat.le_trans (by omega) hstack.1) tail⟩
theorem drainClosedAccount_effect {acc dest : AccountView} {s s' : SvmState}
    (h : drainClosedAccount acc dest s = .ok () s')
    (hAccLam : (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hDestLam : (dest + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64)
    (hMagic : (dataPtr acc).toNat + 4 ≤ 2 ^ 64)
    (hAccMagicDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dataPtr acc) 4)
    (hLamDisj : spansDisjoint (acc + ABI.accLamportsOffset) 8 (dest + ABI.accLamportsOffset) 8)
    (hDestMagicDisj : spansDisjoint (dest + ABI.accLamportsOffset) 8 (dataPtr acc) 4) :
    s'.readU32 (dataPtr acc) = DEAD_MAGIC ∧
    s'.readU64 (acc + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (dest + ABI.accLamportsOffset) =
      s.readU64 (dest + ABI.accLamportsOffset) + s.readU64 (acc + ABI.accLamportsOffset) := by
  unfold drainClosedAccount at h
  svm_symexec h
  have _redundant := hAccMagicDisj
  rw [← UInt64.add_zero (dataPtr acc)] at hDestMagicDisj ⊢
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
abbrev DrainTargetChoice (_s : SvmState) (owner dest target : AccountView) (_ownerIdx : UInt8) : Prop :=
  target = dest ∨ target = owner
/-- What a successful `CastVote` checked in `s` and wrote in `s'`. The vote record sits at the canonical address
    of `[TAG_GOV_VOTE, prop.key, voter.key]`, so a voter has exactly one record per proposal. The signer is the
    escrow owner, the escrow keeps its `amount` and `owner`, and its lock moves to exactly
    `max(unlockSlot, votingEndSlot)`. -/
abbrev VoteCast (s s' : SvmState) (prop escrow voteRec voter : AccountView) (progId : Ptr) : Prop :=
  let p := GovProposal.read s (dataPtr prop)
  let e := VoteEscrow.read s (dataPtr escrow)
  let v := VoteRecord.read s (dataPtr voteRec)
  let vMagic := s.readU32 (dataPtr voteRec + VoteRecord.magicOff)
  let sameProp := vMagic == GOV_VOTE_MAGIC && decide (v.realm = p.realm) && v.proposalId == p.proposalId
  s.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧ e.owner = readPubkey s (keyPtr voter) ∧ e.realm = p.realm ∧
  s.slot.toNat < p.votingEndSlot.toNat ∧ 0 < e.amount.toNat ∧
  (vMagic = 0 ∨ vMagic = GOV_VOTE_MAGIC) ∧ (sameProp = false ∨ v.voted = 0) ∧
  AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
  (SpanValid (dataPtr prop) GovProposal.size → SpanValid (dataPtr escrow) VoteEscrow.size →
    SpanValid (dataPtr voteRec) VoteRecord.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr escrow) VoteEscrow.size →
    spansDisjoint (dataPtr voteRec) VoteRecord.size (dataPtr prop) GovProposal.size →
    spansDisjoint (dataPtr escrow) VoteEscrow.size (dataPtr prop) GovProposal.size →
    (VoteRecord.read s' (dataPtr voteRec)).voted = 1 ∧
    (VoteEscrow.read s' (dataPtr escrow)).unlockSlot.toNat = max e.unlockSlot.toNat p.votingEndSlot.toNat ∧
    (VoteEscrow.read s' (dataPtr escrow)).amount = e.amount ∧
    (VoteEscrow.read s' (dataPtr escrow)).owner = e.owner ∧
    (GovProposal.read s' (dataPtr prop)).yesVotes.toNat = p.yesVotes.toNat + e.amount.toNat ∧
    WritesOnly s s' [(dataPtr voteRec, VoteRecord.size), (dataPtr escrow, VoteEscrow.size),
      (dataPtr prop, GovProposal.size)])
theorem gov_castVote_no_double_vote_and_locks_past_end (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCastVote input s = .ok () s') :
    CpiHandlerFree (handleCastVote input) ∧ ∃ n prop ix progId escrow voteRec voter,
      parseIxOnly input s = .ok (n, prop, ix, progId) s ∧ nextCursor prop s = .ok escrow s ∧
      nextCursor escrow s = .ok voteRec s ∧ nextCursor voteRec s = .ok voter s ∧
      VoteCast s s' prop escrow voteRec voter progId := by
  refine ⟨by cpi_free, ?_⟩
  rw [handleCastVote_eq] at h
  unfold checkRec checkSized checkPdaKey at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hreq_9, hkey,
    hreq_16, hF₁.slotEq ▸ UInt64.lt_iff_toNat_lt.mp hreq_20, UInt64.lt_iff_toNat_lt.mp hreq_21, hreq_18,
    by simpa [VoteRecord.read, GovProposal.read] using hreq_19,
    atCanonicalPda hF₁ hHi hderivePda hreq_17, fun validProp validEscrow validRec _ _ _ => ?_⟩
  exact ⟨by svm_struct_update, (congrArg UInt64.toNat (by svm_struct_update)).trans (maxU64_toNat ..),
    by svm_struct_update, by svm_struct_update,
    (congrArg UInt64.toNat (by svm_struct_update)).trans (MathAuto.toNat_add_eq hadd), by close_writes_only hframe⟩
open LeanSVM.Verify.StructFrameAuto
theorem gov_closeVoteRecord_owner_signed_and_drains (input : Ptr) (s s' : SvmState)
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCloseVoteRecord input s = .ok () s') :
    ∃ n voteRec ix progId prop voter dest target entry pre,
      parseIxOnly input s = .ok (n, voteRec, ix, progId) s ∧
      nextCursor voteRec s = .ok prop s ∧
      nextCursor prop s = .ok voter s ∧
      nextCursor voter s = .ok dest s ∧
      SymExec.SymFrame (fun _ => False) s entry ∧
      entry.readU8 (voter + ABI.accIsSignerOffset) ≠ 0 ∧
      (VoteRecord.read entry (dataPtr voteRec)).voter = readPubkey entry (keyPtr voter) ∧
      AtCanonicalPda s voteRec progId TAG_GOV_VOTE (keyPtr prop) (keyPtr voter) 32 ∧
      DrainTargetChoice pre voter dest target 2 ∧
      (((readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (((VoteRecord.read entry (dataPtr voteRec)).realm = (GovProposal.read entry (dataPtr prop)).realm ∧
            (VoteRecord.read entry (dataPtr voteRec)).proposalId =
              (GovProposal.read entry (dataPtr prop)).proposalId) →
          (GovProposal.read entry (dataPtr prop)).votingEndSlot.toNat ≤ entry.slot.toNat)) ∨
        (readPubkey entry (ownerPtr prop) = readPubkey entry progId ∧
          entry.readU64 (prop + ABI.accDataLenOffset) = GovProposal.size ∧
          entry.readU32 (dataPtr prop + GovProposal.magicOff) = DEAD_MAGIC) ∨
        (readPubkey entry (ownerPtr prop) ≠
          readPubkey entry progId)) ∧
      (VoteRecord.read pre (dataPtr voteRec)).voted = 0 ∧
      drainClosedAccount voteRec target pre = .ok () s' := by
  rw [handleCloseVoteRecord_eq] at h
  unfold checkRec checkPdaKey resolveDrainDest at h
  svm_symexec +split h
  all_goals
    exact ⟨_, _, _, _, prop, voter, dest, _, s₁, _, hparse, hcursor, hcursor_1, hcursor_2, hF₁, hreq_7,
      by simpa [VoteRecord.read] using hreq_8, atCanonicalPda hF₁ hHi hderivePda hreq_5, by simp [DrainTargetChoice],
      by grind [VoteRecord.read, GovProposal.read, UInt64.le_iff_toNat_le], by svm_struct_update, h⟩
theorem gov_closeVoteRecord_later_slots_cannot_cast
    (inputClose inputCast : Ptr) (sClose sClose' sCast sCast' : SvmState)
    (hLoClose : 145 ≤ sClose.stackSp.toNat) (hHiClose : sClose.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLoCast : 145 ≤ sCast.stackSp.toNat) (hHiCast : sCast.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (close : handleCloseVoteRecord inputClose sClose = .ok () sClose')
    (cast : handleCastVote inputCast sCast = .ok () sCast') :
    ∃ nClose voteRecClose ixClose progIdClose propClose voterClose destClose entryClose
      nCast propCast ixCast progIdCast escrowCast voteRecCast voterCast,
      parseIxOnly inputClose sClose = .ok (nClose, voteRecClose, ixClose, progIdClose) sClose ∧
      nextCursor voteRecClose sClose = .ok propClose sClose ∧
      nextCursor propClose sClose = .ok voterClose sClose ∧
      nextCursor voterClose sClose = .ok destClose sClose ∧
      SymExec.SymFrame (fun _ => False) sClose entryClose ∧
      parseIxOnly inputCast sCast = .ok (nCast, propCast, ixCast, progIdCast) sCast ∧
      nextCursor propCast sCast = .ok escrowCast sCast ∧
      nextCursor escrowCast sCast = .ok voteRecCast sCast ∧
      nextCursor voteRecCast sCast = .ok voterCast sCast ∧
      (((readPubkey entryClose (ownerPtr propClose) = readPubkey entryClose progIdClose ∧
          entryClose.readU64 (propClose + ABI.accDataLenOffset) = GovProposal.size ∧
          entryClose.readU32 (dataPtr propClose + GovProposal.magicOff) = GOV_PROP_MAGIC) ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).realm =
          (GovProposal.read entryClose (dataPtr propClose)).realm ∧
        (VoteRecord.read entryClose (dataPtr voteRecClose)).proposalId =
          (GovProposal.read entryClose (dataPtr propClose)).proposalId) →
        sClose.slot.toNat ≤ sCast.slot.toNat →
        (GovProposal.read entryClose (dataPtr propClose)).votingEndSlot =
          (GovProposal.read sCast (dataPtr propCast)).votingEndSlot →
        False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, -, -, -, -, hCloseInfo, -, -⟩ :=
    gov_closeVoteRecord_owner_signed_and_drains inputClose sClose sClose' hLoClose hHiClose close
  obtain ⟨-, _, _, _, _, _, _, _, hpCast, hh1, hh2, hh3, hCastInfo⟩ :=
    gov_castVote_no_double_vote_and_locks_past_end inputCast sCast sCast' hLoCast hHiCast cast
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpClose, hc1, hc2, hc3, hEntryClose, hpCast, hh1, hh2, hh3,
    by grind [hEntryClose.slotEq]⟩
/-- After a proposal could be closed, `FinalizeProposal` refuses every proposal with the same end of voting in a realm
    with the same voting period, at that slot and at every later one. -/
theorem gov_closeProposal_later_slots_cannot_finalize (d : Percolator.Governance.Audit.CloseProposal) (closed : d.ok)
    (f : Percolator.Governance.Audit.Finalize) (later : d.c.slot.toNat ≤ f.c.slot.toNat)
    (sameEnd : f.proposal.before.votingEndSlot = d.proposal.before.votingEndSlot)
    (samePeriod : f.realm.before.votingPeriodSlots = d.realm.before.votingPeriodSlots) : ¬ f.ok := by
  intro ok
  have over := ((Close.proposal_whoCan d).mp closed).over
  have before := ((Decide.finalize_whoCan f).mp ok).time.2
  rw [sameEnd, samePeriod] at before
  omega
/-- Participation is risk-free. Compiled-handler facts, one conjunct per instruction:
    1. `InitGovRealm`: the promises in `Governance/Audit/OpenRealm.lean`. The mint has no freeze authority, the vault
       has no delegate and no close authority, and the realm names that vault.
    2. `CreateProposal`: the promises in `Governance/Audit/Propose.lean`. It changes only the realm's next number
       and the new proposal.
    3. `CastVote` is CPI-free, is signed by the escrow owner, keeps the escrow `amount` and `owner`, and moves
       its lock to exactly `max(unlockSlot, votingEndSlot)`.
    4. `FinalizeProposal`: the promises in `Governance/Audit/Decide.lean`. It changes only `passed` of the proposal.
    5. and 6. `LockVoteCoins` and `UnlockVoteCoins`: the promises in `Governance/Audit/Lock.lean`.
    By `WritesOnly.escrow_kept`, every escrow record outside the listed writes keeps all its fields, so no
    instruction reduces another voter's `amount`, changes an `owner`, or moves another escrow's `unlockSlot`:
    the only write to `unlockSlot` of an existing escrow is the owner-signed `CastVote`. -/
theorem gov_participation_risk_free :
    OpenRealm.WhoCan ∧ OpenRealm.Effect ∧
    Propose.WhoCan ∧ Propose.Effect ∧
    (∀ input s s', 145 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleCastVote input s = .ok () s' → CpiHandlerFree (handleCastVote input) ∧
        ∃ n prop ix progId escrow voteRec voter, parseIxOnly input s = .ok (n, prop, ix, progId) s ∧
        nextCursor prop s = .ok escrow s ∧ nextCursor escrow s = .ok voteRec s ∧
        nextCursor voteRec s = .ok voter s ∧ VoteCast s s' prop escrow voteRec voter progId) ∧
    Finalize.WhoCan ∧ Finalize.Effect ∧
    LockCoins.Effect ∧ UnlockCoins.Effect :=
  ⟨OpenRealm.whoCan, OpenRealm.effect, Propose.whoCan, Propose.effect,
    gov_castVote_no_double_vote_and_locks_past_end, Decide.finalize_whoCan, Decide.finalize_effect,
    Lock.lock_effect, Lock.unlock_effect⟩
/-- The governance program has no mint authority and no treasury: realm setup, proposal creation, voting and
    finalization are CPI-free. A lock and an unlock change only the escrow record and the two token accounts, so not
    the mint (`LockCoins.Effect`, `UnlockCoins.Effect`). `AllocVoteRecord` invokes only the System
    program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
theorem gov_no_mint_authority_or_treasury (input : Ptr) :
    CpiHandlerFree (handleInitGovRealm input) ∧ CpiHandlerFree (handleCreateProposal input) ∧
    CpiHandlerFree (handleCastVote input) ∧ CpiHandlerFree (handleFinalizeProposal input) :=
  ⟨by cpi_free, by cpi_free, by cpi_free, by cpi_free⟩
/-- `AllocVoteRecord` (op 6) checks the canonical vote record address and invokes only the System program.
    The prefix is CPI-free, pins `sysProg` to the all-zero System program key, requires `voteRec` at the canonical
    address of `["govr", proposalKey, voterKey]` and writes no account data (`Allocated`). The rest of the
    instruction is `allocTail`: SDK `Transfer`, `Allocate` and `Assign` calls, and every invocation in the CPI
    trace names `sysProg.key`. No token-program call exists on this path, so it cannot mint or move coins, and by
    `WritesOnly.escrow_kept` no `GovRealm` or `VoteEscrow` byte is written by the program. -/
theorem gov_allocVoteRecord_system_only_and_canonical_pda (input : Ptr) (s s' : SvmState)
    (hLo : 616 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleAllocVoteRecord input s = .ok () s') :
    CpiHandlerFree (allocVotePrefix input) ∧
    handleAllocVoteRecord input = (allocVotePrefix input >>= fun a =>
      allocTail a.1 a.2.1 a.2.2.1 a.2.2.2.1 VoteRecord.size a.2.2.2.2.1 a.2.2.2.2.2) ∧
    ∃ n payer ix progId voteRec sysProg args mid, parseIxOnly input s = .ok (n, payer, ix, progId) s ∧
      nextCursor payer s = .ok voteRec s ∧ nextCursor voteRec s = .ok sysProg s ∧
      allocVotePrefix input s = .ok args mid ∧ args.2.1 = voteRec ∧ args.2.2.1 = sysProg ∧
      Allocated s mid s' voteRec sysProg progId TAG_GOV_VOTE (ix.ptr + 9) (ix.ptr + 41) 32 := by
  refine ⟨by cpi_free, rfl, ?_⟩
  obtain ⟨args, mid, pre, tail⟩ := (bind_ok_iff ..).mp h
  have run := pre
  rw [allocVotePrefix_eq] at pre
  svm_symexec pre
  obtain ⟨buf, u, alloc, ⟨⟩⟩ := (bind_ok_iff ..).mp pre
  exact ⟨_, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, run, rfl, rfl, allocated hLo hHi alloc tail⟩
/-- `story_theorem name := a ∧ b ∧ c` states and proves the conjunction of the listed theorems under one name. -/
syntax (docComment)? "story_theorem " ident " := " sepBy1(ident, " ∧ ") : command
macro_rules
  | `($[$doc:docComment]? story_theorem $name := $[$parts]∧*) => do
    let ty ← parts.pop.foldrM (fun part ty => `(type_of% @$part ∧ $ty)) (← `(type_of% @$(parts.back!)))
    `($[$doc]? theorem $name : $ty := ⟨$[@$parts],*⟩)
/-- User story: a voter cannot lose tokens. No instruction reduces or redirects another voter's escrow
    (`gov_participation_risk_free`), the single unfreezable vault covers every escrow at once
    (`gov_escrow_solvency_trace`), the owner can always take the coins out when the lock is over (`unlock_works`), the
    program holds no mint authority or treasury (`gov_no_mint_authority_or_treasury`), and record allocation calls
    only the System program (`gov_allocVoteRecord_system_only_and_canonical_pda`). -/
story_theorem story_gov_voter_cannot_lose_tokens := gov_participation_risk_free ∧ gov_escrow_solvency_trace ∧
  Lock.unlock_works ∧ gov_no_mint_authority_or_treasury ∧
  gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: no vote counts twice. A vote needs the unused record at the one canonical address of
    `(proposal, voter)` and marks it, one key tuple has one canonical address, and allocating that record only
    calls the System program, which cannot reset a program-owned record. -/
story_theorem story_gov_no_vote_counts_twice := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_allocVoteRecord_system_only_and_canonical_pda
/-- User story: a proposal passes only with a strict coin majority, and time cannot be gamed. Finalization needs
    `2 * yes > max(snapshot, live)` inside the voting window, a vote locks its coins past the window end, and an
    escrow can exit only once every proposal it voted on is closed for voting. -/
story_theorem story_gov_majority_and_no_time_attack := Decide.finalize_whoCan ∧ Decide.finalize_effect ∧
  strictMajority_iff ∧ gov_castVote_no_double_vote_and_locks_past_end ∧
  Lock.unlock_effect
end Percolator.Verify.AbstractGovernanceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovernanceSpecs."
