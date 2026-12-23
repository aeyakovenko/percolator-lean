import LeanSVM.Verify.DslCalleeCompRouterInv
import Percolator.Core.Proofs.ClaimReward
import Percolator.Core.Proofs.Program
import Percolator.Reward.Audit.ClaimArrives
import Percolator.Reward.Proofs.StartEpochPromises

/-!
# Percolator.Reward.Proofs.ClaimArrives

`ClaimArrives`: the quote vault after a `StartEpoch` whose call ran Percolator Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Audit.StartEpoch

private theorem asked {ix : ByteArray} {v : UInt64} (data : ix.data.toList = IxOp.claimReward :: u64ToLeBytes v) :
    byteArrayReadU64 ix 1 = v ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimReward := by
  obtain rfl : ix = ⟨(IxOp.claimReward :: u64ToLeBytes v).toArray⟩ := by
    apply ByteArray.ext
    rw [← data, Array.toArray_toList]
  refine ⟨LeanSVM.Verify.DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_, Nat.succ_pos _, rfl⟩
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- One instruction of Core with the accounts and data of the claim moves `amount` from `vault` to `dest`. -/
private theorem corePays {core dex market authority mint vault dest token : Pubkey} {amount : UInt64}
    {c c' : Chain}
    (ran : CalleeRan core Percolator.Core.program (IxOp.claimReward :: u64ToLeBytes amount)
      [(dex, true, false), (market, true, false), (authority, false, true), (mint, false, false),
        (vault, true, false), (dest, true, false), (token, false, false)] c c')
    (some_ : amount ≠ 0) :
    (c.acctOrEmpty dest).data.size = 165 ∧
    Percolator.Core.Audit.OnlyBalance (c.acctOrEmpty dest) (c'.acctOrEmpty dest) ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + amount.toNat := by
  obtain ⟨inner, linked, returns, signers, ix, post, policy, unlinked, data, -, bounds, run, rfl⟩ := ran
  obtain ⟨askedIs, long, byte⟩ := asked data
  let d : Percolator.Core.Audit.ClaimReward.Call :=
    ⟨c, core, signers, ix, metasOf [(dex, true, false), (market, true, false), (authority, false, true),
        (mint, false, false), (vault, true, false), (dest, true, false), (token, false, false)],
      inner, linked, returns, (by decide : 7 ≤ 7), bounds, ⟨long, byte⟩, policy, unlinked⟩
  have entry : Percolator.Core.Impl.ClaimReward.claimEntry ACC_MEM_LO d.start = .ok () post :=
    (Percolator.Core.routes (by simp [Percolator.Core.rows] :
      (IxOp.claimReward, Percolator.Core.Impl.ClaimReward.claimEntry) ∈ Percolator.Core.rows)
      _ _ _ _ _ d.start d.fits rfl long byte).symm.trans run
  have committed : d.committed = commitIx c d.metas signers post := by
    unfold Attempt.committed
    rw [entry]
  have paid := Percolator.Core.Audit.ClaimReward.tokensArrive d ⟨post, entry⟩
  have amountIs : d.amount = amount := by
    have same : d.asked = amount := askedIs
    unfold Percolator.Core.Audit.ClaimReward.Call.amount
    rw [same, ite_eq_right some_]
  rw [amountIs, committed] at paid
  exact ⟨paid.2.2.destination.2.1, paid.2.2.destinationBytes, paid.2.2.arrived⟩

theorem claimArrives : ClaimArrives := by
  intro d ok some_ deployed
  obtain ⟨x, a, b, r⟩ := ran d ok
  have count : 10 ≤ d.metas.length := Nat.le_of_eq r.ten.symm
  have linkedRun : RanLinked d.linked d.cpi startEntry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
    obtain ⟨post, run⟩ := ok
    have committed : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [run]
    have calls : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [run]
    rw [dispatch_eq (st := d.start) d.fits rfl d.opcode.1 d.opcode.2] at run
    unfold startEpochEntry at run
    have inner := (CheckedDispatch.exactly_ok (st := d.start) d.fits rfl run (by decide)).2
    rw [handle_eq] at inner
    exact ⟨d.start, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, d.policy, d.unlinked, inner,
      committed, calls.symm⟩
  have program : x.key claimCall.progSlot = d.core.key := r.named.core
  have claimed : (a.claim != 0) = true := bne_iff_ne.mpr (r.claim.symm ▸ some_)
  have inputs := r.isInputs count
  have all := Handler.accepted_signed_all startEpoch (call := claimCall) (start_safe _) (start_bounded _)
    claim_sized rfl d.fits linkedRun count (inputs ▸ r.readEval) r.computed claimed
    (inputs ▸ program.symm ▸ deployed.1)
  dsimp only at all
  rw [← inputs] at all
  have entries : Handler.calledWith x claimCall a d.c.slot b =
      [(d.dex.key, true, false), (d.market.key, true, false), (d.authority.key, false, true),
        (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
        (d.token.key, false, false)] := by
    rw [← r.named.dex, ← r.named.market, ← r.named.authority, ← r.named.quoteMint, ← r.named.dexVault,
      ← r.named.quoteVault, ← r.named.token]
    rfl
  have data : (claimCall.data a d.c.slot b).toBytes = IxOp.claimReward :: u64ToLeBytes d.claim := by
    rw [← r.claim]
    rfl
  rw [program, entries, data] at all
  obtain ⟨c₁, c₀, after, wrote, same, run, holds⟩ := all.ran deployed
  obtain ⟨tokenSize, balance, arrived⟩ := corePays run some_
  have untouched : c₁.acctOrEmpty d.quoteVault.key = d.c.acctOrEmpty d.quoteVault.key := by
    refine wrote.others _ fun member => ?_
    simp only [List.map_ofFn, List.mem_ofFn] at member
    obtain ⟨i, is⟩ := member
    have distinct := r.injective
    rw [← r.named.quoteVault] at is
    have at_ := distinct is
    revert at_
    match i with
    | 0 => exact fun h => by cases h
    | 1 => exact fun h => by cases h
  have start := same (d.quoteVault.key, true, false) (by simp)
  rw [untouched] at start
  have size : (after.acctOrEmpty d.quoteVault.key).data.size = (c₀.acctOrEmpty d.quoteVault.key).data.size :=
    balance.2.1
  have sizes : (c₀.acctOrEmpty d.quoteVault.key).data.size = (d.c.acctOrEmpty d.quoteVault.key).data.size := by
    have := congrArg (fun a => a.data.length) start
    simpa [CpiAccountSnapshot.of] using this
  have held := holds d.quoteVault.key false (by simp) (by rw [untouched, size, sizes])
    (by
      rw [untouched, ← sizes, tokenSize]
      decide)
  have old : d.quoteVault.old = d.c.acctOrEmpty d.quoteVault.key := rfl
  have new : d.quoteVault.committed = d.committed.acctOrEmpty d.quoteVault.key := rfl
  rw [old, new]
  have lamports := congrArg (·.lamports) start
  have owner := congrArg (·.owner) start
  have bytes := congrArg (·.data) start
  have lamports' := congrArg (·.lamports) held
  have owner' := congrArg (·.owner) held
  have bytes' := congrArg (·.data) held
  simp only [CpiAccountSnapshot.of] at lamports owner bytes lamports' owner' bytes'
  have oldData : (c₀.acctOrEmpty d.quoteVault.key).data = (d.c.acctOrEmpty d.quoteVault.key).data :=
    ByteArray.ext (Array.toList_inj.mp bytes)
  have newData : (d.committed.acctOrEmpty d.quoteVault.key).data = (after.acctOrEmpty d.quoteVault.key).data :=
    ByteArray.ext (Array.toList_inj.mp bytes')
  have oldOwner : (c₀.acctOrEmpty d.quoteVault.key).owner = (d.c.acctOrEmpty d.quoteVault.key).owner :=
    pubkeyToBytes_injective owner
  have newOwner : (d.committed.acctOrEmpty d.quoteVault.key).owner = (after.acctOrEmpty d.quoteVault.key).owner :=
    pubkeyToBytes_injective owner'
  unfold Percolator.Core.Audit.OnlyBalance Percolator.Core.Audit.OnlyBytes ChainAcct.splAmount
    ChainAcct.splIsNative at *
  rw [newData, newOwner, lamports', ← oldData, ← oldOwner, ← lamports]
  exact ⟨balance, arrived⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.StartEpoch.claimArrives"

end Percolator.Reward.Proofs.StartEpoch
