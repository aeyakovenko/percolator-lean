import Percolator.Insurance.Impl.InsuranceDsl

/-!
# Percolator.Insurance.Proofs.InsuranceDslEq

The insurance handlers built from `Query` / `Scalar` / `parseSlotsFlat` parts (`Impl/InsuranceDsl.lean`) equal
their straight-line text at `acb052ea`, for every input and state.
`handleCloseReceipt`, `handleRequestWithdrawK` and `handleCancelWithdraw` have the same text as there.
-/
namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open LeanSVM.Verify.DslGenericEntry
open Percolator

/-- `nextCursor` only reads, so a duplicate check may run after it instead of before. -/
private theorem requireNonDup_nextCursor_comm {β : Type} (a b : AccountView) (f : Ptr → SolanaM β) :
    (requireNonDup a >>= fun _ => AccountView.nextCursor b >>= f) =
      (AccountView.nextCursor b >>= fun p => requireNonDup a >>= fun _ => f p) := by
  funext s
  have hNext : ∃ q, AccountView.nextCursor b s = .ok q s := by
    unfold AccountView.nextCursor
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure]
    split
    all_goals exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hNext
  unfold requireNonDup AccountView.requireNonDup
  cases h : s.readU8 a == ABI.nonDupMarker
  all_goals simp only [Bind.bind, SolanaM.bind, rawLoadU8, SolanaM.require, h, hq, Bool.false_eq_true,
    ite_false, ite_true, SolanaM.pure, SolanaM.fail]

/-- A cursor that nothing uses can be dropped. -/
private theorem nextCursor_discard {β : Type} (b : AccountView) (m : SolanaM β) :
    (AccountView.nextCursor b >>= fun _ => m) = m := by
  funext s
  unfold AccountView.nextCursor
  cases h : s.readU8 b == ABI.nonDupMarker
  all_goals simp only [Bind.bind, SolanaM.bind, rawLoadU8, rawLoadU64, Pure.pure, SolanaM.pure, h,
    Bool.false_eq_true, ite_false, ite_true]

private theorem ite_bind_eq {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split
  all_goals rfl

/-- Account loading of Ops 1 and 2: every cursor first, then the ten duplicate checks. -/
theorem poolAccounts10_bind_eq {β : Type} (pool : AccountView)
    (k : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      AccountView × AccountView × AccountView → SolanaM β) :
    (poolAccounts10 pool >>= k) = (do
      let a1 ← AccountView.nextCursor pool
      let a2 ← AccountView.nextCursor a1
      let a3 ← AccountView.nextCursor a2
      let a4 ← AccountView.nextCursor a3
      let a5 ← AccountView.nextCursor a4
      let a6 ← AccountView.nextCursor a5
      let a7 ← AccountView.nextCursor a6
      let a8 ← AccountView.nextCursor a7
      let a9 ← AccountView.nextCursor a8
      requireNonDup pool
      requireNonDup a1
      requireNonDup a2
      requireNonDup a3
      requireNonDup a4
      requireNonDup a5
      requireNonDup a6
      requireNonDup a7
      requireNonDup a8
      requireNonDup a9
      k (pool, a1, a2, a3, a4, a5, a6, a7, a8, a9)) := by
  unfold poolAccounts10 LeanSVM.Verify.DslEvent.verifiedBody
  simp only [solanaM_bind_assoc, solanaM_pure_bind]
  change (requireNonDup pool >>= fun _ => AccountView.nextCursor pool >>= _) = _
  simp only [← requireNonDup.eq_1, requireNonDup_nextCursor_comm, nextCursor_discard]

/-- `handleWithdrawK` equals its text before the port. -/
theorem handleWithdrawK_eq (kind : UInt8) (input : Ptr) : handleWithdrawK kind input = (do
      let (n, pool, ix, progId) ← parseIxOnly input
      SolanaM.require (n >= 10) Err.invalidInstructionData
      let receipt  ← AccountView.nextCursor pool
      let owner    ← AccountView.nextCursor receipt
      let dex      ← AccountView.nextCursor owner
      let mkt      ← AccountView.nextCursor dex
      let destTok  ← AccountView.nextCursor mkt
      let mint     ← AccountView.nextCursor destTok
      let vaultPda ← AccountView.nextCursor mint
      let tokProg  ← AccountView.nextCursor vaultPda
      let percProg ← AccountView.nextCursor tokProg
      requireNonDup pool
      requireNonDup receipt
      requireNonDup owner
      requireNonDup dex
      requireNonDup mkt
      requireNonDup destTok
      requireNonDup mint
      requireNonDup vaultPda
      requireNonDup tokProg
      requireNonDup percProg
      let slot (i : WithdrawPos) := match i with
        | .pool => pool
        | .receipt => receipt
        | .owner => owner
        | .dex => dex
        | .mkt => mkt
        | .dest => destTok
        | .mint => mint
        | .vault => vaultPda
        | .token => tokProg
        | .core => percProg
      (withdrawAction kind).run getClockSlot (.fixed slot ix progId)) := by
  unfold handleWithdrawK
  simp only [poolAccounts10_bind_eq]
  rfl

/-- The code of `withdrawCompute` equals its old text (`withdrawComputeRun` at `acb052ea`). -/
theorem withdrawCompute_run_eq (a : WithdrawRead) (slot : UInt64) : (withdrawCompute a slot).run = (do
    let _ ← if a.cd > 0 then do
      let cdUnlock ← checkedAdd64 a.depSlot a.cd
      SolanaM.require (slot >= cdUnlock) IErr.cooldownActive
    else Pure.pure ()
    let capLimit ← if a.delay > 0 then do
      SolanaM.require (a.pendingSh > 0) IErr.withdrawNotRequested
      SolanaM.require (a.burn <= a.pendingSh) IErr.withdrawExceedsRequest
      SolanaM.require (slot >= a.unlockSlot) IErr.withdrawTimerActive
      mulDiv64 a.burn a.exitCap a.pendingSh
    else Pure.pure 0xFFFFFFFFFFFFFFFF
    let livePayout ← mulDiv64 a.burn a.ins a.totSh
    let plan := mkWithdrawPlan a capLimit livePayout
    SolanaM.require (plan.payout >= a.minPayout) IErr.minPayoutNotMet
    let _ ← if plan.payout > 0 then do
      SolanaM.require a.wDex Err.invalidAccountData
      SolanaM.require a.wMkt Err.invalidAccountData
      SolanaM.require a.wDest Err.invalidAccountData
      SolanaM.require a.wVault Err.invalidAccountData
      SolanaM.require a.tokOk PErr.invalidTokenProg
    else Pure.pure ()
    return plan) := by
  unfold withdrawCompute
  dsimp only [Verify.DslEvent.verifiedBody]
  simp only [ite_bind_eq, decide_eq_true_eq, solanaM_bind_assoc, solanaM_pure_bind]

/-- `initPoolPrefix` equals its text before the port. -/
theorem initPoolPrefix_eq (p : LeanSVM.Verify.Query.Cursor InitPos) : initPoolPrefix p = ((do
      let pool := p.slot .pool
      let payer := p.slot .payer
      let mkt := p.slot .mkt
      let dex := p.slot .dex
      let quoteMint := p.slot .mint
      let percProg := p.slot .core
      let sysProg := p.slot .sys
      let ix := p.ix
      let progId := p.pid
      SolanaM.require (ix.len >= 18) Err.invalidInstructionData
      SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable payer) Err.invalidAccountData
      checkSystemProg sysProg
      SolanaM.require (!(← AccountView.isSigner pool)) PErr.invalidParams
      let bump          ← loadU8  ix.ptr 1
      let cooldownSlots ← loadU64 ix.ptr 2
      let rentLamports  ← loadU64 ix.ptr 10
      let withdrawDelaySlots ← if ix.len >= 26 then loadU64 ix.ptr 18 else pure 0
      let poolKind ← if ix.len >= 27 then loadU8 ix.ptr 26 else pure 0
      SolanaM.require (poolKind <= 1) PErr.invalidParams
      SolanaM.require (cooldownSlots <= MAX_COOLDOWN_SLOTS) PErr.invalidParams
      SolanaM.require (withdrawDelaySlots <= MAX_WITHDRAW_DELAY_SLOTS) PErr.invalidParams
      SolanaM.require (rentLamports >= 2_060_160) PErr.invalidParams
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) (AccountView.keyPtr sysProg))
        Err.accountAlreadyInitialized
      SolanaM.require ((← AccountView.dataLen pool) == 0) Err.accountAlreadyInitialized
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
      let mData := AccountView.dataPtr mkt
      SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      let marketId ← loadU64 mData MktOff.marketId
      SolanaM.require (← pubkeyEq (mData + MktOff.dex) (AccountView.keyPtr dex)) IErr.dexMismatch
      SolanaM.require (← pubkeyEq (mData + poolAuthOff poolKind)
        (AccountView.keyPtr pool)) IErr.authMismatch
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen dex) >= DexOff.size) Err.invalidAccountData
      let dData := AccountView.dataPtr dex
      SolanaM.require ((← loadU32 dData DexOff.magic) == MAGIC_DEX) PErr.invalidMagic
      SolanaM.require (← pubkeyEq (dData + DexOff.quoteMint) (AccountView.keyPtr quoteMint)) IErr.mintMismatch
      let curLam ← AccountView.lamports pool
      if curLam < rentLamports then
        systemTransfer sysProg payer pool (rentLamports - curLam)
      systemAllocateInsPoolSigned sysProg pool InsPoolOff.size (AccountView.keyPtr mkt) (ix.ptr + 2)
        withdrawDelaySlots bump (poolTag poolKind)
      systemAssignInsPoolSigned   sysProg pool progId (AccountView.keyPtr mkt) (ix.ptr + 2)
        withdrawDelaySlots bump (poolTag poolKind)
      return ⟨bump, poolKind, cooldownSlots, withdrawDelaySlots, marketId⟩) : SolanaM InitPoolVals) := by
  simp only [initPoolPrefix, initPoolQuery, initPoolParamsS, queryCheckSystemProg,
    Verify.Query.Scalar.run_bind, Verify.Query.Scalar.require, Verify.Query.run_bind, Verify.Query.run_pure,
    Verify.Query.check, Verify.Query.same, Verify.Query.word, Verify.Query.tag, Verify.Query.size,
    Verify.Query.signer, Verify.Query.writable, Verify.Query.argAt, Verify.Query.argByteAt, Verify.Query.ixLen,
    Verify.Query.branch, Verify.Query.Scalar.query, Verify.Query.Key.ptr, ite_bind_eq, decide_eq_true_eq,
    solanaM_bind_assoc, solanaM_pure_bind]

end Percolator.InsuranceModule
