import Percolator.Insurance.Impl.DepositDsl
import Percolator.Insurance.Impl.InsuranceDsl

/-!
# Percolator.Insurance.Proofs.InsuranceDslEq

The insurance handlers built from `Query` / `Scalar` / `parseSlotsFlat` parts (`Impl/InsuranceDsl.lean`,
`Impl/DepositDsl.lean`) equal their straight-line text at `acb052ea`, for every input and state.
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

private theorem require_and_eq {β : Type} (a b : Bool) (e : UInt64) (f : Unit → SolanaM β) :
    (SolanaM.require (a && b) e >>= f) = (SolanaM.require a e >>= fun _ => SolanaM.require b e >>= f) := by
  cases a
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

/-- The share pricing of Op 1 in the shape of its old text: both results from one branch. -/
theorem depositMintS_run_bind {β : Type} (kind : UInt8) (mData : Ptr) (totSh nav amount minShares : UInt64)
    (k : DepositMintVals → SolanaM β) :
    ((depositMintS kind mData totSh nav amount minShares).run >>= k) = (do
      let (minted, newTotSh) ←
        if totSh == 0 then do
          SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
          let m := amount - DEAD_INS_SHARES
          let nTot ← checkedAdd64 nav amount
          pure (m, nTot)
        else do
          SolanaM.require (nav > 0) IErr.poolWipedOut
          let m ← depositMintShares kind mData amount totSh nav
          SolanaM.require (m > 0) PErr.invalidParams
          let nTot ← checkedAdd64 totSh m
          pure (m, nTot)
      SolanaM.require (minted >= minShares) IErr.minSharesNotMet
      k ⟨minted, newTotSh⟩) := by
  unfold depositMintS
  dsimp only [LeanSVM.Verify.DslEvent.verifiedBody]
  by_cases h : totSh == 0
  all_goals simp only [h, ite_true, ite_false, Bool.false_eq_true, solanaM_bind_assoc, solanaM_pure_bind]

/-- `depositPrefix` equals its text before the port. -/
theorem depositPrefix_eq (kind : UInt8) (cur : LeanSVM.Verify.Query.Cursor DepositPos) :
    depositPrefix kind cur = ((do
      let pool := cur.slot .pool
      let receipt := cur.slot .receipt
      let owner := cur.slot .owner
      let dex := cur.slot .dex
      let mkt := cur.slot .mkt
      let srcTok := cur.slot .src
      let mint := cur.slot .mint
      let vaultPda := cur.slot .vault
      let tokProg := cur.slot .token
      let percProg := cur.slot .core
      let ix := cur.ix
      let progId := cur.pid
      SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
      SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
      SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable srcTok) Err.invalidAccountData
      SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
      checkInsPool pool progId
      LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
      let amount ← loadU64 ix.ptr 1
      SolanaM.require (amount > 0) PErr.invalidParams
      let minShares ← if ix.len >= 17 then loadU64 ix.ptr 9 else pure 0
      let pData := AccountView.dataPtr pool
      SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
      SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mkt) >= MktOff.size) Err.invalidAccountData
      let mData := AccountView.dataPtr mkt
      SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      requireMarketId pData mData
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
      let nav ← depositNav kind mData
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
      let rData := AccountView.dataPtr receipt
      let totSh ← loadU64 pData InsPoolOff.totalShares
      let (minted, newTotSh) ←
        if totSh == 0 then do
          SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
          let m := amount - DEAD_INS_SHARES
          let nTot ← checkedAdd64 nav amount
          pure (m, nTot)
        else do
          SolanaM.require (nav > 0) IErr.poolWipedOut
          let m ← depositMintShares kind mData amount totSh nav
          SolanaM.require (m > 0) PErr.invalidParams
          let nTot ← checkedAdd64 totSh m
          pure (m, nTot)
      SolanaM.require (minted >= minShares) IErr.minSharesNotMet
      let rMagic ← loadU32 rData InsRecOff.magic
      if rMagic == 0 then
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        zeroWords rData 0 (InsRecOff.size >>> 3)
        storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (rData + InsRecOff.pool)  (AccountView.keyPtr pool)
        pubkeyCopy (rData + InsRecOff.owner) (AccountView.keyPtr owner)
      else
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
        SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
      let oldRecSh ← loadU64 rData InsRecOff.shares
      let oldMin ← loadU64 rData InsRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh minted
      return ⟨amount, minted, newTotSh, nav, oldRecSh, oldMin, newRecSh⟩) : SolanaM DepositPlan) := by
  simp only [depositPrefix, depositPreMinQ, depositMinSharesQ, depositPostMinQ, depositNavQ,
    queryCheckTokenOr2022, depositReceiptMagicQ, depositFreshReceiptQ, depositExistingReceiptQ,
    depositPostReceiptQ, depositMintS_run_bind, Verify.Query.run_bind, Verify.Query.run_pure,
    Verify.Query.check, Verify.Query.same, Verify.Query.word, Verify.Query.byte, Verify.Query.tag,
    Verify.Query.size, Verify.Query.signer, Verify.Query.writable, Verify.Query.argAt, Verify.Query.ixLen,
    Verify.Query.branch, Verify.Query.specialize, Verify.Query.add, Verify.Query.Scalar.query,
    Verify.Query.Scalar.add, Verify.Query.Key.ptr, ite_bind_eq, decide_eq_true_eq, solanaM_bind_assoc,
    solanaM_pure_bind]

/-- `handleDepositK` equals its text before the port, with `depositPrefix` for its old text (`depositPrefix_eq`). -/
theorem handleDepositK_accounts_eq (kind : UInt8) (input : Ptr) : handleDepositK kind input = (do
      let (n, pool, ix, progId) ← parseIxOnly input
      SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData
      let receipt  ← AccountView.nextCursor pool
      let owner    ← AccountView.nextCursor receipt
      let dex      ← AccountView.nextCursor owner
      let mkt      ← AccountView.nextCursor dex
      let srcTok   ← AccountView.nextCursor mkt
      let mint     ← AccountView.nextCursor srcTok
      let vaultPda ← AccountView.nextCursor mint
      let tokProg  ← AccountView.nextCursor vaultPda
      let percProg ← AccountView.nextCursor tokProg
      requireNonDup pool
      requireNonDup receipt
      requireNonDup owner
      requireNonDup dex
      requireNonDup mkt
      requireNonDup srcTok
      requireNonDup mint
      requireNonDup vaultPda
      requireNonDup tokProg
      requireNonDup percProg
      let slot (i : DepositPos) := match i with
        | .pool => pool
        | .receipt => receipt
        | .owner => owner
        | .dex => dex
        | .mkt => mkt
        | .src => srcTok
        | .mint => mint
        | .vault => vaultPda
        | .token => tokProg
        | .core => percProg
      let cur : LeanSVM.Verify.Query.Cursor DepositPos := (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)
      let g ← depositPrefix kind cur
      (depositAction kind g).run getClockSlot cur) := by
  unfold handleDepositK
  simp only [poolAccounts10_bind_eq, require_and_eq]
  rfl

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
      (withdrawAction kind).run getClockSlot (LeanSVM.Verify.Query.Cursor.fixed slot ix progId)) := by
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
