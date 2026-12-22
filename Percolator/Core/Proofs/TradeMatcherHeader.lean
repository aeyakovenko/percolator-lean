import Percolator.Core.Impl.TradeMatcherDsl

/-!
# Percolator.Core.Proofs.TradeMatcherHeader

`tradeWithMatcherBody` (Op 23) validates its 6-account prefix through `Impl.tradeMatcherHeaderQuery`.
This file proves it equal to the imperative guard sequence so downstream Op 23 proofs step over
the guards unchanged.
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslTrailAndMatcher
open Percolator Percolator.Core.Kernels

private theorem magic_eq (a : AccountView) : loadU32 a.dataPtr 0 = a.readDataU32 0 := by
  simp only [loadU32, AccountView.readDataU32, AccountView.dataPtr, UInt64.add_zero]

private theorem add_zero_ptr (p : Ptr) : p + 0 = p := UInt64.add_zero p

private theorem add_assoc_ptr (a b c : UInt64) : a + (b + c) = a + b + c :=
  (UInt64.add_assoc a b c).symm

private theorem header_query_eq (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
    (ix : IxData) (progId : Ptr) (k : Unit → SolanaM Unit) :
    ((unroll_entry_flat [tradeMatcherHeaderQuery, slot6Tm]
        (tradeMatcherHeaderQuery.run ⟨slot6Tm dex takerPfl takerOwner lpPfl matcherProg matcherCtx,
          ix, progId⟩ : SolanaM Unit)) >>= k) =
      (do
        requireSigner takerOwner
        requireWritable dex
        requireWritable takerPfl
        requireWritable lpPfl
        requireWritable matcherCtx
        requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
        checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        let takerData := AccountView.dataPtr takerPfl
        let lpData := AccountView.dataPtr lpPfl
        PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_dex lpData (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch
        SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
        PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
        k ()) := by
  have h0d : Dex.magicOff = 0 := rfl
  simp only [LeanSVM.Verify.DslEvent.verifiedBody,
    requireSigner, AccountView.requireSigner,
    requireWritable, AccountView.requireWritable, requireKeyNe, requireKeyEq,
    checkOwnedMagic, checkOwned, checkMagic,
    PortfolioHeader.require_dex, PortfolioHeader.require_owner, PortfolioHeader.require_matcherCtx,
    PortfolioHeader.ptr_matcherCtx, pubkeyIsZero, loadU64, bind_assoc, pure_bind,
    h0d, magic_eq, add_zero_ptr, add_assoc_ptr]

/-- Op 23 `tradeWithMatcherBody` with its prefix header written as imperative guards. -/
theorem tradeWithMatcherBody_legacy
    (dex takerPfl takerOwner lpPfl matcherProg matcherCtx : AccountView)
    (trailStart n : UInt64) (ix : IxData) (progId : Ptr) :
    tradeWithMatcherBody dex takerPfl takerOwner lpPfl matcherProg matcherCtx trailStart n ix progId =
      (do
        SolanaM.require (n >= 7 && ix.len >= 20) Err.invalidInstructionData
        let mktArr ← stackAlloc 64
        let reqBuf ← stackAlloc 416
        let ctxBuf ← stackAlloc 56
        let k8 ← loadU8 ix.ptr 1
        storeU64 ctxBuf 40 k8.toUInt64
        let k ← loadU64 ctxBuf 40
        SolanaM.require (k >= 1 && k <= MAX_LEGS) PErr.invalidParams
        SolanaM.require (n >= 6 + k) Err.notEnoughAccountKeys
        SolanaM.require (ix.len >= 2 + k * 18) Err.invalidInstructionData
        requireSigner takerOwner
        requireWritable dex
        requireWritable takerPfl
        requireWritable lpPfl
        requireWritable matcherCtx
        requireKeyNe (AccountView.keyPtr takerPfl) (AccountView.keyPtr lpPfl) PErr.aliasedAccounts
        checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
        checkOwnedMagic takerPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        checkOwnedMagic lpPfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
        let dData := AccountView.dataPtr dex
        let takerData := AccountView.dataPtr takerPfl
        let lpData := AccountView.dataPtr lpPfl
        PortfolioHeader.require_dex takerData (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_dex lpData (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_owner takerData (AccountView.keyPtr takerOwner) PErr.ownerMismatch
        SolanaM.require (!(← pubkeyIsZero (PortfolioHeader.ptr_matcherCtx lpData))) PErr.invalidMatcher
        PortfolioHeader.require_matcherCtx lpData (AccountView.keyPtr matcherCtx) PErr.invalidMatcher
        checkMatcher matcherProg matcherCtx progId PErr.invalidMatcher
        SolanaM.require ((← AccountView.dataLen matcherCtx) >= 16 + k * 16) PErr.invalidMatcher
        let mcData := AccountView.dataPtr matcherCtx
        let preSeq ← MatcherRetHeader.get_seq mcData
        let reqSeq := preSeq + 1
        let curSlot ← Kernels.getClockSlot
        storeU8 reqBuf 0 2
        storeU8 reqBuf 1 k8
        storeU64 reqBuf 8 (← PortfolioHeader.get_capital lpData)
        storeU64 reqBuf 16 curSlot
        storeU64 reqBuf 24 reqSeq
        storeU64 ctxBuf 0 (AccountView.keyPtr dex)
        storeU64 ctxBuf 8 progId
        storeU64 ctxBuf 16 ix.ptr
        storeU64 ctxBuf 24 mktArr
        storeU64 ctxBuf 32 reqBuf
        storeU64 ctxBuf 40 k
        storeU64 ctxBuf 48 curSlot
        let afterMkts ← prepOffersLoopDsl trailStart ctxBuf 0
        let reqLen := 32 + k * 48
        if n >= 7 + k then
          SolanaM.require (← isNonDupAcc afterMkts) PErr.aliasedAccounts
          invokeMatcher3Dsl matcherProg matcherCtx afterMkts lpPfl reqBuf reqLen
        else
          invokeMatcher1Dsl matcherProg matcherCtx reqBuf reqLen
        validateMatcherHeaderDsl mcData reqSeq
        let extraCnt := if n > 6 + k then n - (6 + k) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 k
        storeU64 freshCtx 24 afterMkts
        storeU64 freshCtx 32 extraCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ix.ptr
        storeU64 ctxBuf 8 mktArr
        storeU64 ctxBuf 16 mcData
        storeU64 ctxBuf 24 k
        storeU64 ctxBuf 32 argsBuf
        settleOffersLoopDsl dData takerData lpData ctxBuf 0) := by
  unfold tradeWithMatcherBody
  repeat (refine congrArg (Bind.bind _) (funext fun _ => ?_))
  exact header_query_eq dex takerPfl takerOwner lpPfl matcherProg matcherCtx ix progId _

end Percolator.Core.Impl
