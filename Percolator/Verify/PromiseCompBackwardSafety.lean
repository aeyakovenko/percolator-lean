import Percolator.Verify.PromiseLimitBook
import Percolator.Verify.AbstractInsuranceSpecs

/-!
# Companion backward safety (`#200` items 1, 2, 14)

Each theorem reads a safety fact out of ONE successful run of a compiled companion handler. Accounts are the
handler's own (its parse and `nextCursor` chain at the entry state `s`), and every later state is named by the
handler step that produced it, from `s` to the final state `t`. No layout or CPI-contract premise is assumed.
-/

namespace Percolator.Verify.PromiseCompBackwardSafety

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator.InsuranceModule Percolator.Verify.AbstractInsuranceSpecs

/-- **Insurance / Buffer `Withdraw` enforces `minPayout`.** A successful `handleWithdrawK` (either pool kind) is this
    chain of its own steps: the single clock read `s → s1`, the cooldown and queue cap checks, the pro-rata `live`
    payout on the market `cash` read at `s`, the pool and receipt word writes (`s1 → mid`), and then the Core withdraw
    CPI and event log `mid → t`. The CPI (run only when `payout > 0`) and the event carry
    `payout = min live capLimit`, which is `≥ minPayout`. -/
theorem handleWithdrawK_minPayout_enforced {kind : UInt8} {input : Ptr} {s t : SvmState}
    (run : handleWithdrawK kind input s = .ok () t) :
    insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      ∃ (curSlot capLimit live : UInt64) (s1 : SvmState) (plan : InsuranceModule.WithdrawPlan),
        let burn := s.readU64 (ix.ptr + 1)
        let curSh := s.readU64 (receipt.dataPtr + InsRecOff.shares)
        let oldMin := s.readU64 (receipt.dataPtr + InsRecOff.minShares)
        let shares := s.readU64 (pool.dataPtr + InsPoolOff.totalShares)
        let cd := s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots)
        let depSlot := s.readU64 (receipt.dataPtr + InsRecOff.lastDepositSlot)
        let delay := s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)
        let pending := s.readU64 (receipt.dataPtr + InsRecOff.pendingWithdrawShares)
        let reqSlot := s.readU64 (receipt.dataPtr + InsRecOff.withdrawRequestSlot)
        let exitCap := s.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout)
        let unlockSlot := s.readU64 (receipt.dataPtr + InsRecOff.withdrawUnlockSlot)
        let newRec := curSh - burn
        let newPend := if delay > 0 then pending - burn else pending
        let cash :=
          if (decide (accOwner s mkt = accKey s percProg) &&
              decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
            (if (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET &&
                s.readU64 (mkt.dataPtr + MktOff.marketId) == s.readU64 (pool.dataPtr + InsPoolOff.marketId))
              then s.readU64 (mkt.dataPtr + poolCashOff kind) else 0)
          else 0
        let payout := if live ≤ capLimit then live else capLimit
        let mid := AbstractInsuranceSpecs.Kit.withdrawMidState s1 pool receipt plan
        InsuranceModule.getClockSlot s = .ok curSlot s1 ∧
        (0 < cd.toNat → depSlot.toNat + cd.toNat < 2 ^ 64 ∧ depSlot.toNat + cd.toNat ≤ curSlot.toNat) ∧
        (delay = 0 → capLimit = 0xFFFFFFFFFFFFFFFF) ∧
        (0 < delay.toNat → 0 < pending.toNat ∧ burn.toNat ≤ pending.toNat ∧ unlockSlot.toNat ≤ curSlot.toNat ∧
          capLimit.toNat = MathSpecs.floorMulDiv burn.toNat exitCap.toNat pending.toNat) ∧
        0 < shares.toNat ∧ live.toNat = MathSpecs.floorMulDiv burn.toNat cash.toNat shares.toNat ∧
        plan.payout = payout ∧ plan.newTotSh = shares - burn ∧
        plan.newRecSh = newRec ∧
        plan.newMin = (if newRec == 0 then 0 else if oldMin ≤ newRec then oldMin else newRec) ∧
        plan.newPending = newPend ∧
        plan.newReqSlot = (if delay > 0 && newPend == 0 then 0 else reqSlot) ∧
        plan.newUnlock = (if delay > 0 && newPend == 0 then 0 else unlockSlot) ∧
        plan.newCap = (if delay > 0 then (if newPend == 0 then 0 else exitCap - capLimit) else exitCap) ∧
        (if ix.len >= 17 then s.readU64 (ix.ptr + 9) else 0) ≤ payout ∧
        (0 < payout →
          (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true ∧
          (s.readU8 (vaultPda + ABI.accIsWritableOffset) != 0) = true ∧
          (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId)) ∧
        (do
          if payout > 0 then
            let accs7 ← stackAlloc 56
            storeU64 accs7 0 dex
            storeU64 accs7 8 mkt
            storeU64 accs7 16 pool
            storeU64 accs7 24 destTok
            storeU64 accs7 32 mint
            storeU64 accs7 40 vaultPda
            storeU64 accs7 48 tokProg
            cpiWithdrawInsurance percProg accs7 payout mkt.keyPtr (pool.dataPtr + InsPoolOff.cooldownSlots)
              (pool.dataPtr + InsPoolOff.withdrawDelaySlots) (s.readU8 (pool.dataPtr + InsPoolOff.bump))
              (poolWithdrawOp kind) (poolTag kind)
          log64 EVT_INS_WITHDRAW burn payout (shares - burn) cash) mid = .ok () t := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, _, _, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, rd, curSlot, capLimit, livePayout, s1, plan,
    hR, hClk, hP, hAfter⟩ := AbstractInsuranceSpecs.Kit.withdrawKPeel run
  have hPay : plan.payout = if livePayout ≤ capLimit then livePayout else capLimit := by
    rw [hP.planEq]
    rfl
  have hTot : plan.newTotSh = s.readU64 (pool.dataPtr + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) := by
    rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.totEq, hR.burnEq]
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, curSlot, capLimit, livePayout, s1, plan,
    hClk, fun hcd => hR.depEq ▸ hR.cdEq ▸ hP.cdOk (hR.cdEq.symm ▸ hcd),
    fun h0 => hP.capZero (hR.delayEq.trans h0),
    fun hd => by
      have := hP.capPos (hR.delayEq.symm ▸ hd)
      rwa [hR.pendEq, hR.burnEq, hR.unlockEq, hR.capEq] at this,
    hR.totEq ▸ hP.totPos,
    by rw [hP.liveEq, hR.burnEq, hR.insEq, hR.totEq],
    hPay, hTot,
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.curEq, hR.burnEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.curEq, hR.burnEq, hR.oldMinEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.reqSlotEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.unlockEq],
    by rw [hP.planEq, InsuranceModule.mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.capEq],
    hPay ▸ hR.minEq ▸ hP.minOk,
    fun hPos => by
      obtain ⟨hD, hM, hDst, hV, hT⟩ := hP.gatesOk (hPay.symm ▸ hPos)
      exact ⟨hR.wDexEq ▸ hD, hR.wMktEq ▸ hM, hR.wDestEq ▸ hDst, hR.wVaultEq ▸ hV,
        of_decide_eq_true (hR.tokOkEq ▸ hT)⟩, ?_⟩
  dsimp only [InsuranceModule.withdrawAfter] at hAfter
  rwa [hPay, hTot, hR.burnEq, hR.insEq, hR.bumpEq] at hAfter

section Limit
open Percolator.LimitBook Percolator.LimitBook.Audit
open Percolator.LimitBook.Proofs (onlyIf)

/-- Only the book's owner, who signs, cancels all orders. -/
theorem limitMatcher_cancelAll_requires_owner_signer (d : CancelAll) (ok : d.ok) : ByOwner d.pid d.book d.owner :=
  (onlyIf.2.2.2.2.1 d ok).2.2

end Limit

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompBackwardSafety."
