import Percolator.Verify.AbstractInsuranceSpecs
import Percolator.Verify.PromiseVaultLp
import Percolator.Verify.PromiseVaultWithdrawStack

/-!
# Companion backward safety (`#200` items 1, 2, 14)

Each theorem reads a safety fact out of ONE successful run of a compiled companion handler. Accounts are the
handler's own (its parse and `nextCursor` chain at the entry state `s`), and every later state is named by the
handler step that produced it, from `s` to the final state `t`. No layout or CPI-contract premise is assumed.
The vault payout bound takes one entry premise on `s.stackSp` (`PromiseVaultWithdrawStack.withdraw_room`).
-/

namespace Percolator.Verify.PromiseCompBackwardSafety

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator.InsuranceModule Percolator.Verify.AbstractInsuranceSpecs
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultLp Percolator.Verify.AbstractCompanionSuite

local macro "pstep " h:ident : tactic => `(tactic| obtain ⟨_, -, $h⟩ := bind_pureM_ok $h)

/-- **Insurance / Buffer `Withdraw` enforces `minPayout`.** A successful `handleWithdrawK` (either pool kind) is this
    chain of its own steps: the single clock read `s → s1`, the cooldown and queue cap checks, the pro-rata `live`
    payout on the market `cash` read at `s`, the pool and receipt word writes (`s1 → mid`), and then the Core withdraw
    CPI and event log `mid → t`. The CPI (run only when `payout > 0`) and the event carry
    `payout = min live capLimit`, which is `≥ minPayout`. -/
theorem handleWithdrawK_minPayout_enforced {kind : UInt8} {input : Ptr} {s t : SvmState}
    (run : handleWithdrawK kind input s = .ok () t) :
    insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      ∃ (curSlot capLimit live : UInt64) (s1 : SvmState) (plan : WithdrawPlan),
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
        (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) ≤ payout ∧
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
    rw [hP.planEq, mkWithdrawPlan, hR.totEq, hR.burnEq]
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
    by rw [hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq],
    by rw [hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq, hR.oldMinEq],
    by rw [hP.planEq, mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq],
    by rw [hP.planEq, mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.reqSlotEq],
    by rw [hP.planEq, mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.unlockEq],
    by rw [hP.planEq, mkWithdrawPlan, hR.delayEq, hR.pendEq, hR.burnEq, hR.capEq],
    hPay ▸ hR.minEq ▸ hP.minOk,
    fun hPos => by
      obtain ⟨hD, hM, hDst, hV, hT⟩ := hP.gatesOk (hPay.symm ▸ hPos)
      exact ⟨hR.wDexEq ▸ hD, hR.wMktEq ▸ hM, hR.wDestEq ▸ hDst, hR.wVaultEq ▸ hV,
        of_decide_eq_true (hR.tokOkEq ▸ hT)⟩, ?_⟩
  dsimp only [withdrawAfter] at hAfter
  rwa [hPay, hTot, hR.burnEq, hR.insEq, hR.bumpEq] at hAfter

set_option hygiene false in
/-- Shared head of the vault handlers: `parseIxOnly`, the count guard, the `receipt` and `owner` cursors. -/
local macro "pvHead " run:ident : tactic => `(tactic| (
  obtain ⟨⟨n, vault, ix, prog⟩, hp, $run⟩ := bind_pureM_ok $run
  dsimp -zeta only at $run:ident
  obtain ⟨hn, $run⟩ := SvmPeel.bind_require_ok $run
  obtain ⟨receipt, h1, $run⟩ := bind_pureM_ok $run
  obtain ⟨owner, h2, $run⟩ := bind_pureM_ok $run))

/-- Delayed burns get exactly the receipt's prorated cap when the live claim covers it. -/
def QueuePrice (s : SvmState) (r : Ptr) (delay burn live slot out : UInt64) : Prop :=
  let pending := s.readU64 (r + PvRecOff.pendingWithdrawShares)
  let cap := burn.toNat * (s.readU64 (r + PvRecOff.exitCapPayout)).toNat / pending.toNat
  out ≤ live ∧ (delay = 0 → out = live) ∧ (0 < delay →
    0 < pending ∧ burn ≤ pending ∧ s.readU64 (r + PvRecOff.withdrawUnlockSlot) ≤ slot ∧
    out.toNat = min live.toNat cap ∧ (cap ≤ out.toNat ↔ cap ≤ live.toNat))

private theorem queued_price {r : Ptr} {delay burn live slot out : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (h : pvQueuedPayout r delay burn live slot s = .ok out t) :
    QueuePrice s r delay burn live slot out := by
  unfold pvQueuedPayout pvExitCapLimit at h
  unfold QueuePrice
  split at h
  · svm_peel_ext_all h
    obtain ⟨limit, _, div, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    have eq := (Math.mulDiv64_ok_spec _ _ _ _ _ _ room div).2.1
    split
    all_goals grind
  · obtain ⟨rfl, -⟩ := (pure_ok_iff ..).mp h
    exact ⟨UInt64.le_refl _, fun _ => rfl, fun hd => absurd hd (by assumption)⟩

private theorem queue_room {cap burn shares live : UInt64} {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : (if cap == 0 then pure 0 else Math.mulDiv64 burn cap shares) s = .ok live t) : 8 ≤ t.stackSp.toNat := by
  split at h
  · cases ((pure_ok_iff ..).mp h).2
    omega
  · rcases (Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) h).2.2.1 with sp | sp
    · rw [sp]
      omega
    · have fits : (8 : UInt64).toNat ≤ s.stackSp.toNat := Nat.le_trans (by decide) room
      rw [sp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)]
      change 8 ≤ s.stackSp.toNat - 8
      omega

/-- **Vault `Withdraw` pays at most the pro-rata share of spot equity.** The conclusion is the handler's own chain
    of steps from `s` to `t`. The clock read `s → c`, the pending-share store `c → p` and the market-context frame
    `p → navIn` are its only writes ahead of `loadFreshPvNav`, which ends in `spotIn` with `cap = equity`. The
    live-spot alignment check passes on that same `spotIn`, `live` is priced at `priceIn`, the queue gate gives
    `QueuePrice`, and from `mid` the Core `WithdrawCollateral` CPI runs for exactly `payout` (only when
    `payout > 0`) and the exit gate. `hSp` is the only premise besides the run: the entry stack pointer leaves
    `304 + 8 * n` bytes, `n` the account count at `input` (the model's `stackAlloc` never fails, and the live-spot
    check may run one `8`-byte division per trailing market). -/
theorem handleWithdrawVault_payout_le_spot_equity {input : Ptr} {s t : SvmState}
    (hSp : 304 + 8 * (s.readU64 input).toNat ≤ s.stackSp.toNat) (run : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner destTok dex pfl auth mint dexVault tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (prog mktStart mCtx : Ptr) (slot nMk cap nav live payout : UInt64)
      (c p navIn spotIn priceIn queueIn queueOut accrued burned mid : SvmState),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok owner s ∧ owner.nextCursor s = .ok destTok s ∧ destTok.nextCursor s = .ok dex s ∧
      dex.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧ auth.nextCursor s = .ok mint s ∧
      mint.nextCursor s = .ok dexVault s ∧ dexVault.nextCursor s = .ok tokProg s ∧
      tokProg.nextCursor s = .ok percProg s ∧
      let v := vault.dataPtr
      let r := receipt.dataPtr
      let pend := c.readU64 (r + PvRecOff.pendingWithdrawShares)
      let burn := priceIn.readU64 (ix.ptr + 1)
      let shares := priceIn.readU64 (v + PvOff.totalShares)
      let equity := equityOf pfl.dataPtr spotIn
      PercolatorVault.getClockSlot s = .ok slot c ∧
      storeU64 v PvOff.totalPendingShares (c.readU64 (v + PvOff.totalPendingShares) -
        if c.readU64 (ix.ptr + 1) ≥ pend then pend else c.readU64 (ix.ptr + 1)) c = .ok () p ∧
      pvDepositMktCount v pfl (n - 1) p = .ok nMk p ∧
      (if n > 11 then percProg.nextCursor else pure 0) p = .ok mktStart p ∧
      (do let m ← stackAlloc 24
          storeU64 m 0 mktStart
          storeU64 m 8 percProg.keyPtr
          storeU64 m 16 nMk
          pure m) p = .ok mCtx navIn ∧
      loadFreshPvNav v pfl percProg mCtx slot 0 navIn = .ok (cap, nav) spotIn ∧ cap.toNat = equity ∧
      pvCheckDepositSpotAligned v pfl percProg mCtx true spotIn = .ok () priceIn ∧ 0 < burn ∧ burn ≤ shares ∧
      (if cap == 0 then pure 0 else Math.mulDiv64 burn cap shares) priceIn = .ok live queueIn ∧
      live.toNat = burn.toNat * equity / shares.toNat ∧ payout.toNat ≤ equity ∧
      pvQueuedPayout r (queueIn.readU64 (v + PvOff.withdrawDelaySlots)) burn live slot queueIn = .ok payout queueOut ∧
      QueuePrice queueIn r (queueIn.readU64 (v + PvOff.withdrawDelaySlots)) burn live slot payout ∧
      accruePvReceipt r slot queueOut = .ok () accrued ∧
      storeU64 v PvOff.totalShares (shares - burn) accrued = .ok () burned ∧
      pvApplyWithdrawReceipt receipt owner (priceIn.readU64 (r + PvRecOff.shares) - burn) burn burned = .ok () mid ∧
      (do if payout > 0 then
            let accs7 ← stackAlloc 56
            storeU64 accs7 0 dex
            storeU64 accs7 8 pfl
            storeU64 accs7 16 auth
            storeU64 accs7 24 destTok
            storeU64 accs7 32 mint
            storeU64 accs7 40 dexVault
            storeU64 accs7 48 tokProg
            let bump ← loadU8 v PvOff.pdaBump
            cpiVaultTransfer7 percProg accs7 IxOp.withdrawCollateral payout vault.keyPtr bump 1 mktStart
              (if c.readU64 (pfl.dataPtr + PflOff.totalIm) == 0 then n - 11 else navIn.readU64 (mCtx + 16))
          pvRequireExitGate pfl.dataPtr payout) mid = .ok () t := by
  unfold handleWithdrawVault at run
  pvHead run
  (iterate 8 svm_peel_step_ext run)
  rename_i destTok h3 dex h4 pfl h5 auth h6 mint h7 dexVault h8 tokProg h9 percProg h10
  (repeat pstep run)
  obtain ⟨slot, c, hClock, run⟩ := (bind_ok_iff ..).mp run
  (iterate 4 pstep run)
  replace run := SvmPeel.bind_loadU64_ok run
  (iterate 2 pstep run)
  (iterate 3 replace run := SvmPeel.bind_loadU64_ok run)
  obtain ⟨⟨⟩, p, hPend, run⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_checkedSub64_ok run).2
  unfold pvDepositMktCount at run
  obtain ⟨nMk, hMk, run⟩ := bind_pureM_ok run
  dsimp only at run
  obtain ⟨mktStart, hMs, run⟩ := bind_pureM_ok (iteJoin run)
  obtain ⟨mCtx, navIn, hCtx, run⟩ := (bind_ok_iff ..).mp (show ((stackAlloc 24 >>= fun m =>
      storeU64 m 0 _ >>= fun _ => storeU64 m 8 _ >>= fun _ => storeU64 m 16 _ >>= fun _ => pure m) >>= _) p = _ by
    simp only [bind_assoc, pure_bind]
    exact run)
  replace run := SvmPeel.bind_loadU64_ok run
  (iterate 2 pstep run)
  obtain ⟨⟨cap, nav⟩, spotIn, hNav, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, priceIn, hSpot, run⟩ := (bind_ok_iff ..).mp run
  (iterate 3 replace run := SvmPeel.bind_loadU64_ok run)
  obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨live, queueIn, hLive, run⟩ := (bind_ok_iff ..).mp (iteJoin run)
  obtain ⟨payout, queueOut, hQueue, run⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_loadU64_ok run)
  obtain ⟨⟨⟩, accrued, hAccrue, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, burned, hBurn, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, mid, hApply, run⟩ := (bind_ok_iff ..).mp run
  have hCap : cap.toNat = equityOf (AccountView.dataPtr pfl) spotIn := (freshNav hNav).1
  have hSh := UInt64.le_trans hb.1.1.2 hb.1.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  have room := PromiseVaultWithdrawStack.withdraw_room hSp hp hn.1 hClock hPend hMk hCtx hNav hSpot
  have price := queued_price (queue_room room hLive) hQueue
  have hEq := hCap ▸ liveFloor (Nat.le_trans (by decide) room) hLive
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, h1, h2,
    h3, h4, h5, h6, h7, h8, h9, h10, hClock, hPend, hMk, hMs, hCtx, hNav, hCap, hSpot, hb.1.1.1, hSh, hLive,
    hEq, Nat.le_trans (hEq ▸ UInt64.le_iff_toNat_le.mp price.1)
      (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp hSh))),
    hQueue, price, hAccrue, hBurn, hApply, run⟩

/-- **Vault `Withdraw`**: `owner` signed, and `receipt` is this program's `MAGIC_PVREC` of `vault` recording `owner`. -/
theorem pvWithdraw_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s prog ∧ s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
      readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s owner := by
  unfold handleWithdrawVault at run
  pvHead run
  (iterate 19 pstep run)
  (iterate 20 svm_peel_step_ext run)
  exact ⟨n, vault, receipt, owner, ix, prog, hp, h1, h2, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- **Vault `Deposit`**: `depositor` signed. An initialized receipt records its key. A fresh one must itself sign. -/
theorem pvDeposit_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleDepositVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt depositor : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ vault.nextCursor s = .ok receipt s ∧
      receipt.nextCursor s = .ok depositor s ∧ s.readU8 (depositor + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s receipt = readPubkey s prog ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) ≠ 0 →
        s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
        readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
        readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s depositor) := by
  unfold handleDepositVault at run
  pvHead run
  (iterate 17 pstep run)
  (iterate 14 svm_peel_step_ext run)
  refine ⟨n, vault, receipt, owner, ix, prog, hp, h1, h2, ‹_›, ‹_›, ?_⟩
  rcases (do_ite_ok_iff ..).mp run with ⟨hc, run⟩ | ⟨hc, run⟩
  · svm_peel_step_ext run
    exact ⟨fun _ => ‹_›, fun hn => absurd (beq_iff_eq.mp hc) hn⟩
  · (iterate 5 svm_peel_step_ext run)
    exact ⟨fun hz => absurd (beq_iff_eq.mpr hz) hc, fun _ => ⟨‹_›, ‹_›, ‹_›⟩⟩

/-- **Vault `CancelWithdraw`**: `owner` signed, and `receipt` is this program's `MAGIC_PVREC` recording `owner`. -/
theorem pvCancel_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s prog ∧
      s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = accKey s vault ∧
      readPubkey s (receipt.dataPtr + PvRecOff.owner) = accKey s owner := by
  unfold handleCancelWithdrawVault at run
  obtain ⟨⟨vault, receipt, owner, ix, prog⟩, hp, run⟩ := bind_pureM_ok run
  dsimp only [Query.Update2.run, PercolatorVault.cancelAction] at run
  obtain ⟨_, _, run⟩ := bind_pureM_ok run
  obtain ⟨_, _, run, _⟩ := (bind_ok_iff ..).mp run
  have qBind : ∀ {α β} (q : Query CancelPos 1 α) (f : α → Query CancelPos 1 β) (p : Query.Cursor CancelPos),
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := fun _ _ _ => rfl
  simp only [cancelQuery, qBind, Query.check, Query.same, Query.writable, Query.signer,
    Query.specialize, Query.size, Query.tag, Query.word, Query.pure, Query.Key.ptr, Pure.pure] at run
  svm_peel_ext_all run
  exact ⟨vault, receipt, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩

/-- **LimitMatcher `CancelAll` (Op 4)**: `owner` signed, and `book` is this program's `MAGIC_MRET` recording `owner`. -/
theorem limitMatcher_cancelAll_requires_owner_signer {input : Ptr} {s t : SvmState}
    (run : LimitMatcher.handleCancelAll input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s book = readPubkey s prog ∧
      s.readU32 (book.dataPtr + LimitMatcher.BookOff.magic) = MAGIC_MRET ∧
      accKey s owner = readPubkey s (book.dataPtr + LimitMatcher.BookOff.owner) := by
  unfold LimitMatcher.handleCancelAll at run
  obtain ⟨⟨book, owner, ix, prog⟩, hp, run⟩ := bind_pureM_ok run
  dsimp only at run
  svm_peel_ext_all run
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompBackwardSafety."
