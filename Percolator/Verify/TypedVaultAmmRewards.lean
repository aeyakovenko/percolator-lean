/-
  Percolator.Verify.TypedVaultAmmRewards
  Compiled-handler proofs (`svm_symexec` + `svm_frame_close`) for `PercolatorVault` and `OracleAmmMatcher`.
  Pure Lean 4 kernel ONLY (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`.
-/
import Percolator.PercolatorVault
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.LoopAuto

namespace Percolator.Verify.TypedVaultAmmRewards

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator

theorem pv_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : PercolatorVault.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold PercolatorVault.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢
  exact h

/-- Build the 24-byte stack-allocated trailing-market context `[mktStart, percProgKey, nMkts]`. -/
def pvNavCtx (nMkts : UInt64) (percProg : Ptr) : SolanaM Ptr := do
  let mktStart ← if nMkts > 0 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0 mktStart
  storeU64 mCtx 8 (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  return mCtx

/-- First-deposit receipt initialization arm of `handleDepositVault`. -/
def pvInitDepositReceipt (vault receipt depositor : AccountView) : SolanaM Unit := do
  let rData := AccountView.dataPtr receipt
  SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
  CPI.zeroWords rData 0 (PercolatorVault.PvRecOff.size >>> 3)
  storeU32 rData PercolatorVault.PvRecOff.magic PercolatorVault.MAGIC_PVREC
  pubkeyCopy (rData + PercolatorVault.PvRecOff.vault) (AccountView.keyPtr vault)
  pubkeyCopy (rData + PercolatorVault.PvRecOff.owner) (AccountView.keyPtr depositor)

private theorem pvNavCtx_of_steps {nMkts mktStart : UInt64} {percProg mCtx : Ptr} {s0 s1 s2 s3 s4 : SvmState}
    (hm : (if nMkts > 0 then AccountView.nextCursor percProg else pure 0) s0 = .ok mktStart s0)
    (hmCtx : mCtx = s0.stackSp - 24) (hs1 : s1 = withStackSp s0 mCtx)
    (hw0 : s2 = s1.writeU64 (mCtx + 0) mktStart) (hw1 : s3 = s2.writeU64 (mCtx + 8) (AccountView.keyPtr percProg))
    (hw2 : s4 = s3.writeU64 (mCtx + 16) nMkts) : pvNavCtx nMkts percProg s0 = .ok mCtx s4 := by
  have ha : stackAlloc 24 s0 = .ok mCtx s1 := hs1 ▸ hmCtx ▸ rfl
  unfold pvNavCtx
  by_cases hn : nMkts > 0 <;> simp only [hn, ↓reduceIte, bind_ok_iff, storeU64_ok_iff] at hm ⊢
  all_goals exact ⟨mktStart, s0, hm, mCtx, s1, ha, (), s2, hw0, (), s3, hw1, (), s4, hw2, rfl⟩

private theorem pvInitDepositReceipt_of_steps {vault receipt depositor : AccountView} {s s1 s2 s3 s4 : SvmState}
    (hsig : s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0)
    (hz : CPI.zeroWords (AccountView.dataPtr receipt) 0 (PercolatorVault.PvRecOff.size >>> 3) s = .ok () s1)
    (hm : s2 = s1.writeU32 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.magic) PercolatorVault.MAGIC_PVREC)
    (hv : pubkeyCopy (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.vault)
      (AccountView.keyPtr vault) s2 = .ok () s3)
    (ho : pubkeyCopy (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.owner)
      (AccountView.keyPtr depositor) s3 = .ok () s4) : pvInitDepositReceipt vault receipt depositor s = .ok () s4 := by
  unfold pvInitDepositReceipt
  simp only [AccountView.isSigner, bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff, storeU32_ok_iff]
  exact ⟨true, s, ⟨_, s, ⟨rfl, rfl⟩, by simpa using hsig, rfl⟩, (), s, ⟨by decide, rfl⟩,
    (), s1, hz, (), s2, hm, (), s3, hv, ho⟩

section Vault
open Percolator.PercolatorVault

theorem compiled_pv_accrue_freezes_queued_shares {rData : Ptr} {curSlot : UInt64} {s s' : SvmState}
    (hv : SpanValid rData PvRecOff.size) (h : accruePvReceipt rData curSlot s = .ok () s')
    (hq : s.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.pendingWithdrawShares)) :
    s'.readU64 (rData + PvRecOff.cumShareSlots) = s.readU64 (rData + PvRecOff.cumShareSlots) ∧
    s'.readU64 (rData + PvRecOff.lastAccrualSlot) = curSlot := by
  unfold accruePvReceipt at h
  svm_symexec h
  have hw : s'.readU64 (rData + PvRecOff.cumShareSlots) = PercolatorVault.satAdd64
      (s.readU64 (rData + PvRecOff.cumShareSlots)) (satMul64 (if s.readU64 (rData + PvRecOff.shares) ≥
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) then s.readU64 (rData + PvRecOff.shares) -
          s.readU64 (rData + PvRecOff.pendingWithdrawShares) else 0) (if curSlot > s.readU64
        (rData + PvRecOff.lastAccrualSlot) then curSlot - s.readU64 (rData + PvRecOff.lastAccrualSlot) else 0)) := by
    svm_frame_close
  refine ⟨?_, by svm_frame_close⟩
  rw [hw, hq]
  simp [PercolatorVault.satAdd64, satMul64, UInt64.lt_iff_toNat_lt]
  intro _
  have := (s.readU64 (rData + PvRecOff.cumShareSlots)).toNat_lt
  omega

theorem compiled_pv_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCancelWithdrawVault input s = .ok () s') :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + PvRecOff.owner) = readPubkey s (AccountView.keyPtr owner) ∧
      readPubkey s (AccountView.dataPtr receipt + PvRecOff.vault) = readPubkey s (AccountView.keyPtr vault) ∧
      (SpanValid (AccountView.dataPtr receipt) PvRecOff.size →
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout) = 0 ∧
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.startSlot) = s.slot) := by
  unfold handleCancelWithdrawVault at h
  svm_symexec h using [checkPvVault]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, _, _, _⟩ := DoStep.do_getSlot_ok hSpLo hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  svm_symexec h using [accruePvReceipt]
  exact ⟨vault, receipt, owner, _, progId, hparse, hreq_1, hreq_9, hreq_8, fun hv => ⟨by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close, (hsC₇ ▸ SvmState.readU64_writeU64_same ..).trans hSlot⟩⟩

def PvRequestConcl (input : Ptr) (s s' : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner vaultPfl percProg mCtx : Ptr)
      (sC pre navOut : SvmState) (totCap nav : UInt64),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ AccountView.nextCursor owner s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok percProg s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) ∧
      s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      PercolatorVault.getClockSlot s = .ok s.slot sC ∧ pvNavCtx (n - 5) percProg sC = .ok mCtx pre ∧
      loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx s.slot pre = .ok (totCap, nav) navOut ∧
      (SpanValid (AccountView.dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size →
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
        s'.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawRequestSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr receipt + PvRecOff.withdrawUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots)).toNat ∧
        (totCap = 0 → (s'.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout)).toNat = 0) ∧
        (totCap ≠ 0 → 8 ≤ navOut.stackSp.toNat →
          (s'.readU64 (AccountView.dataPtr receipt + PvRecOff.exitCapPayout)).toNat =
            (s.readU64 (ix.ptr + 1)).toNat * totCap.toNat / (s.readU64 (vault.dataPtr + PvOff.totalShares)).toNat))

private theorem pv_request_body {rData reqShares delay unlockSlot totSh totCap : UInt64}
    {s navOut s' : SvmState} (hvR : SpanValid rData PvRecOff.size)
    (hadd : s.slot.toNat + delay.toNat < 2 ^ 64) (hUnl : unlockSlot = s.slot + delay)
    (h : (let __do_jp : UInt64 → SolanaM Unit := fun capPayout => do
          accruePvReceipt rData s.slot
          storeU64 rData PvRecOff.pendingWithdrawShares reqShares
          storeU64 rData PvRecOff.withdrawRequestSlot s.slot
          storeU64 rData PvRecOff.withdrawUnlockSlot unlockSlot
          storeU64 rData PvRecOff.exitCapPayout capPayout
        if (totCap == 0) = true then pure 0 >>= __do_jp else Math.mulDiv64 reqShares totCap totSh >>= __do_jp)
      navOut = .ok () s') :
    s'.readU64 (rData + PvRecOff.pendingWithdrawShares) = reqShares ∧
    s'.readU64 (rData + PvRecOff.withdrawRequestSlot) = s.slot ∧
    (s'.readU64 (rData + PvRecOff.withdrawUnlockSlot)).toNat = s.slot.toNat + delay.toNat ∧
    (totCap = 0 → (s'.readU64 (rData + PvRecOff.exitCapPayout)).toNat = 0) ∧ (totCap ≠ 0 → 8 ≤ navOut.stackSp.toNat →
      (s'.readU64 (rData + PvRecOff.exitCapPayout)).toNat = reqShares.toNat * totCap.toNat / totSh.toNat) := by
  subst hUnl
  split at h
  all_goals
    obtain ⟨capPayout, sM, hCap, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    have eUnl : s'.readU64 (rData + PvRecOff.withdrawUnlockSlot) = s.slot + delay := by svm_frame_close
    have eCap : s'.readU64 (rData + PvRecOff.exitCapPayout) = capPayout := hsM₆ ▸ SvmState.readU64_writeU64_same ..
    refine ⟨by svm_frame_close, by svm_frame_close, by rw [eUnl, UInt64.toNat_add, Nat.mod_eq_of_lt hadd],
      fun hz => ?_, fun hnz hr => ?_⟩
  · exact eCap ▸ (pure_ok_iff ..).mp hCap |>.1 ▸ rfl
  · exact absurd (beq_iff_eq.mp ‹(totCap == 0) = true›) hnz
  · exact absurd (beq_iff_eq.mpr hz) ‹¬ (totCap == 0) = true›
  · rw [eCap, (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hCap).2.1]

theorem compiled_pv_requestWithdraw_locks_timer_and_cap {input : Ptr} {s s' : SvmState}
    (hSpLo : 200 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleRequestWithdrawVault input s = .ok () s') : PvRequestConcl input s s' := by
  unfold handleRequestWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup]
  obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have ⟨hSlot, _, hSp, hFr, _⟩ := DoStep.do_getSlot_ok (by omega) hSpHi (pv_getClockSlot_eq _ _ _ hClk)
  have hroom : MathSpecs.StackRoom sC 64 := by
    unfold MathSpecs.StackRoom
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSp, u64_sub_toNat_noWrap (Nat.le_of_lt (h40 ▸ by omega)), h40]
    omega
  subst hSlot
  svm_symexec +split h
  all_goals
    have hCtx := pvNavCtx_of_steps (nMkts := n - 5) (by
      first
      | exact (by
          simp only [hc, ↓reduceIte]
          exact hcursor_4)
      | simp [hc]) hmCtx hsC₁ hsC₂ hsC₃ hsC₄
    obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨n, vault, ix, progId, receipt, owner, vaultPfl, percProg, mCtx, sC, sC₄, navOut, totCap, navDep, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_6, UInt64.lt_iff_toNat_lt.mp hreq_17.1.1.1,
      hreq_17.1.1.2, hreq_18, hClk, hCtx, hNav, fun hvR hvV => ?_⟩
    have hMS : MemStackOr s sC (fun _ => False) := fun x hx => hFr x (fun hin => hx (Or.inl hin))
    have hd : sC.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) =
        s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) := by svm_frame_close
    rw [hd] at hadd
    exact pv_request_body (s := s) hvR hadd (by rw [hd]) h

/-- Effects of `pvApplyDepositReceipt`: latest `startSlot`, smallest `minShares`, exact share growth. -/
def PvDepositEffects (rData vData : Ptr) (curSlot amount mintSh newTotSh : UInt64) (s s' : SvmState) : Prop :=
    (s'.readU64 (rData + PvRecOff.shares)).toNat = (s.readU64 (rData + PvRecOff.shares)).toNat + mintSh.toNat ∧
    s'.readU64 (rData + PvRecOff.startSlot) = curSlot ∧ s'.readU64 (rData + PvRecOff.lastDepositSlot) = curSlot ∧
    s'.readU64 (vData + PvOff.totalShares) = newTotSh ∧ s'.readU64 (rData + PvRecOff.minShares) =
      (if s.readU64 (rData + PvRecOff.shares) == 0 then s.readU64 (rData + PvRecOff.shares) + mintSh
       else if s.readU64 (rData + PvRecOff.minShares) <= s.readU64 (rData + PvRecOff.shares) + mintSh
         then s.readU64 (rData + PvRecOff.minShares) else s.readU64 (rData + PvRecOff.shares) + mintSh) ∧
    s'.readU64 (rData + PvRecOff.minShares) ≤ s'.readU64 (rData + PvRecOff.shares) ∧
    s'.readU64 (vData + PvOff.totalDeposited) =
      PercolatorVault.satAdd64 (s.readU64 (vData + PvOff.totalDeposited)) amount

set_option hygiene false in
local macro "apply_dep_close" : tactic =>
  `(tactic| (
    have eSh : s'.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.shares) + mintSh := by svm_frame_close
    have eMin : s'.readU64 (rData + PvRecOff.minShares) =
        (if s.readU64 (rData + PvRecOff.shares) == 0 then s.readU64 (rData + PvRecOff.shares) + mintSh
         else if s.readU64 (rData + PvRecOff.minShares) <= s.readU64 (rData + PvRecOff.shares) + mintSh
           then s.readU64 (rData + PvRecOff.minShares) else s.readU64 (rData + PvRecOff.shares) + mintSh) := by
      svm_frame_close
    refine ⟨by rw [eSh, UInt64.toNat_add, Nat.mod_eq_of_lt hadd], by svm_frame_close, by svm_frame_close,
      by svm_frame_close, eMin, ?_, by svm_frame_close⟩
    rw [eMin, eSh]
    split
    · exact UInt64.le_refl _
    · split <;> first | assumption | exact UInt64.le_refl _))

theorem compiled_pv_applyDeposit_effects {rData vData : Ptr} {existing : Bool}
    {curSlot amount mintSh newTotSh : UInt64} {s s' : SvmState} (hr : SpanValid rData PvRecOff.size)
    (hv : SpanValid vData PvOff.size) (hd : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (h : pvApplyDepositReceipt rData vData existing curSlot amount mintSh newTotSh s = .ok () s') :
    PvDepositEffects rData vData curSlot amount mintSh newTotSh s s' := by
  unfold pvApplyDepositReceipt at h
  svm_symexec +split h using [accruePvReceipt]
  · have a1 : s₂.readU64 (rData + PvRecOff.shares) = s.readU64 (rData + PvRecOff.shares) := by svm_frame_close
    have a2 : s₂.readU64 (rData + PvRecOff.minShares) = s.readU64 (rData + PvRecOff.minShares) := by svm_frame_close
    have a3 : s₈.readU64 (vData + PvOff.totalDeposited) = s.readU64 (vData + PvOff.totalDeposited) := by svm_frame_close
    rw [a1, a2] at hs₈
    rw [a1] at hs₄ hadd
    rw [a3] at hs₉
    apply_dep_close
  · have a3 : s₆.readU64 (vData + PvOff.totalDeposited) = s.readU64 (vData + PvOff.totalDeposited) := by svm_frame_close
    rw [a3] at hs₇
    apply_dep_close

def PvDepositConcl (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt depositor : Ptr)
    (minOut curSlot : UInt64) (sI sC : SvmState),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
    AccountView.nextCursor receipt s = .ok depositor s ∧
    (s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) ≠ 0 → sI = s) ∧
    (s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = 0 →
      pvInitDepositReceipt vault receipt depositor s = .ok () sI) ∧
    OracleAmmMatcher.ammOptIxU64 ix 17 9 sI = .ok minOut sI ∧ PercolatorVault.getClockSlot sI = .ok curSlot sC ∧
    (24 ≤ sC.stackSp.toNat →
      ∃ (vaultPfl percProg : AccountView) (mCtx : Ptr) (pre navOut : SvmState) (totCap : UInt64),
        pvNavCtx (n - 10) percProg sC = .ok mCtx pre ∧
        loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot pre = .ok (totCap, totCap) navOut ∧
        (8 ≤ navOut.stackSp.toNat → ∃ (mintSh newTotSh : UInt64) (sPre sPost : SvmState),
          (navOut.readU64 (vault.dataPtr + PvOff.totalShares) = 0 → sPre = navOut) ∧
          (navOut.readU64 (vault.dataPtr + PvOff.totalShares) ≠ 0 → Math.mulDiv64 (s.readU64 (ix.ptr + 1))
            (navOut.readU64 (vault.dataPtr + PvOff.totalShares)) totCap navOut = .ok mintSh sPre) ∧
          minOut ≤ mintSh ∧ pvApplyDepositReceipt (AccountView.dataPtr receipt) vault.dataPtr
            (s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) != 0) curSlot (s.readU64 (ix.ptr + 1))
            mintSh newTotSh sPre = .ok () sPost ∧
          (SpanValid (AccountView.dataPtr receipt) PvRecOff.size → SpanValid vault.dataPtr PvOff.size →
            spansDisjoint (AccountView.dataPtr receipt) PvRecOff.size vault.dataPtr PvOff.size →
            PvDepositEffects (AccountView.dataPtr receipt) vault.dataPtr curSlot (s.readU64 (ix.ptr + 1))
              mintSh newTotSh sPre sPost)))

set_option hygiene false in
local macro "pv_deposit_tail" : tactic =>
  `(tactic| (
    svm_symexec +split h
    all_goals
      have hCtx := pvNavCtx_of_steps (nMkts := n - 10) (by
        first
        | exact (by
            simp only [‹n - 10 > 0›, ↓reduceIte]
            assumption)
        | simp [‹¬ n - 10 > 0›]) hmCtx hsC₁ hsC₂ hsC₃ hsC₄
      obtain ⟨⟨totCap, navDep⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
      svm_symexec h
      refine ⟨vaultPfl, percProg, mCtx, _, navOut, totCap, hCtx, ‹navDep = totCap› ▸ hNav, fun hroom2 => ?_⟩
      subst ‹navDep = totCap›
      svm_symexec +split h
    all_goals
      obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
      refine ⟨_, _, _, sPost, ?_, ?_, by assumption, hApp,
        fun hr hv hd => compiled_pv_applyDeposit_effects hr hv hd hApp⟩
    all_goals first
      | exact fun h0 => by first | rfl | exact absurd h0 (by assumption)
      | exact fun hne => by first | assumption | exact absurd (by assumption) hne))

theorem compiled_pv_deposit_updates_minShares_and_startSlot {input : Ptr} {s s' : SvmState}
    (h : handleDepositVault input s = .ok () s') : PvDepositConcl input s := by
  unfold handleDepositVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  all_goals
    obtain ⟨minOut, sOpt2, hOpt, h⟩ := (bind_ok_iff ..).mp h
    have eOpt := (by
      unfold OracleAmmMatcher.ammOptIxU64
      exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _) :
      PureM (OracleAmmMatcher.ammOptIxU64 ix 17 9)) _ _ _ hOpt
    subst sOpt2
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  · refine ⟨n, vault, ix, progId, receipt, depositor, minOut, curSlot, _, sC, hparse, hcursor, hcursor_1,
      fun hne => absurd hc hne, fun _ => pvInitDepositReceipt_of_steps hreq_23 hzero hs₂ hcopy hcopy_1,
      hOpt, hClk, fun hroom1 => ?_⟩
    pv_deposit_tail
  · refine ⟨n, vault, ix, progId, receipt, depositor, minOut, curSlot, s, sC, hparse, hcursor, hcursor_1,
      fun _ => rfl, fun hz => absurd hz hc, hOpt, hClk, fun hroom1 => ?_⟩
    pv_deposit_tail

theorem compiled_pv_exitCap_gate_and_cap {rData : Ptr} {burnSh livePayout curSlot payout : UInt64}
    {s s' : SvmState} (hroom : MathSpecs.StackRoom s 8)
    (h : pvExitCapLimit rData burnSh livePayout curSlot s = .ok payout s') :
    0 < (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat ∧
    burnSh ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
    s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
    payout.toNat ≤ burnSh.toNat * (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat /
      (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat := by
  unfold pvExitCapLimit at h
  svm_symexec h
  refine ⟨hmulDiv_1, hreq_1, hreq_2, ?_, ?_⟩ <;> rw [hret] <;> split
  · exact UInt64.le_refl _
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_le fun hh => ‹¬ livePayout ≤ capLimit›
      (UInt64.le_iff_toNat_le.mpr hh))
  · exact hmulDiv_2 ▸ UInt64.le_iff_toNat_le.mp ‹_›
  · exact hmulDiv_2 ▸ Nat.le_refl _

theorem compiled_pv_applyWithdraw_shrinks_minShares {receipt owner : AccountView} {remSh burnSh : UInt64}
    {s s' : SvmState} (hr : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (hroom : MathSpecs.StackRoom s 8) (hrem : remSh ≠ 0)
    (h : pvApplyWithdrawReceipt receipt owner remSh burnSh s = .ok () s') :
    s'.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = remSh ∧
    s'.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) =
      (if s.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) <= remSh
        then s.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else remSh) ∧
    s'.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) ≤ remSh := by
  unfold pvApplyWithdrawReceipt at h
  have hrb : (remSh == 0) = false := by simp [hrem]
  svm_symexec +split h using [pvCommitExitQueue]
  all_goals
    have e2 : s'.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) =
        (if s.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) <= remSh
          then s.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else remSh) := by svm_frame_close
    refine ⟨by svm_frame_close, e2, ?_⟩
    rw [e2]
    split <;> first | assumption | exact UInt64.le_refl _

/-- Effects of the queued-withdrawal payout gate (`delay = 0` pays live vs `delay > 0` cap). -/
def PvQueuedEffects (rData : Ptr) (delay burnSh livePayout curSlot payout : UInt64) (sA : SvmState) : Prop :=
  (delay = 0 → payout = livePayout) ∧ (0 < delay.toNat → MathSpecs.StackRoom sA 8 →
    0 < (sA.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat ∧
    burnSh ≤ sA.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
    sA.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
    payout.toNat ≤ burnSh.toNat * (sA.readU64 (rData + PvRecOff.exitCapPayout)).toNat /
      (sA.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat)

theorem compiled_pv_queuedPayout_effects {rData : Ptr} {delay burnSh livePayout curSlot payout : UInt64}
    {sA sB : SvmState} (h : pvQueuedPayout rData delay burnSh livePayout curSlot sA = .ok payout sB) :
    PvQueuedEffects rData delay burnSh livePayout curSlot payout sA := by
  unfold pvQueuedPayout at h
  refine ⟨fun hz => ?_, fun hpos hroom => compiled_pv_exitCap_gate_and_cap hroom (by
    have hg : delay > 0 := UInt64.lt_iff_toNat_lt.mpr hpos
    simp only [hg, ↓reduceIte] at h
    exact h)⟩
  have : ¬ delay > 0 := fun hg => by
    have := UInt64.lt_iff_toNat_lt.mp hg
    simp [hz] at this
  simp only [this, ↓reduceIte, pure_ok_iff] at h
  exact h.1

/-- Effects of `pvApplyWithdrawReceipt` on a partial withdrawal. -/
def PvWithdrawReceiptEffects (receipt : AccountView) (remSh : UInt64) (sPre sPost : SvmState) : Prop :=
  sPost.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = remSh ∧
  sPost.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) =
    (if sPre.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) <= remSh
      then sPre.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else remSh) ∧
  sPost.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) ≤ remSh

def PvWithdrawConcl (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId receipt owner : Ptr)
    (curSlot : UInt64) (sC : SvmState),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok receipt s ∧
    AccountView.nextCursor receipt s = .ok owner s ∧ PercolatorVault.getClockSlot s = .ok curSlot sC ∧
    (24 ≤ sC.stackSp.toNat →
      (sC.readU64 (AccountView.dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
        (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat ∧
      ∃ (vaultPfl percProg : AccountView) (mCtx : Ptr) (pre navOut : SvmState) (cap nav : UInt64),
        loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot pre = .ok (cap, nav) navOut ∧
        (8 ≤ navOut.stackSp.toNat → ∃ (burnSh curSh totSh livePayout delay payout : UInt64)
          (sA sB sPre sPost : SvmState),
            delay = sA.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ∧ 0 < burnSh.toNat ∧
            burnSh ≤ curSh ∧ curSh ≤ totSh ∧
            DEAD_PV_SHARES ≤ totSh - burnSh ∧ (cap = 0 → livePayout = 0) ∧
            (cap ≠ 0 → livePayout.toNat = burnSh.toNat * cap.toNat / totSh.toNat) ∧
            pvQueuedPayout (AccountView.dataPtr receipt) delay burnSh livePayout curSlot sA = .ok payout sB ∧
            PvQueuedEffects (AccountView.dataPtr receipt) delay burnSh livePayout curSlot payout sA ∧
            pvApplyWithdrawReceipt receipt owner (curSh - burnSh) burnSh sPre = .ok () sPost ∧
            (curSh - burnSh ≠ 0 → SpanValid (AccountView.dataPtr receipt) PvRecOff.size →
              MathSpecs.StackRoom sPre 8 → PvWithdrawReceiptEffects receipt (curSh - burnSh) sPre sPost)))

theorem compiled_pv_withdraw_caps_reward_at_request {input : Ptr} {s s' : SvmState}
    (h : handleWithdrawVault input s = .ok () s') : PvWithdrawConcl input s := by
  unfold handleWithdrawVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  all_goals
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨n, vault, ix, progId, receipt, owner, curSlot, sC, hparse, hcursor, hcursor_1, hClk, fun hroom1 => ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    have hlock : (sC.readU64 (AccountView.dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
        (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat := by
      have h1 := UInt64.le_iff_toNat_le.mp ‹curSlot ≥ _›
      rw [UInt64.toNat_add] at h1
      omega
    refine ⟨hlock, vaultPfl, percProg, mCtx, _, navOut, cap, nav, hNav, fun hroom2 => ?_⟩
    svm_symexec +split h
  all_goals
    obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    obtain ⟨_, sPost, hApp, _⟩ := (bind_ok_iff ..).mp h
    refine ⟨_, _, _, _, _, payout, _, sB, _, sPost, rfl,
      ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›.1.1.1,
      ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›.1.1.2,
      ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›.1.2,
      ‹((_ > 0 ∧ _ ≤ _) ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›.2,
      fun hz => ?_, fun hne => ?_, hQ, compiled_pv_queuedPayout_effects hQ, hApp,
      fun hrem hv hroom => compiled_pv_applyWithdraw_shrinks_minShares hv hroom hrem hApp⟩
  all_goals first | rfl | exact absurd hz ‹¬cap = 0› | exact absurd ‹cap = 0› hne | assumption

theorem pure_checkPvMarketAllowedLoop (vData mid i count : UInt64) :
    PureM (checkPvMarketAllowedLoop vData mid i count) := by
  induction hfuel : (count.toNat - i.toNat) generalizing i count with
  | zero =>
    unfold checkPvMarketAllowedLoop
    split
    · next hlt => exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    · exact PureM.fail _
  | succ _ ih =>
    unfold checkPvMarketAllowedLoop
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU64 vData (PvOff.allowedMarkets + i * 8)) fun v =>
        PureM.cond (v == mid) (fun _ => PureM.pure _) fun _ => ih (i + 1) count ?_
      rw [LoopAuto.idx_succ_toNat hlt]
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.fail _

theorem pure_pvLegRawByMid (pData mid idx : UInt64) : PureM (pvLegRawByMid pData mid idx) := by
  induction hfuel : (MAX_LEGS.toNat - idx.toNat) generalizing idx with
  | zero =>
    unfold pvLegRawByMid
    split
    · next hlt => exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    · exact PureM.pure _
  | succ _ ih =>
    unfold pvLegRawByMid
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU8 _ _) fun a => PureM.bind (PureM.loadU64 _ _) fun m =>
        PureM.cond (a != 0 && m == mid) (fun _ => PureM.loadU64 _ _) fun _ => ih (idx + 1) ?_
      rw [LoopAuto.idx_succ_toNat hlt]
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.pure _

theorem compiled_pvCheckTakeoverFee_spec {feeTok : AccountView} {victimData : Ptr}
    {mid gap preFee preRaw postFee : UInt64} {sCpi sChk : SvmState}
    (h : pvCheckTakeoverFee feeTok victimData mid gap preFee preRaw sCpi = .ok postFee sChk) :
    postFee = sCpi.readU64 (AccountView.dataPtr feeTok + 64) ∧ preFee ≤ postFee ∧
    ∃ (postRaw need : UInt64) (sM : SvmState),
      pvLegRawByMid victimData mid 0 sCpi = .ok postRaw sCpi ∧ postRaw ≤ preRaw ∧
      Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE sCpi = .ok need sM ∧ need ≤ postFee - preFee := by
  unfold pvCheckTakeoverFee at h
  svm_symexec h
  obtain ⟨postRaw, s2, hRaw, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_pvLegRawByMid _ _ _) _ _ _ hRaw).symm
  obtain ⟨hReq, h⟩ := SvmPeel.bind_require_ok h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
  obtain ⟨_, _, hCov, h⟩ := (bind_ok_iff ..).mp h
  unfold pvTakeoverFeeCovers at hCov
  obtain ⟨need, sM, hMul, hCov⟩ := (bind_ok_iff ..).mp hCov
  obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
  exact ⟨rfl, hReq.1, postRaw, need, sM, hRaw, hReq.2, hMul, of_decide_eq_true (require_ok_iff .. |>.mp hCov).1⟩

def PvTakeoverFeeConcl (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
      (progId ammCtx mkt victimPfl vaultFeeTok percProg feedAcc : Ptr) (gap : UInt64) (s₀ : SvmState),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      readPubkey s (AccountView.keyPtr percProg) = readPubkey s (vault.dataPtr + PvOff.percProg) ∧
      readPubkey s (AccountView.keyPtr vaultFeeTok) = readPubkey s (vault.dataPtr + PvOff.vaultFeeTok) ∧
      s.readU8 (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      pvTakeoverSpotGap (AccountView.dataPtr ammCtx) (AccountView.dataPtr mkt) feedAcc
        (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) s = .ok gap s₀ ∧
      readPubkey s₀ (AccountView.ownerPtr victimPfl) = readPubkey s₀ (AccountView.keyPtr percProg) ∧
      s₀.readU64 (victimPfl + ABI.accDataLenOffset) = PflOff.size ∧
      (72 ≤ s₀.stackSp.toNat →
        ∃ (accs9 trailStart preRaw postFee postRaw need : UInt64) (sPre sCpi sM : SvmState),
          pvLegRawByMid (AccountView.dataPtr victimPfl) (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
            0 s₀ = .ok preRaw s₀ ∧
          cpiTakeoverLiquidateSigned percProg accs9 (s₀.readU64 (ix.ptr + 1)) vault.keyPtr
            (s₀.readU8 (vault.dataPtr + PvOff.pdaBump)) trailStart (n - 13) sPre = .ok () sCpi ∧
          postFee = sCpi.readU64 (AccountView.dataPtr vaultFeeTok + 64) ∧
          s₀.readU64 (AccountView.dataPtr vaultFeeTok + 64) ≤ postFee ∧
          pvLegRawByMid (AccountView.dataPtr victimPfl) (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
            0 sCpi = .ok postRaw sCpi ∧ postRaw ≤ preRaw ∧
          Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE sCpi = .ok need sM ∧
          need ≤ postFee - s₀.readU64 (AccountView.dataPtr vaultFeeTok + 64))

theorem compiled_pv_takeover_realized_fee_covers_spot_gap {input : Ptr} {s s' : SvmState}
    (h : handleVaultTakeoverLiquidate input s = .ok () s') : PvTakeoverFeeConcl input s := by
  unfold handleVaultTakeoverLiquidate at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  obtain ⟨_, s1, hAllow, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_checkPvMarketAllowedLoop _ _ _ _) _ _ _ hAllow).symm
  obtain ⟨gap, s₀, hGap, h⟩ := (bind_ok_iff ..).mp h
  svm_symexec +split h
  obtain ⟨preRaw, s₁, hRaw, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_pvLegRawByMid _ _ _) _ _ _ hRaw).symm
  refine ⟨n, vault, ix, progId, ammCtx, mkt, victimPfl, vaultFeeTok, percProg, feedAcc, gap, s₀, hparse,
    hreq_17, hreq_20, hreq_31, hGap, hreq_36, hreq_37, fun hroom => ?_⟩
  svm_symexec +split h
  all_goals
    obtain ⟨_, sCpi, hCpi, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨postFee, sChk, hChk, _⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hpf, hle, postRaw, need, sM, hRaw2, hrr, hMul, hnd⟩ := compiled_pvCheckTakeoverFee_spec hChk
    exact ⟨_, _, preRaw, postFee, postRaw, need, _, sCpi, sM, hRaw, hCpi, hpf, hle, hRaw2, hrr, hMul, hnd⟩

theorem compiled_pv_setVaultMatcher_pins_lpPfl {input : Ptr} {s s' : SvmState}
    (h : handleSetVaultMatcher input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
      (progId payer vaultPfl vaultAuthPda percProg mc : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok payer s ∧
      AccountView.nextCursor payer s = .ok vaultPfl s ∧ AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok percProg s ∧ AccountView.nextCursor percProg s = .ok mc s ∧
      s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr vaultPfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
      readPubkey s (AccountView.ownerPtr mc) = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
      readPubkey s (AccountView.dataPtr mc + OracleAmmMatcher.AmmOff.lpPfl) =
        readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) := by
  unfold handleSetVaultMatcher at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  exact ⟨n, vault, _, progId, payer, vaultPfl, vaultAuthPda, percProg, mc, hparse, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hreq_7, hreq_13, hreq_18, hreq_23⟩

theorem compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth {input : Ptr} {s s' : SvmState}
    (h : handleInitVault input s = .ok () s') :
    ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg allowedMatcherProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) s ∧
      s.readU64 (vaultFeeTok + ABI.accDataLenOffset) = 165 ∧
      s.readU64 (AccountView.dataPtr vaultFeeTok + 64) = 0 ∧
      readPubkey s (AccountView.dataPtr vaultFeeTok + 32) = readPubkey s (AccountView.keyPtr vaultAuthPda) ∧
      s.readU32 (AccountView.dataPtr vaultFeeTok + 72) = 0 ∧
      s.readU32 (AccountView.dataPtr vaultFeeTok + 128) = 0 := by
  unfold handleInitVault at h
  svm_symexec +split h using [checkSplTokenOwnerPtr, OracleAmmMatcher.ammOptIxU64]
  all_goals exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix,
    progId, hparse, hreq_16, hreq_17.2, hreq_19, hreq_20.1, hreq_20.2⟩

end Vault

section Amm
open Percolator.OracleAmmMatcher

theorem compiled_amm_reward_counters_spoof_proof_and_capped {d : Ptr}
    {authMag feedP lpEquity curSlot : UInt64} {s s' : SvmState}
    (hv : SpanValid d AmmOff.size) (hroom : MathSpecs.StackRoom s 8)
    (h : updateAmmRewardCounters d authMag feedP lpEquity curSlot s = .ok () s') :
    ((authMag = 0 ∨ s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0) →
      s'.readU64 (d + AmmOff.totalFillCount) = s.readU64 (d + AmmOff.totalFillCount) ∧
      s'.readU64 (d + AmmOff.totalVolumeQty) = s.readU64 (d + AmmOff.totalVolumeQty) ∧
      s'.readU64 (d + AmmOff.totalVolumeNotional) = s.readU64 (d + AmmOff.totalVolumeNotional) ∧
      s'.readU64 (d + AmmOff.cumActiveSlots) = s.readU64 (d + AmmOff.cumActiveSlots)) ∧
    (s.readU64 (d + AmmOff.minEquity) ≠ 0 →
      s'.readU64 (d + AmmOff.minEquity) ≠ 0 ∧ s'.readU64 (d + AmmOff.minEquity) ≤ s.readU64 (d + AmmOff.minEquity)) ∧
    (0 < lpEquity → lpEquity < s.readU64 (d + AmmOff.minEquity) → s'.readU64 (d + AmmOff.minEquity) = lpEquity) ∧
    (0 < lpEquity → s.readU64 (d + AmmOff.minEquity) = 0 → s'.readU64 (d + AmmOff.minEquity) = lpEquity) := by
  unfold updateAmmRewardCounters at h
  svm_symexec +split h
  all_goals refine ⟨fun hcond => ?_, fun hold => ?_, fun hpos hlt => ?_, fun hpos hz => ?_⟩
  all_goals (try subst hpost)
  all_goals first
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> svm_frame_close)
    | (exfalso
       rcases hcond with h0 | h1
       · first | simp [h0] at hc_2 | simp [h0] at hc_1
       · apply h1
         first | assumption | exact Eq.symm (by svm_frame_close : s.readU64 (d + AmmOff.exitRequestSlot) =
             s₁.readU64 (d + AmmOff.exitRequestSlot)) ▸ ‹_›)
    | exact ⟨hold, UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)⟩
    | (have e : s'.readU64 (d + AmmOff.minEquity) = s.readU64 (d + AmmOff.minEquity) := by svm_frame_close
       rw [e]
       exact ⟨hold, UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)⟩)
    | (have e : s'.readU64 (d + AmmOff.minEquity) = lpEquity := by svm_frame_close
       rw [e]
       rcases hc_1 with h | h
       · exact absurd h hold
       · exact ⟨fun h0 => by simp [h0] at hc, UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h))⟩)
    | svm_frame_close | exact absurd (Or.inr hlt) hc_1 | exact absurd (Or.inl hz) hc_1 | exact absurd hpos hc

theorem compiled_amm_requestExit_locks_cooldown {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleRequestAmmExit input s = .ok () s') :
    ∃ (ctx lpPfl lpOwner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, lpPfl, lpOwner, ix, progId) s ∧
      s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr lpOwner) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) ∧
      s.readU8 (AccountView.dataPtr ctx + AmmOff.paused) = 0 ∧
      s.readU64 (AccountView.dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
      (SpanValid (AccountView.dataPtr ctx) AmmOff.size →
        s'.readU64 (AccountView.dataPtr ctx + AmmOff.exitRequestSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr ctx + AmmOff.exitUnlockSlot)).toNat =
          s.slot.toNat + (s.readU64 (AccountView.dataPtr ctx + AmmOff.cooldownSlots)).toNat) := by
  unfold handleRequestAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, hreq_11, fun hv => ?_⟩
  have h2 : s'.readU64 (AccountView.dataPtr ctx + AmmOff.exitUnlockSlot) =
      s.slot + s₁.readU64 (AccountView.dataPtr ctx + AmmOff.cooldownSlots) := by svm_frame_close
  have h3 : s₁.readU64 (AccountView.dataPtr ctx + AmmOff.cooldownSlots) =
      s.readU64 (AccountView.dataPtr ctx + AmmOff.cooldownSlots) := by svm_frame_close
  exact ⟨by svm_frame_close, by rw [h2, h3, UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa [h3] using hadd)]⟩

theorem compiled_amm_cancelExit_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (_hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleCancelAmmExit input s = .ok () s') :
    ∃ (ctx lpPfl lpOwner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, lpPfl, lpOwner, ix, progId) s ∧
      s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr lpOwner) = readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) ∧
      s.readU64 (AccountView.dataPtr ctx + AmmOff.exitRequestSlot) ≠ 0 ∧
      (SpanValid (AccountView.dataPtr ctx) AmmOff.size →
        s'.readU64 (AccountView.dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
        s'.readU64 (AccountView.dataPtr ctx + AmmOff.exitUnlockSlot) = 0 ∧
        s'.readU64 (AccountView.dataPtr ctx + AmmOff.startSlot) = s.slot ∧
        s'.readU64 (AccountView.dataPtr ctx + AmmOff.lastRewardSlot) = s.slot) := by
  unfold handleCancelAmmExit at h
  svm_symexec h using [checkAmmExitAuth]
  refine ⟨ctx, lpPfl, lpOwner, _, progId, hparse, hreq_8, hreq_9, hreq_10, fun hv =>
    ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, ?_⟩⟩
  subst s'
  exact SvmState.readU64_writeU64_same ..

theorem compiled_amm_exitGate_fails_closed_after_unlock {d : Ptr} {curSlot : UInt64} {s s' : SvmState}
    (h : requireAmmExitOpen d curSlot s = .ok () s') :
    s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → curSlot < s.readU64 (d + AmmOff.exitUnlockSlot) := by
  unfold requireAmmExitOpen at h
  svm_symexec +split h
  · exact fun _ => UInt64.lt_iff_toNat_lt.mpr (UInt64.lt_iff_toNat_lt.mp hreq)
  · exact fun hne => absurd (by simpa using hc) hne

theorem compiled_amm_persistInvLegacy_tracks_inventory_when_decay_zero {sPtr : Ptr}
    {decaySlots authMag ammInv : UInt64} {ammSide : UInt8} {s s' : SvmState}
    (hv : SpanValid sPtr AmmOff.slotStride)
    (h : persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide s = .ok () s') :
    (decaySlots = 0 → 0 < authMag.toNat →
      s'.readU64 (sPtr + AmmSlotOff.lastAmmInv) = ammInv ∧ s'.readU8 (sPtr + AmmSlotOff.lastAmmSide) = ammSide) := by
  unfold persistAmmInvLegacy at h
  svm_symexec +split h
  · exact fun _ _ => ⟨by svm_frame_close, by svm_frame_close⟩
  · exact fun hz hp => absurd (by simp_all : False) id

end Amm

open Percolator.PercolatorVault Percolator.OracleAmmMatcher in
/-- Compiled summary for the vault bounty. -/
theorem vault_bounty_not_claimable :
    (∀ (input : Ptr) (s s' : SvmState), 200 < s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      handleRequestWithdrawVault input s = .ok () s' → PvRequestConcl input s s') ∧
    (∀ (rData : Ptr) (burnSh livePayout curSlot payout : UInt64) (s s' : SvmState), MathSpecs.StackRoom s 8 →
      pvExitCapLimit rData burnSh livePayout curSlot s = .ok payout s' →
      burnSh ≤ s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧ payout ≤ livePayout ∧
      payout.toNat ≤ burnSh.toNat * (s.readU64 (rData + PvRecOff.exitCapPayout)).toNat /
        (s.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat) ∧
    (∀ (input : Ptr) (s s' : SvmState), handleInitVault input s = .ok () s' →
      ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg allowedMatcherProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr),
        Input.parseStrict8 input PErr.aliasedAccounts s =
          .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) s ∧
        s.readU64 (vaultFeeTok + ABI.accDataLenOffset) = 165 ∧ s.readU64 (AccountView.dataPtr vaultFeeTok + 64) = 0 ∧
        readPubkey s (AccountView.dataPtr vaultFeeTok + 32) = readPubkey s (AccountView.keyPtr vaultAuthPda) ∧
        s.readU32 (AccountView.dataPtr vaultFeeTok + 72) = 0 ∧ s.readU32 (AccountView.dataPtr vaultFeeTok + 128) = 0) ∧
    (∀ (input : Ptr) (s s' : SvmState), handleSetVaultMatcher input s = .ok () s' →
      ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
        (progId payer vaultPfl vaultAuthPda percProg mc : Ptr),
        Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ vault.nextCursor s = .ok payer s ∧
        AccountView.nextCursor payer s = .ok vaultPfl s ∧ AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
        AccountView.nextCursor vaultAuthPda s = .ok percProg s ∧ AccountView.nextCursor percProg s = .ok mc s ∧
        s.readU8 (vault + ABI.accIsSignerOffset) ≠ 0 ∧
        readPubkey s (AccountView.keyPtr vaultPfl) = readPubkey s (vault.dataPtr + PvOff.vaultPortfolio) ∧
        readPubkey s (AccountView.ownerPtr mc) = readPubkey s (vault.dataPtr + PvOff.allowedMatcherProg) ∧
        readPubkey s (AccountView.dataPtr mc + OracleAmmMatcher.AmmOff.lpPfl) =
          readPubkey s (vault.dataPtr + PvOff.vaultPortfolio)) ∧
    (∀ (input : Ptr) (s s' : SvmState), handleVaultTakeoverLiquidate input s = .ok () s' →
      PvTakeoverFeeConcl input s) ∧
    (∀ (d : Ptr) (curSlot : UInt64) (s s' : SvmState), requireAmmExitOpen d curSlot s = .ok () s' →
      s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 → curSlot < s.readU64 (d + AmmOff.exitUnlockSlot)) := by
  refine ⟨fun _ _ _ hLo hHi h => compiled_pv_requestWithdraw_locks_timer_and_cap hLo hHi h,
    fun _ _ _ _ _ _ _ hroom h => by
      obtain ⟨_, h2, h3, h4, h5⟩ := compiled_pv_exitCap_gate_and_cap hroom h
      exact ⟨h2, h3, h4, h5⟩,
    fun _ _ _ h => compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth h,
    fun _ _ _ h => compiled_pv_setVaultMatcher_pins_lpPfl h,
    fun _ _ _ h => compiled_pv_takeover_realized_fee_covers_spot_gap h,
    fun _ _ _ _ h => compiled_amm_exitGate_fails_closed_after_unlock h⟩

#print axioms compiled_pv_accrue_freezes_queued_shares
#print axioms compiled_pv_cancelWithdraw_resets_start_slot
#print axioms compiled_pv_requestWithdraw_locks_timer_and_cap
#print axioms compiled_pv_applyDeposit_effects
#print axioms compiled_pv_deposit_updates_minShares_and_startSlot
#print axioms compiled_pv_exitCap_gate_and_cap
#print axioms compiled_pv_applyWithdraw_shrinks_minShares
#print axioms compiled_pv_queuedPayout_effects
#print axioms compiled_pv_withdraw_caps_reward_at_request
#print axioms compiled_amm_reward_counters_spoof_proof_and_capped
#print axioms compiled_amm_requestExit_locks_cooldown
#print axioms compiled_amm_cancelExit_resets_start_slot
#print axioms compiled_pvCheckTakeoverFee_spec
#print axioms compiled_pv_takeover_realized_fee_covers_spot_gap
#print axioms compiled_pv_setVaultMatcher_pins_lpPfl
#print axioms compiled_pv_initVault_forbids_feeTok_delegate_and_close_auth
#print axioms compiled_amm_exitGate_fails_closed_after_unlock
#print axioms compiled_amm_persistInvLegacy_tracks_inventory_when_decay_zero
#print axioms vault_bounty_not_claimable

end Percolator.Verify.TypedVaultAmmRewards
