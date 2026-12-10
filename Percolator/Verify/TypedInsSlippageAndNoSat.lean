import Percolator.InsuranceModule
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedInsuranceSpecs
namespace Percolator.Verify.TypedInsSlippageAndNoSat
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.SharePoolMath
open InsuranceModule Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedAdlSafety (ceilDivN ceilDivN_le_of_le_mul le_ceilDivN_mul)
private theorem deposit_cash_floor {cash fronted total amount k retained scale : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted) (hScale : 0 < scale)
    (hRetained : retained ≤ scale) (hBacking : (cash + fronted) * retained ≤ cash * scale)
    (hMint : k ≤ insDepositMintNat total (cash + fronted) amount) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (k * amount * retained) / ((k + 1) * scale) ≤ payout := by
  let cfg := PoolConfig.unoffset
  have hMintEq : insDepositMintNat total (cash + fronted) amount = mintShares cfg amount total (cash + fronted) := by
    simp only [insDepositMintNat, cfg, mintShares, PoolConfig.unoffset, Nat.add_zero,
      Nat.ne_of_gt hTotal, Nat.ne_of_gt hNav, ↓reduceIte]
  let mint := mintShares cfg amount total (cash + fronted)
  have hPayEq : insWithdrawPayoutNat mint (cash + amount) (total + mint) =
      redeemAssets cfg mint (total + mint) (cash + amount) := by
    simp only [insWithdrawPayoutNat, cfg, redeemAssets, PoolConfig.unoffset, Nat.add_zero,
      Nat.pos_iff_ne_zero.mp (by omega : 0 < total + mint), ↓reduceIte]
  let Ext : PoolState → Nat → Prop := fun st newA => (cash + fronted) * retained * st.totalShares ≤ scale * total * newA
  have hExt : Ext ⟨total + mint, cash + fronted + amount⟩ (cash + amount) := by
    have hRat : (cash + fronted) * (total + mint) ≤ (cash + fronted + amount) * total := by
      simpa only [RatioLe, mint, cfg, PoolConfig.unoffset, Nat.add_zero] using
        deposit_preserves_ratio_ge cfg amount total (cash + fronted)
    have h2 := Nat.add_le_add hBacking (Nat.mul_le_mul_left amount hRetained)
    rw [← Nat.add_mul, ← Nat.add_mul] at h2
    have := Nat.mul_le_mul_right retained hRat
    have := Nat.mul_le_mul_right total h2
    grind
  simpa only [hMintEq, mint, hPayEq] using (late_depositor_cash_floor_with_loss_bound cfg amount retained scale
    (s0 := ⟨total, cash + fronted⟩) (by simpa [cfg, PoolConfig.unoffset] using hTotal)
    (by simpa [cfg, PoolConfig.unoffset] using hNav) hScale
    (fun _ _ _ h => by simpa [cfg, PoolConfig.unoffset, Ext] using h) hRetained
    (SharePoolTrace.single (.externalCashDelta _ (cash + amount) hExt))).2.2.2 k (hMintEq ▸ hMint)
theorem ins_deposit_exact_truncation_floor {cash fronted total amount maxFrontBps k : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps)
    (hMint : k ≤ insDepositMintNat total (cash + fronted) amount) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    k * (10_000 - maxFrontBps) * amount - (k + 1) * 10_000 ≤ payout * (k + 1) * 10_000 := by
  have hBacking : (cash + fronted) * (10_000 - maxFrontBps) ≤ cash * 10_000 := by
    rw [Nat.mul_sub, Nat.add_mul]
    omega
  have hRound := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos k) (by decide))).mp
    (Nat.lt_succ_of_le (deposit_cash_floor hTotal hNav (by decide) (Nat.sub_le 10_000 maxFrontBps) hBacking hMint))
  change _ < (_ + 1) * ((k + 1) * 10_000) at hRound
  rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_right_comm k amount] at hRound
  omega
theorem ins_deposit_min_shares_bound {cash fronted total amount maxFrontBps : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted)
    (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (maxFrontBps = 0 →
      (1_000 ≤ mint → 1_000 * amount / 1_001 ≤ payout) ∧
      (10_000 ≤ mint → 10_000 * amount / 10_001 ≤ payout)) ∧
    (maxFrontBps = 5_000 →
      (1_000 ≤ mint → 1_000 * amount / 2_002 ≤ payout) ∧
      (10_000 ≤ mint → 10_000 * amount / 20_002 ≤ payout)) := by
  have f (sc : Nat) (hs : 0 < sc) (h1 : 1 ≤ sc) (hb : cash + fronted ≤ cash * sc) {k : Nat}
      (hm : k ≤ insDepositMintNat total (cash + fronted) amount) :
      k * amount / ((k + 1) * sc) ≤ insWithdrawPayoutNat (insDepositMintNat total (cash + fronted) amount)
        (cash + amount) (total + insDepositMintNat total (cash + fronted) amount) := by
    simpa only [Nat.mul_one] using deposit_cash_floor hTotal hNav hs h1 (by simpa only [Nat.mul_one] using hb) hm
  constructor
  · rintro rfl
    exact ⟨f 1 (by decide) (by omega) (by omega), f 1 (by decide) (by omega) (by omega)⟩
  · rintro rfl
    exact ⟨f 2 (by decide) (by omega) (by omega), f 2 (by decide) (by omega) (by omega)⟩
theorem compiled_deposit_min_shares_floor {input : Ptr} {s s' : SvmState}
    (hSp : MathSpecs.StackRoom s 16) (hK : peekPoolKind input s = .ok 0 s)
    (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (17 ≤ ix.len.toNat → TypedInsuranceSpecs.inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat →
       let amount := (s.readU64 (ix.ptr + 1)).toNat
       let k := (s.readU64 (ix.ptr + 9)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let bps := (s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)).toNat
       ∃ minted : Nat, minted = amount * S / (I + F) ∧ k ≤ minted ∧
         k * (10_000 - bps) * amount - (k + 1) * 10_000 ≤
           insWithdrawPayoutNat minted (I + amount) (S + minted) * (k + 1) * 10_000) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, _, _, _, _, _, ix, progId, hParse,
    _, _, hC1, hC2, hC3, hC4, _, _, _, _, _, _, _, _, _, hMk, _, _, _, _, _, _, hCap, hPricing, _⟩ :=
    TypedInsuranceSpecs.compiled_deposit_pricing_and_cpi hSp hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hParse, hC1, hC2, hC3, hC4, hMk, fun hLen hTotM hS => ?_⟩
  obtain ⟨minted, newTotSh, ⟨hz, _⟩ | ⟨hSPos, hNavPos, _, hMEq, _⟩, hK⟩ := hPricing hTotM
  · simp [hz] at hS
  · refine ⟨_, ?_, ?_, ins_deposit_exact_truncation_floor hSPos hNavPos hCap ?_⟩
    all_goals simp only [insDepositMintNat, Nat.ne_of_gt hSPos, Nat.ne_of_gt hNavPos, ↓reduceIte, ← hMEq]
    all_goals exact hK hLen
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      9 ≤ ix.len.toNat ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (TypedInsuranceSpecs.inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       TypedInsuranceSpecs.inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       TypedInsuranceSpecs.inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat =
           floorMulDiv (s.readU64 (ix.ptr + 1)).toNat nav.toNat
             (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) :=
  TypedInsuranceSpecs.compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (TypedInsuranceSpecs.inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) :=
  TypedInsuranceSpecs.compiled_cancelWithdraw_resets_start_slot hSpLo hSpHi h
theorem compiled_withdraw_caps_reward_at_request {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       TypedInsuranceSpecs.InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       TypedInsuranceSpecs.CoreInsWithdrawCpiContract (accKey s percProg) s.cpiHandler →
       ∃ payout : Nat,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let dly  := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F    := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S    := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let I'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
       let F'   := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S'   := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       payout ≤ burn * I / S ∧ (0 < dly → payout ≤ burn * xCap / pend) ∧ (dly = 0 → payout = burn * I / S) ∧
       I' = I - payout ∧ (burn < S → I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, _, _,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _, _, _, hRef⟩ :=
    TypedInsuranceSpecs.compiled_insWithdraw_refines_insPoolStep hSpLo hSpHi hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hP,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hO hL hM hY hC => ?_⟩
  obtain ⟨pw, _, _, _, _, _, ⟨hLive, hZero, hCap⟩, _, hI', _, _, _, _, _, hMono⟩ := hRef hO hL hM hY hC
  exact ⟨pw.toNat, hLive, hCap, hZero, hI', fun hLt => (hMono hLt).2⟩
theorem compiled_withdraw_enforces_timer {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (TypedInsuranceSpecs.inAccMem pool (88 + InsPoolOff.size.toNat) →
        TypedInsuranceSpecs.inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧
        (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat) :=
  TypedInsuranceSpecs.compiled_withdraw_timer_gate hSpLo hSpHi hK h
theorem bankruptcy_loss_absorbed_during_timer
    {t delay t' unlock pending burn totSh I₀ I₁ Ic : Nat}
    (hUnlock : unlock = t + delay) (hGate : 0 < burn ∧ burn ≤ pending ∧ unlock ≤ t')
    (hLive : pending + DEAD_INS_SHARES.toNat ≤ totSh) (hLoss : I₁ ≤ I₀) (hNow : Ic ≤ I₁) :
    t + delay ≤ t' ∧ insWithdrawPayoutNat burn Ic totSh ≤ burn * I₁ / totSh ∧
    insWithdrawPayoutNat burn I₁ totSh ≤ insWithdrawPayoutNat burn I₀ totSh ∧
    insWithdrawPayoutNat burn I₁ totSh * totSh + burn * (I₀ - I₁) <
      (insWithdrawPayoutNat burn I₀ totSh + 1) * totSh ∧
    (Ic - insWithdrawPayoutNat burn Ic totSh) * totSh ≥ Ic * (totSh - burn) := by
  obtain ⟨hPos, hLe, hT⟩ := hGate
  have hTot : 0 < totSh := Nat.lt_of_lt_of_le (by decide : 0 < DEAD_INS_SHARES.toNat) (by omega)
  refine ⟨by omega, ?_, ?_, ?_, staying_lp_cash_per_share_non_decreasing burn Ic totSh (by omega) hTot⟩
  all_goals simp only [insWithdrawPayoutNat, Nat.pos_iff_ne_zero.mp hTot, ↓reduceIte]
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left burn hNow)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left burn hLoss)
  · have h1 : burn * I₁ / totSh * totSh ≤ burn * I₁ := Nat.div_mul_le_self _ _
    have h2 : burn * I₀ < (burn * I₀ / totSh + 1) * totSh := (Nat.div_lt_iff_lt_mul hTot).mp (Nat.lt_succ_self _)
    have h3 : burn * I₀ = burn * I₁ + burn * (I₀ - I₁) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hLoss]
    omega
local notation "D_PNL" => (POS_SCALE.toNat * K_SCALE.toNat)
theorem noSatLoss_of_maxRaw_and_priceDrift {rawB dK : Nat}
    (hRaw : rawB ≤ MAX_RAW.toNat) (hDrift : dK ≤ 18_446_744_073_709) :
    rawB * dK ≤ (UInt64.size - 1) * D_PNL :=
  Nat.le_trans (Nat.mul_le_mul hRaw hDrift) (by decide)
theorem noSatLoss_maxRaw_priceDrift_iff {dK : Nat} :
    (∀ rawB ≤ MAX_RAW.toNat, rawB * dK ≤ (UInt64.size - 1) * D_PNL) ↔
      dK ≤ 18_446_744_073_709 := by
  refine ⟨fun h => ?_, fun hDrift _ hRaw => noSatLoss_of_maxRaw_and_priceDrift hRaw hDrift⟩
  have hCap := h MAX_RAW.toNat (Nat.le_refl _)
  rw [Nat.mul_comm] at hCap
  exact (Nat.le_div_iff_mul_le (by decide : 0 < MAX_RAW.toNat)).mpr hCap
theorem noSatLoss_adl_oiDrift_iff {oi dK : Nat} :
    (∀ rawB ≤ 1_000 * oi, rawB * dK ≤ (UInt64.size - 1) * D_PNL) ↔
      oi * dK ≤ 184_467_440_737_095_516_150_000_000 := by
  change _ ↔ oi * dK ≤ ((UInt64.size - 1) * D_PNL) / 1_000
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (1_000 : Nat))]
  exact ⟨fun h => by simpa only [Nat.mul_assoc, Nat.mul_comm _ 1_000] using h (1_000 * oi) (Nat.le_refl _),
    fun h rawB hRaw => Nat.le_trans (Nat.mul_le_mul_right _ hRaw)
      (by simpa only [Nat.mul_assoc, Nat.mul_comm _ 1_000] using h)⟩
theorem noSatLoss_concrete_bounds {oi markPrice : Nat} {rawB dK loss : UInt64} {s t : SvmState}
    (hNotional : ceilDivN (oi * markPrice) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat)
    (hBounds : (rawB.toNat ≤ MAX_RAW.toNat ∧ dK.toNat ≤ 18_446_744_073_709) ∨
      (rawB.toNat ≤ 1_000 * oi ∧ dK.toNat * 10_000 ≤ markPrice * K_SCALE.toNat * 1_844))
    (sp : StackRoom s 8) (run : mulDiv64CeilSat rawB dK (POS_SCALE * K_SCALE) s = .ok loss t) :
    loss.toNat = ceilDivN (rawB.toNat * dK.toNat) D_PNL ∧ loss < 0xFFFFFFFFFFFFFFFF := by
  have hProduct : rawB.toNat * dK.toNat ≤ (UInt64.size - 2) * D_PNL := by
    rcases hBounds with ⟨hRaw, hAbs⟩ | ⟨hRaw, hRel⟩
    · exact Nat.le_trans (Nat.mul_le_mul hRaw hAbs) (by decide)
    · apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 10_000)
      calc rawB.toNat * dK.toNat * 10_000
          ≤ (1_000 * oi) * (markPrice * K_SCALE.toNat * 1_844) :=
            Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc _ _ _)) (Nat.mul_le_mul hRaw hRel)
        _ = (oi * markPrice) * (1_000 * K_SCALE.toNat * 1_844) := by ac_rfl
        _ ≤ (MAX_MKT_NOTIONAL.toNat * POS_SCALE.toNat) * (1_000 * K_SCALE.toNat * 1_844) :=
            Nat.mul_le_mul_right _ (Nat.le_trans (le_ceilDivN_mul (by decide : 0 < POS_SCALE.toNat))
              (Nat.mul_le_mul_right _ hNotional))
        _ ≤ (UInt64.size - 2) * D_PNL * 10_000 := by decide
  have hBelow : ceilDivN (rawB.toNat * dK.toNat) D_PNL < UInt64.size - 1 :=
    Nat.lt_of_le_of_lt (ceilDivN_le_of_le_mul (by decide) hProduct) (by decide)
  have hL := (mulDiv64CeilSat_spec (by decide) sp run).1.trans (Nat.min_eq_right (Nat.le_of_lt hBelow))
  exact ⟨hL, UInt64.lt_iff_toNat_lt.mpr (hL.symm ▸ hBelow)⟩
end Percolator.Verify.TypedInsSlippageAndNoSat
