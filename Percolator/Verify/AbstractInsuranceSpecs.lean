import LeanSVM.Verify.CheckedDispatch
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractKernelSpecsCtx
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
/-- Only a live market of the same generation contributes cash. A failed header test
returns zero without evaluating any market field. -/
theorem marketCash_run (s : SvmState) (eligible : Bool) (m p off : Ptr) :
    marketCash eligible m p off s = .ok
      (if eligible && s.readU32 (m + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (m + MktOff.marketId) == s.readU64 (p + InsPoolOff.marketId)
        then s.readU64 (m + off) else 0) s := by
  cases eligible
  · rfl
  simp only [marketCash, Bool.true_and, ↓reduceIte, Bind.bind, SolanaM.bind,
    loadU32, rawLoadU32, loadU64, rawLoadU64]
  split
  all_goals rfl

private theorem peel_marketCash {α : Type} {eligible : Bool} {m p off : Ptr} {f : UInt64 → SolanaM α}
    {s t : SvmState} {r : α} (h : (marketCash eligible m p off >>= f) s = .ok r t) :
    f (if eligible && s.readU32 (m + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (m + MktOff.marketId) == s.readU64 (p + InsPoolOff.marketId)
        then s.readU64 (m + off) else 0) s = .ok r t := by
  rw [CheckedDispatch.bind_ok (marketCash_run ..)] at h
  exact h

open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxCpiFrameAuto (CfgEq)
open TypedModuleMathAndIns
private theorem satAdd64_toNat (a b : UInt64) :
    (InsuranceModule.satAdd64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hb := b.toNat_lt
  have hsub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
  unfold InsuranceModule.satAdd64
  split
  · rename_i h
    have hgt : a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat := UInt64.lt_iff_toNat_lt.mp h
    omega
  · rename_i h
    have hle : a.toNat ≤ (0xFFFFFFFFFFFFFFFF - b).toNat := Nat.not_lt.mp fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
    have hadd : (a + b).toNat = a.toNat + b.toNat := u64_add_toNat_noWrap (by omega)
    omega

private theorem u64_gt_max_sub_iff (a b : UInt64) :
    (a > 0xFFFFFFFFFFFFFFFF - b) ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hb := b.toNat_lt
  have hsub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hsub]
  omega

private theorem u64_shr1_toNat (a : UInt64) : (a >>> 1).toNat = a.toNat / 2 := by
  rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]

private theorem halfDen_toNat (a b : UInt64) :
    ((a >>> 1) + (b >>> 1) + ((a &&& 1) ||| (b &&& 1))).toNat = (a.toNat + b.toNat + 1) / 2 := by
  have haLt := a.toNat_lt
  have hbLt := b.toNat_lt
  have hA := u64_shr1_toNat a
  have hB := u64_shr1_toNat b
  have hL : ((a &&& 1) ||| (b &&& 1)).toNat = if a.toNat % 2 = 0 ∧ b.toNat % 2 = 0 then 0 else 1 := by
    have ha : (a &&& 1).toNat = a.toNat % 2 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hb : (b &&& 1).toNat = b.toNat % 2 := by
      rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]
    rw [UInt64.toNat_or, ha, hb]
    have hma : a.toNat % 2 = 0 ∨ a.toNat % 2 = 1 := Nat.mod_two_eq_zero_or_one a.toNat
    have hmb : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 := Nat.mod_two_eq_zero_or_one b.toNat
    rcases hma with h1 | h1
    all_goals rcases hmb with h2 | h2
    all_goals simp [h1, h2]
  have h1 : ((a >>> 1) + (b >>> 1)).toNat = a.toNat / 2 + b.toNat / 2 := by
    have hlt1 : (a >>> 1).toNat + (b >>> 1).toNat < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap hlt1, hA, hB]
  have hlt2 : ((a >>> 1) + (b >>> 1)).toNat + ((a &&& 1) ||| (b &&& 1)).toNat < 2 ^ 64 := by
    rw [h1, hL]
    split
    all_goals omega
  rw [u64_add_toNat_noWrap hlt2, h1, hL]
  split
  all_goals omega

private theorem half_mulDiv_le (amt tot nav : Nat) (hNav : 0 < nav) :
    ((amt / 2) * tot) / ((nav + 1) / 2) ≤ (amt * tot) / nav := by
  refine (Nat.le_div_iff_mul_le hNav).mpr ?_
  calc (((amt / 2) * tot) / ((nav + 1) / 2)) * nav
      ≤ (((amt / 2) * tot) / ((nav + 1) / 2)) * (2 * ((nav + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * ((((amt / 2) * tot) / ((nav + 1) / 2)) * ((nav + 1) / 2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    _ ≤ 2 * ((amt / 2) * tot) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
    _ = (2 * (amt / 2)) * tot := (Nat.mul_assoc 2 (amt / 2) tot).symm
    _ ≤ amt * tot := Nat.mul_le_mul_right tot (by omega)

private theorem depositNavOfRun {β : Type} {kind : UInt8} {mData : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState}
    (h : (depositNav kind mData >>= f) s = .ok r t) :
    ∃ nav : UInt64,
      (kind = 0 →
        let ins := s.readU64 (mData + MktOff.insurance)
        let fronted := s.readU64 (mData + MktOff.insFronted)
        let maxFrontBps := s.readU16 (mData + MktOff.maxFrontBps)
        nav = InsuranceModule.satAdd64 ins fronted ∧
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (kind ≠ 0 → nav = s.readU64 (mData + MktOff.buffer)) ∧
      f nav s = .ok r t := by
  unfold depositNav at h
  by_cases hk : kind == 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨nav, u, hNav, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s1, hLoad1, hNav⟩ := (bind_ok_iff ..).mp hNav
    obtain ⟨rfl, hs1⟩ := (loadU64_ok_iff ..).mp hLoad1
    rw [hs1] at hNav
    obtain ⟨_, s2, hLoad2, hNav⟩ := (bind_ok_iff ..).mp hNav
    obtain ⟨rfl, hs2⟩ := (loadU64_ok_iff ..).mp hLoad2
    rw [hs2] at hNav
    obtain ⟨_, s3, hLoad3, hNav⟩ := (bind_ok_iff ..).mp hNav
    obtain ⟨rfl, hs3⟩ := (loadU16_ok_iff ..).mp hLoad3
    rw [hs3] at hNav
    obtain ⟨maxF, s4, hMd, hNav⟩ := (bind_ok_iff ..).mp hNav
    obtain ⟨_, hMaxF, hs4⟩ := (Math.mulDiv64_ok_iff ..).mp hMd
    rw [hs4] at hNav
    obtain ⟨⟨⟩, s5, hReq, hNav⟩ := (bind_ok_iff ..).mp hNav
    obtain ⟨hLe, hs5⟩ := (require_ok_iff ..).mp hReq
    rw [hs5] at hNav
    obtain ⟨rfl, hu⟩ := SvmStep.ok.inj hNav
    rw [← hu] at h
    have e := Nat.mul_le_mul_right 10_000 (UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe))
    rw [hMaxF] at e
    have hSatLe : (InsuranceModule.satAdd64 (s.readU64 (mData + MktOff.insurance))
        (s.readU64 (mData + MktOff.insFronted))).toNat ≤
        (s.readU64 (mData + MktOff.insurance)).toNat + (s.readU64 (mData + MktOff.insFronted)).toNat := by
      rw [satAdd64_toNat]
      exact Nat.min_le_left _ _
    have hCap := Nat.le_trans e (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right _ hSatLe))
    exact ⟨_, fun _ => ⟨rfl, hCap⟩, fun hne => absurd (beq_iff_eq.mp hk) hne, h⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s1, hLoad, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, hs1⟩ := (loadU64_ok_iff ..).mp hLoad
    rw [hs1] at h
    exact ⟨_, fun h0 => absurd (beq_iff_eq.mpr h0) hk, fun _ => rfl, h⟩
set_option hygiene false in
scoped macro "depositGate% " rest:term : term =>
  `(insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% srcTok, poolChecks%
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧ $rest)
private theorem depositRoom {before after : SvmState} (h : StackRoom before 617)
    (e : after.stackSp.toNat = before.stackSp.toNat - 56) : StackRoom after 561 := by
  obtain ⟨lo, hi⟩ := h
  exact ⟨by omega, by omega⟩
open LeanSVM.Math in
private theorem mintOfRun {st s' : SvmState} {kind : UInt8} {mData : Ptr} {amount totSh nav : UInt64}
    {afterMint : UInt64 × UInt64 → SolanaM Unit}
    (hNavEq : kind = 0 → nav = InsuranceModule.satAdd64 (st.readU64 (mData + MktOff.insurance))
      (st.readU64 (mData + MktOff.insFronted)))
    (hBufEq : kind ≠ 0 → nav = st.readU64 (mData + MktOff.buffer))
    (h : (if totSh == 0 then do
      SolanaM.require (amount > DEAD_INS_SHARES) PErr.invalidParams
      let n ← checkedAdd64 nav amount
      pure (amount - DEAD_INS_SHARES, n) >>= afterMint
    else do
      SolanaM.require (nav > 0) IErr.poolWipedOut
      let m ← depositMintShares kind mData amount totSh nav
      SolanaM.require (m > 0) PErr.invalidParams
      let n ← checkedAdd64 totSh m
      pure (m, n) >>= afterMint) st = .ok () s') :
    let trueNav := if kind = 0 then (st.readU64 (mData + MktOff.insurance)).toNat +
        (st.readU64 (mData + MktOff.insFronted)).toNat
      else (st.readU64 (mData + MktOff.buffer)).toNat
    ∃ (minted newTotal : UInt64),
        DepositPricing amount.toNat totSh.toNat trueNav minted.toNat newTotal.toNat ∧
        totSh.toNat ≤ newTotal.toNat ∧
        afterMint (minted, newTotal) st = .ok () s' := by
  by_cases ht : totSh == 0
  · simp only [ht, ↓reduceIte] at h
    obtain ⟨⟨⟩, s1, hReq, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hAmt, hs1⟩ := (require_ok_iff ..).mp hReq
    rw [hs1] at h1
    obtain ⟨nTot, s2, hAdd, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨hNoOv, rfl, _, hs2⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    rw [hs2] at h2
    have ha := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmt)
    have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
    have hn := u64_add_toNat_noWrap hNoOv
    have hTrueEq : nav.toNat = (if kind = 0 then (st.readU64 (mData + MktOff.insurance)).toNat +
        (st.readU64 (mData + MktOff.insFronted)).toNat else (st.readU64 (mData + MktOff.buffer)).toNat) := by
      split
      · rename_i hk
        rw [hNavEq hk, satAdd64_toNat] at hNoOv ⊢
        have : DEAD_INS_SHARES.toNat = 1_000 := rfl
        omega
      · rename_i hk
        rw [hBufEq hk]
    exact ⟨_, _, Or.inl ⟨congrArg UInt64.toNat (beq_iff_eq.mp ht), ha, hm, hTrueEq ▸ hn, by omega⟩,
      beq_iff_eq.mp ht ▸ Nat.zero_le _, h2⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨⟩, s0, hReqN, h1⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hNavP, hs0⟩ := (require_ok_iff ..).mp hReqN
    rw [hs0] at h1
    obtain ⟨m, s1, hMint, h2⟩ := (bind_ok_iff ..).mp h1
    obtain ⟨⟨⟩, s2, hReqM, h3⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨hMPos, hs2⟩ := (require_ok_iff ..).mp hReqM
    rw [hs2] at h3
    obtain ⟨nTot, s3, hAdd, h4⟩ := (bind_ok_iff ..).mp h3
    obtain ⟨hNoOv, rfl, _, hs3⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    rw [hs3] at h4
    have hTotPos : 0 < totSh.toNat := Nat.pos_of_ne_zero fun hz => ht (beq_iff_eq.mpr (UInt64.toNat_inj.mp hz))
    have hMP : 0 < m.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hMPos)
    have hNT : (totSh + m).toNat = totSh.toNat + m.toNat := u64_add_toNat_noWrap hNoOv
    unfold depositMintShares at hMint
    by_cases hk : kind = 0
    · simp only [beq_iff_eq.mpr hk, ↓reduceIte] at hMint
      obtain ⟨_, u1, hL1, hMint1⟩ := (bind_ok_iff ..).mp hMint
      obtain ⟨rfl, hu1⟩ := (loadU64_ok_iff ..).mp hL1
      rw [hu1] at hMint1
      obtain ⟨_, u2, hL2, hMint2⟩ := (bind_ok_iff ..).mp hMint1
      obtain ⟨rfl, hu2⟩ := (loadU64_ok_iff ..).mp hL2
      rw [hu2] at hMint2
      by_cases hov : st.readU64 (mData + MktOff.insurance) > 0xFFFFFFFFFFFFFFFF - st.readU64 (mData + MktOff.insFronted)
      · simp only [hov, ↓reduceIte] at hMint2
        obtain ⟨_, hMEq, hs1⟩ := (Math.mulDiv64_ok_iff ..).mp hMint2
        rw [hs1] at h4
        have hGe : 2 ^ 64 ≤ (st.readU64 (mData + MktOff.insurance)).toNat +
            (st.readU64 (mData + MktOff.insFronted)).toNat := (u64_gt_max_sub_iff _ _).mp hov
        rw [u64_shr1_toNat, halfDen_toNat] at hMEq
        have hNotLt : ¬ ((st.readU64 (mData + MktOff.insurance)).toNat +
            (st.readU64 (mData + MktOff.insFronted)).toNat < 2 ^ 64) := by omega
        refine ⟨m, totSh + m, ?_, hNT.symm ▸ Nat.le_add_right _ _, h4⟩
        rw [ite_eq_left hk]
        exact Or.inr ⟨hTotPos, by omega, hMP, (ite_eq_right hNotLt).symm ▸ hMEq,
          hMEq ▸ half_mulDiv_le _ _ _ (by omega), hNT⟩
      · simp only [hov, ↓reduceIte] at hMint2
        obtain ⟨_, hMEq, hs1⟩ := (Math.mulDiv64_ok_iff ..).mp hMint2
        rw [hs1] at h4
        have hLt : (st.readU64 (mData + MktOff.insurance)).toNat +
            (st.readU64 (mData + MktOff.insFronted)).toNat < 2 ^ 64 :=
          Nat.lt_of_not_ge fun hge => hov ((u64_gt_max_sub_iff _ _).mpr hge)
        have hNavVal : nav.toNat = (st.readU64 (mData + MktOff.insurance)).toNat +
            (st.readU64 (mData + MktOff.insFronted)).toNat := by
          rw [hNavEq hk, satAdd64_toNat]
          omega
        rw [hNavVal] at hMEq
        have hPos : 0 < (st.readU64 (mData + MktOff.insurance)).toNat +
            (st.readU64 (mData + MktOff.insFronted)).toNat :=
          hNavVal ▸ UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavP)
        refine ⟨m, totSh + m, ?_, hNT.symm ▸ Nat.le_add_right _ _, h4⟩
        rw [ite_eq_left hk]
        exact Or.inr ⟨hTotPos, hPos, hMP, (ite_eq_left hLt).symm ▸ hMEq, Nat.le_of_eq hMEq, hNT⟩
    · simp only [beq_iff_eq, hk, ↓reduceIte] at hMint
      obtain ⟨_, hMEq, hs1⟩ := (Math.mulDiv64_ok_iff ..).mp hMint
      rw [hs1] at h4
      have hNavVal : nav = st.readU64 (mData + MktOff.buffer) := hBufEq hk
      rw [hNavVal] at hMEq
      have hPos : 0 < (st.readU64 (mData + MktOff.buffer)).toNat :=
        hNavVal ▸ UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavP)
      have hLt : (st.readU64 (mData + MktOff.buffer)).toNat < 2 ^ 64 := (st.readU64 _).toNat_lt
      refine ⟨m, totSh + m, ?_, hNT.symm ▸ Nat.le_add_right _ _, h4⟩
      rw [ite_eq_right hk]
      exact Or.inr ⟨hTotPos, hPos, hMP, (ite_eq_left hLt).symm ▸ hMEq, Nat.le_of_eq hMEq, hNT⟩
theorem Kit.depositK_run {k : UInt8} {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDepositK k input s = .ok () s') :
    depositGate%
      (k = 0 →
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        let nav := if k = 0 then (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
          else (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat
        ∃ minted newTotSh : UInt64,
          DepositPricing (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
            nav minted.toNat newTotSh.toNat ∧
          (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
      (∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) ∧
      (672 < s.stackSp.toNat →
        InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] →
        credit.contract (accKey s percProg) s.cpiHandler (poolDepositOp k) (poolCashOff k) →
        ∃ minted newTotSh : UInt64,
          let amount := s.readU64 (ix.ptr + 1)
          let nav := if k = 0 then (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
              (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
            else (s.readU64 (mkt.dataPtr + MktOff.buffer)).toNat
          credit.allowed (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + poolCashOff k) =
            credit.update (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
            s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
            s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
          (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat =
            recInitShares s receipt.dataPtr + minted.toNat ∧
          s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
            (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
             else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
               (recInitShares s receipt.dataPtr + minted.toNat)) ∧
          DepositPricing amount.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
            nav minted.toNat newTotSh.toNat ∧
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotSh.toNat) := by
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  obtain ⟨nav, hNav0, hNavNe, h⟩ := depositNavOfRun h
  svm_symexec h
  generalize mintTail : (fun x : UInt64 × UInt64 => (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at h
  obtain ⟨minted, newTotSh, hMRes, hGrow, h⟩ :=
    mintOfRun (fun hk => (hNav0 hk).1) hNavNe h
  rw [← mintTail] at h
  svm_symexec h
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ := peel_receipt_init h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, hreq.2.elim (fun e => e ▸ Nat.le_refl _)
      (fun e => Nat.le_trans (by decide : 9 ≤ (17 : UInt64).toNat) (UInt64.le_iff_toNat_le.mp e)),
    hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16, hreq_18, hreq_20,
    fun _ _ hR0 => congrArg (SvmStep.ok · s) (bne_iff_ne.mpr (hSig hR0)),
    UInt64.lt_iff_toNat_lt.mp hreq_11, fun hk0 => (hNav0 hk0).2, fun _ => ?_, ?_, ?_⟩
  · exact ⟨minted, newTotSh, hMRes, fun hi => by
      have ge : ix.len ≥ 17 := UInt64.le_iff_toNat_le.mpr hi
      rw [ite_eq_left ge] at hreq_23
      exact UInt64.le_iff_toNat_le.mp hreq_23⟩
  · svm_symexec h using [InsuranceModule.getClockSlot, takeAllocation]
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
    exact deposit_cpi_trace (s' := sCpi) hCpi
  · intro hSpLo hL hLink hCore
    have hSpm : StackRoom sm 657 := hsm.room_after ⟨by omega, hSp.2⟩
    obtain ⟨vP, vR, marketSpan⟩ := hL.spans
    obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
    svm_symexec h using [ins_clock, peel_accs7_alloc]
    have d := hL.poolRecDisj
    have hS0 : sm₈.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
    have hR0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted := by svm_frame_close
    have hStart0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = sm.slot := by svm_frame_close
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
    have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    obtain ⟨lo8, hi8⟩ := depositRoom (after := sm₈) (before := sm₇)
      (hstack.room_after (need := 617) hSpm) hstackAlloc
    have ecp : CfgEq s sm₇ := by
      rw [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂]
      exact hcpm.trans hgetClockSlot
    obtain ⟨hL', e1, headers, market, wrt⟩ := hL.toLiquidityLayout.transport hMS8
      (hstackAlloc_1.privileges.trans ecp.privileges)
      (fun _ h => h) (fun _ h => Or.inr h) (by simp) (by simp)
    have mh := headers mkt (by simp)
    have hLink8 : sm₈.linkedCalleeProgs = [] := hstackAlloc_1.linked.trans (ecp.linked.trans hLink)
    obtain ⟨hNW2, hI, hFr, hSt, hP, hR⟩ := cpiDepositCore_ok (poolCashOff_fit k) lo8 hi8 hLink8
      hstackAlloc_3 (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17)
      ⟨hL', wrt.trans hL.mktCallerWritable⟩
      (e1 ▸ hstackAlloc_1.handler ▸ ecp.handler ▸ hCore) hCpi
    have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
    rw [← market.readU64 (off := poolCashOff k) marketSpan (poolCashOff_fit k)] at hNW2 hI
    have hS' := congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))
    have hR' (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) := ((logEq _).1).trans (hR roff ho)
    refine ⟨minted, newTotSh, hNW2, ((logEq _).1).trans hI,
      ((logEq _).1).trans (hFr.trans (market.readU64 marketSpan (by decide)).symm),
      ((logEq _).2).trans (hSt.trans (market.readU8 marketSpan (by decide)).symm),
      hS', ?_, ?_, ?_, hMRes, hGrow⟩
    · rw [hR' InsRecOff.shares (by decide), hR0, u64_add_toNat_noWrap hadd, hRsh]
      split
      all_goals rfl
    · rw [hR' InsRecOff.startSlot (by decide), hStart0, hF3.slotEq]
    · rw [hR' InsRecOff.minShares (by decide), stack_frame_readU64 (inAccMem_sub vR (by decide)) hstackAlloc_2, hsm₇,
        SvmState.readU64_writeU64_same, minShares_deposit_nat, u64_add_toNat_noWrap hadd, hRsh, hRmin]
      by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
      all_goals simp [recInitShares, hM0]
theorem Kit.exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock_cpi]
  · refine ⟨_, _, hframe, hstack, hgetClockSlot.trans (CfgEq.mulDiv64 hmulDiv),
      (cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans hgetClockSlot_1,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, CfgEq.refl _, rfl, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
local macro "commitExitPost% " u:ident s:ident rData:ident delay:ident burn:ident cap:ident : term =>
  `((SpanValid $rData InsRecOff.size → 0 < ($delay).toNat →
      ($u).readU64 ($rData + InsRecOff.pendingWithdrawShares) =
        ($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn ∧
      (($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn = 0 →
        ($u).readU64 ($rData + InsRecOff.withdrawRequestSlot) = 0 ∧
        ($u).readU64 ($rData + InsRecOff.withdrawUnlockSlot) = 0 ∧
        ($u).readU64 ($rData + InsRecOff.exitCapPayout) = 0) ∧
      (($s).readU64 ($rData + InsRecOff.pendingWithdrawShares) - $burn ≠ 0 →
        ($u).readU64 ($rData + InsRecOff.withdrawRequestSlot) =
          ($s).readU64 ($rData + InsRecOff.withdrawRequestSlot) ∧
        ($u).readU64 ($rData + InsRecOff.withdrawUnlockSlot) =
          ($s).readU64 ($rData + InsRecOff.withdrawUnlockSlot) ∧
        ($u).readU64 ($rData + InsRecOff.exitCapPayout) =
          ($s).readU64 ($rData + InsRecOff.exitCapPayout) - $cap)))
private theorem commitExitCore {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧ commitExitPost% u s rData delay burn cap ∧
      f () u = .ok r t := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · have ⟨cg, ct⟩ : CfgEq s s₄ ∧ s₄.cpiTrace = s.cpiTrace := by
      subst hs₄ hs₃ hs₂ hs₁
      exact ⟨CfgEq.refl _, rfl⟩
    exact ⟨_, by svm_frame_close, hstack, cg, ct, fun hv _ => ⟨by svm_frame_close,
      fun _ => ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩, fun h => absurd hc_1 h⟩, run⟩
  · have ⟨cg, ct⟩ : CfgEq s s₂ ∧ s₂.cpiTrace = s.cpiTrace := by
      subst hs₂ hs₁
      exact ⟨CfgEq.refl _, rfl⟩
    exact ⟨_, by svm_frame_close, hstack, cg, ct, fun hv _ => ⟨by svm_frame_close, fun h => absurd h hc_1,
      fun _ => ⟨by svm_frame_close, by svm_frame_close, by rw [hs₂, SvmState.readU64_writeU64_same,
        show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close]⟩⟩, run⟩
  · exact ⟨s, .refl _ _, .refl _ _, CfgEq.refl _, rfl,
      fun _ h => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr h) hc, run⟩
theorem Kit.commitExitFrame {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ commitExitPost% u s rData delay burn cap ∧ f () u = .ok r t :=
  let ⟨u, hf, hs, hc, _, hq, hn⟩ := commitExitCore run
  ⟨u, hf, hs, hc, hq, hn⟩
theorem Kit.withdrawCooldown {β : Type} {s t : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM β} {r : β}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok r t := by
  svm_symexec +split h using [ins_clock_cpi]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, hgetClockSlot_1,
      fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, CfgEq.refl _, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩
theorem Kit.withdrawPost {I S b p r I' S' r' : UInt64} {F F' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S.toNat)
    (hb : b.toNat ≤ r.toNat) (hr : r.toNat ≤ S.toNat) (hp : p.toNat ≤ b.toNat * I.toNat / S.toNat) (hI : I' = I - p)
    (hF : F' = F) (hS' : S' = S - b) (hres : res' = res) (hR : r' = r - b) (hW : W) :
    p.toNat ≤ I.toNat ∧ I'.toNat = I.toNat - p.toNat ∧ F' = F ∧ S'.toNat = S.toNat - b.toNat ∧ res' = res ∧
      r'.toNat = r.toNat - b.toNat ∧ W ∧ (b.toNat < S.toNat →
        (∀ m : Nat, InsPoolStep m (I.toNat, F, S.toNat, res) (I'.toNat, F', S'.toNat, res')) ∧
        I.toNat * S'.toNat ≤ I'.toNat * S.toNat ∧ (I.toNat + F) * S'.toNat ≤ (I'.toNat + F') * S.toNat) := by
  have ⟨hpI, h1, h2⟩ := withdraw_capped_preserves_both I.toNat F S.toNat b.toNat p.toNat hS (Nat.le_trans hb hr) hp
  subst hI hF hS' hres hR
  rw [u64_sub_toNat_noWrap hpI, u64_sub_toNat_noWrap (Nat.le_trans hb hr), u64_sub_toNat_noWrap hb]
  exact ⟨hpI, rfl, rfl, rfl, rfl, rfl, hW, fun hlt => ⟨fun _ => .withdraw _ _ _ _ _ _ hlt hp, h1, h2⟩⟩
theorem Kit.cappedPayout {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst c
  split
  all_goals svm_u64_arith
private theorem depositRun {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    (depositGate% (let amount := s.readU64 (ix.ptr + 1)
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat ∧
        (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
         let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
         let nav := ins.toNat + fronted.toNat
         ∃ minted newTotSh : UInt64,
           ((totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
             newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
           (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
             minted.toNat = (if nav < 2 ^ 64 then (amount.toNat * totSh.toNat) / nav
               else ((amount.toNat / 2) * totSh.toNat) / ((nav + 1) / 2)) ∧
             minted.toNat ≤ (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
           (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7)) ∧
    (672 < s.stackSp.toNat →
      (insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
        cursorChain% srcTok, poolChecks%
        accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → DepPostBody s s' pool receipt mkt ix)) ∧
      (∃ a : InsLiquidityAccounts, a.Parsed input s ∧
        (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
          a.DepositPost s s' ∧
          s'.readU8 (AccountView.dataPtr a.market + MktOff.status) =
            s.readU8 (AccountView.dataPtr a.market + MktOff.status)))) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt, hBnds,
    hPrice, hTr, hTail⟩ := depositK_run hSp (runOfPoolKind (g := handleDepositK) hK h)
  have hFr := hBnds rfl
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt,
    hFr, fun hTot => ?_, hTr⟩, fun hSpLo => ?_⟩
  · obtain ⟨minted, newTotSh, hDP, hMin⟩ := hPrice hTot
    simp only [ite_true] at hDP
    exact ⟨minted, newTotSh, hDP.imp (fun ⟨hz, hr⟩ => ⟨UInt64.toNat_inj.mp hz, hr⟩) id, hMin⟩
  · have depFacts : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] → CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler →
        DepPostBody s s' pool receipt mkt ix ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
      intro hL hLk hCore
      obtain ⟨minted, newTotSh, hNW2, hI, hFr, hSt, hS', hR', hStart, hMin, hMRes, _⟩ :=
        hTail hSpLo hL hLk hCore
      have hI' := (congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW2)
      rw [poolCashOff_zero] at hI'
      refine ⟨⟨minted, newTotSh, hAmt, hI', congrArg UInt64.toNat hFr,
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt, hS', hR', hStart, hMin, ?_⟩, hSt⟩
      simp only [ite_true, congrArg UInt64.toNat hFr, hS',
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt] at hMRes ⊢
      refine hMRes.imp (fun ⟨z, g, e, t, dd⟩ => ⟨z, g, e, t, dd, by omega⟩) fun ⟨sp, np, mp, e, hLe, t⟩ => ?_
      have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat (s.readU64 (ix.ptr + 1)).toNat
      have hComb' := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hLe _)) hComb
      have hCash' := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hLe _)) hCash
      rw [← t, Nat.add_right_comm, ← hI'] at hComb'
      rw [← t, ← hI'] at hCash'
      exact ⟨sp, np, mp, e, hLe, t, fun _ => t ▸ hI'.symm ▸ .deposit _ _ _ _ _ _ np hLe, hComb', hCash'⟩
    refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM,
      fun hL hLk hCore => (depFacts hL hLk hCore).1⟩,
      ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
        ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩⟩
    obtain ⟨⟨_, _, _, hI', hF', _, _, hR', _, _, hM⟩, hSt'⟩ := depFacts hL hLk hCore
    refine ⟨?_, hSt'⟩
    dsimp only [InsLiquidityAccounts.DepositPost]
    rcases hM with ⟨hz, _, hMEq, hNT, _, _⟩ | ⟨hPos, hNavPos, hMPos, hMEq, _, hNT, _⟩
    · simp only [insDepositMint65Nat, hz, ite_true, ← hMEq]
      exact ⟨by omega, hR', hNT, hI', hF'⟩
    · simp only [insDepositMint65Nat, Nat.ne_of_gt hPos, Nat.ne_of_gt hNavPos, ite_false, ← hMEq]
      exact ⟨hMPos, hR', hNT, hI', hF'⟩
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% ((depositRun hSp hK h).1) := (depositRun hSp hK h).1
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1
theorem depositSpec_of_run {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2
theorem compiled_deposit_minShares_and_latest_startSlot {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% srcTok,
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → ∃ minted : UInt64,
        let prior := recInitShares s (AccountView.dataPtr receipt)
        let oldMin := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat
        let newBal := prior + minted.toNat
        s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = newBal ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat =
          (if prior = 0 then newBal else min oldMin newBal) ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat ≤ newBal) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP, _, _, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, _, _, _, _, _, _, _, hRef⟩ :=
    compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP,
    hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, fun hLay hLk hCore => ?_⟩
  obtain ⟨minted, _, _, _, _, _, _, hRec, hStart, hMin, _⟩ := hRef hLay hLk hCore
  refine ⟨minted, hStart, hRec, hMin, hMin ▸ ?_⟩
  split
  all_goals omega
theorem Kit.withdrawLayoutAfterWrites {s t : SvmState}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) (hPv : t.callerSlotPrivileges = s.callerSlotPrivileges) :
    InsWithdrawLayoutOk t pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
      accKey t percProg = accKey s percProg ∧ WireAuto.CpiBufAuto.HdrEq s t mkt ∧
      AccMemUnchanged s t mkt.dataPtr MktOff.size ∧
      SplTokenSpecs.accCallerWritable t mkt = SplTokenSpecs.accCallerWritable s mkt :=
  let ⟨layout, key, hdr, market, wrt⟩ := hL.toLiquidityLayout.transport hF hPv
    ((List.Sublist.refl _).cons pool |>.cons_cons mkt |>.cons_cons dex |>.subset) (by simp_all) (by simp) (by simp)
  ⟨⟨layout, fun e => hL.poolNotCoreOwned ((hdr pool (by simp)).owner.symm.trans (e.trans key))⟩,
    key, hdr mkt (by simp), market, wrt⟩
abbrev Kit.PoolWithdrawalInvocation (s : SvmState) (percProg mkt pool : AccountView) (op : UInt8)
    (tag payout : UInt64) : Prop :=
  ∃ (sCpi : SvmState) (inv : CpiInvocation), isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧
    sCpi.mem inv.dataPtr = op ∧ memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
    decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr) (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
      some (poolSignerBytes tag (accKey s mkt) (s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots))
        (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (s.readU8 (pool.dataPtr + InsPoolOff.bump)))
theorem Kit.signedWithdrawal {s t u : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {accs7 payout : UInt64}
    (hLink : t.linkedCalleeProgs = [])
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) (hSp : 736 < t.stackSp.toNat)
    (hSp' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCp : t.cpiHandler = s.cpiHandler)
    (hPv : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (hA : CoreAccountTable t accs7 dex mkt pool destTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : cpiWithdrawInsurance percProg accs7 payout mkt.keyPtr (pool.dataPtr + InsPoolOff.cooldownSlots)
      (pool.dataPtr + InsPoolOff.withdrawDelaySlots) (t.readU8 (pool.dataPtr + InsPoolOff.bump))
      (poolWithdrawOp k) (poolTag k) t = .ok () u) :
    (SplTokenSpecs.accCallerWritable s mkt = true → debit.effects s t u pool receipt mkt (poolCashOff k) payout) ∧
    (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      u.readU64 (receipt.dataPtr + roff) = t.readU64 (receipt.dataPtr + roff)) ∧
    PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout := by
  unfold moduleWrites at hF
  obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  have hD5 := hL.poolRecDisj
  have e4 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) := by svm_frame_close
  have e5 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) := by svm_frame_close
  have e6 : t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
      s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by svm_frame_close
  obtain ⟨hL', hKc, hHm, hU, hWrt⟩ := withdrawLayoutAfterWrites hL hF hPv
  let cooldownPtr := AccountView.dataPtr pool + InsPoolOff.cooldownSlots
  let delayPtr := AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots
  have hCdMem : inAccMem cooldownPtr 8 := inAccMem_sub hvP (by decide)
  have hDelMem : inAccMem delayPtr 8 := inAccMem_sub hvP (by decide)
  unfold cpiWithdrawInsurance at h
  svm_symexec h 8
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2] at h
  subst ht₁
  replace h : (writeCoreCall buf percProg dex mkt pool destTok mint vaultPda tokProg (poolWithdrawOp k) payout >>=
      fun _ => writeInsPoolPdaSeedsD (buf + 560) mkt.keyPtr cooldownPtr delayPtr
        (t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag k) >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 (buf + 640) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp t buf) = .ok () u := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  obtain ⟨⟨⟩, prepared, hW, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, callState, hS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨sc, -, -, -, hLkC, sf, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) (inAccMem_sub (off := ABI.accKeyOffset) hL'.mktMem (by decide)) hCdMem
    ⟨Nat.le_trans (by svm_frame_arith) hDelMem.1, hDelMem.2⟩ hS
  have hUl := writeCoreCall_linked hW
  obtain ⟨effects, hRe, prog, len, opEq, amount, pre⟩ := marketCpiEffects hL'.toLiquidityLayout
    (fun a ha => by simpa [or_comm, or_left_comm, hL'.poolNotCoreOwned] using ha) (off := poolCashOff k)
    (poolCashOff_fit k) hbuf hSp hSp' (by decide) hW (sc (by svm_frame_arith) (by svm_frame_arith))
    (fun x hx => sf x (by svm_frame_arith))
    (hHm.owner.trans (hMktOwn.trans hKc.symm)) (hHm.dataLen ▸ hMktLen) (hKc ▸ hCp ▸ hCore) hLink
    (hLkC.trans hUl) (signedCall_of_checked h).run
  have hk3 : prepared.readU64 delayPtr = t.readU64 delayPtr := stack_frame_readU64 hDelMem pre
  refine ⟨fun wrt => ?_, hRe, callState, _, hKc ▸ prog, len, opEq, amount, rfl, ?_⟩
  · obtain ⟨hLe, hI, hFr, hSt, hPo, -⟩ := effects (hWrt.trans wrt)
    rw [← hU.readU64 hvM (poolCashOff_fit k)] at hLe hI
    rw [← hU.readU64 hvM (by decide)] at hFr
    rw [← hU.readU8 hvM (by decide)] at hSt
    exact ⟨hLe, hI, hFr, hSt, hPo, hRe⟩
  rw [← hHm.key, ← e4, ← e5, ← e6, ← hk3]
  simpa only [decodeCpiInvocation, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, cooldownPtr, delayPtr,
    show accKey t mkt = readPubkey t (mkt + ABI.accKeyOffset) from rfl] using sd pre
/-- The payout `handleWithdraw` asks Core for: the live pro-rata share of the pool cash, capped by the locked exit
    quote when a withdraw delay is configured. The Core CPI runs exactly when it is positive. This is the payout on
    a live market: `mkt` owned by Percolator, full size, market magic, and `marketId` equal to the pool's. For an
    invalid or reused market the handler forces the cash to zero (`InsuranceModule.lean:708-715`), so it pays `0`. -/
abbrev Kit.withdrawPayoutNat (s : SvmState) (pool receipt mkt : AccountView) (ix : LeanSVM.ByteSlice)
    (cashOff : UInt64) : Nat :=
  let burn := (s.readU64 (ix.ptr + 1)).toNat
  let live := mulDivNat burn (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
    (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
  if (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat = 0 then live
  else min live (mulDivNat burn (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat)
abbrev Kit.WithdrawConsumeBody (s s' : SvmState) (receipt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  let r := AccountView.dataPtr receipt
  let burn := s.readU64 (ix.ptr + 1)
  let pend := s.readU64 (r + InsRecOff.pendingWithdrawShares)
  let xCap := s.readU64 (r + InsRecOff.exitCapPayout)
  burn.toNat ≤ pend.toNat ∧ s'.readU64 (r + InsRecOff.pendingWithdrawShares) = pend - burn ∧
  (pend = burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = 0 ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = 0 ∧ s'.readU64 (r + InsRecOff.exitCapPayout) = 0) ∧
  (pend ≠ burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = s.readU64 (r + InsRecOff.withdrawRequestSlot) ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = s.readU64 (r + InsRecOff.withdrawUnlockSlot) ∧
    (s'.readU64 (r + InsRecOff.exitCapPayout)).toNat =
      xCap.toNat - MathSpecs.floorMulDiv burn.toNat xCap.toNat pend.toNat)
theorem compiled_deposit_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ AccountView.nextCursor owner s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ accKey s mkt = readPubkey s (pool.dataPtr + InsPoolOff.market) ∧
      s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (pool.dataPtr + InsPoolOff.marketId) = s.readU64 (mkt.dataPtr + MktOff.marketId) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  exact ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hreq_14, hreq_18, hreq_19⟩
/-! ### Issue #98 companion fixes (Items 5b, 6) -/
/-- Issue #98 Item 5b: `InsuranceModule.handleDeposit` requires `ix.len = 9 ∨ 17 ≤ ix.len.toNat`. -/
theorem insuranceModule_deposit_enforces_ix_len {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ (ix.len = 9 ∨ 17 ≤ ix.len.toNat) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  exact ⟨n, pool, ix, progId, hparse, hreq.2.elim Or.inl (fun h17 => Or.inr (UInt64.le_iff_toNat_le.mp h17))⟩
/-- Issue #98 Item 5b (rejection): `handleDepositK` rejects truncated `10 ≤ ix.len < 17` payloads. -/
theorem insuranceModule_depositK_rejects_truncated_minShares {kind : UInt8} {input : Ptr} {s : SvmState}
    {n : UInt64} {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hTrunc : 10 ≤ ix.len.toNat ∧ ix.len.toNat < 17) :
    InsuranceModule.handleDepositK kind input s = .err Err.invalidInstructionData s := by
  have hCond : (n >= 10 && (ix.len == 9 || ix.len >= 17)) = false := by
    simp [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
    omega
  unfold InsuranceModule.handleDepositK
  simp only [Bind.bind, SolanaM.bind, hp, SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
/-- Issue #98 Item 6: `InitPool` enforces `2_060_160 ≤ rentLamports` (`(128 + InsPoolOff.size) * 6_960`). -/
theorem insuranceModule_initPool_enforces_rent_floor_168 {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex mint perc sys : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s ∧
      2_060_160 ≤ (s.readU64 (ix.ptr + 10)).toNat ∧
      (128 + InsPoolOff.size.toNat) * 6_960 ≤ (s.readU64 (ix.ptr + 10)).toNat := by
  unfold InsuranceModule.handleInitPool at h
  svm_symexec h
  replace h := peel_optLoadU8 (peel_optLoad h)
  svm_symexec h
  exact ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq_8, UInt64.le_iff_toNat_le.mp hreq_8⟩

def CoreBufDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositBuffer MktOff.buffer

theorem cpiDepositBuffer_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreBufDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositBuffer s = .ok () s') :
    credit.effects s s s' pool receipt mkt MktOff.buffer amount :=
  cpiDepositCore_ok (by decide) hSpLo hSpHi hLink table hMktOwn hMktLen hLayout hCore h
/-- Kind-one deposits derive cash growth and share growth from the compiled handler. -/
theorem compiled_bufferDeposit_growth {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, _, _, _, _, _, _, _, _, _, _, _, _, hTail⟩ :=
    depositK_run ⟨by omega, hi⟩ (runOfPoolKind (g := handleDepositK) kind run)
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩
  obtain ⟨_, _, hNW, hI, _, _, hS', _, _, _, _, hGrow⟩ := hTail room hL hLk hCore
  exact ⟨(congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW), hS'.symm ▸ hGrow⟩
set_option hygiene false in
local macro "withdrawAccs% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok, $rest)
set_option hygiene false in
scoped macro "withdrawGate% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       (0 < withdrawPayoutNat s pool receipt mkt ix cashOff → SplTokenSpecs.accCallerWritable s mkt = true) →
       ∃ payout : UInt64, $rest))
/-- Exact account checks and field values read by `(withdrawQuery k).run` at entry state `s`. -/
structure Kit.WithdrawReadFacts (k : UInt8)
    (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) (a : WithdrawRead) : Prop where
  ne : accKey s pool ≠ accKey s receipt
  wPool : s.readU8 (pool + ABI.accIsWritableOffset) ≠ 0
  wRec : s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0
  auth : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0
  poolOwn : accOwner s pool = readPubkey s progId
  poolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset)
  poolMag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL
  coreEq : accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg)
  dexEq : accKey s dex = readPubkey s (AccountView.dataPtr pool + InsPoolOff.dex)
  mktEq : accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)
  mintEq : accKey s mint = readPubkey s (AccountView.dataPtr pool + InsPoolOff.quoteMint)
  recOwn : accOwner s receipt = readPubkey s progId
  recLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size
  recMag : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT
  recPool : readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool
  recOwner : readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner
  burnPos : 0 < a.burn
  curLe : a.curSh ≤ a.totSh
  burnLe : a.burn ≤ a.curSh
  totPos : 0 < a.totSh
  burnEq : a.burn = s.readU64 (ix.ptr + 1)
  minEq : a.minPayout = if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0
  curEq : a.curSh = s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  totEq : a.totSh = s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  cdEq : a.cd = s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)
  depEq : a.depSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)
  delayEq : a.delay = s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)
  pendEq : a.pendingSh = s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)
  reqSlotEq : a.oldReqSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot)
  unlockEq : a.unlockSlot = s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)
  capEq : a.exitCap = s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)
  oldMinEq : a.oldMin = s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)
  bumpEq : a.bump = s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)
  insEq : a.ins =
    if (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
      (if (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
            s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
        then s.readU64 (AccountView.dataPtr mkt + poolCashOff k) else 0)
    else 0
  wDexEq : a.wDex = (s.readU8 (dex + ABI.accIsWritableOffset) != 0)
  wMktEq : a.wMkt = (s.readU8 (mkt + ABI.accIsWritableOffset) != 0)
  wDestEq : a.wDest = (s.readU8 (destTok + ABI.accIsWritableOffset) != 0)
  wVaultEq : a.wVault = (s.readU8 (vaultPda + ABI.accIsWritableOffset) != 0)
  tokOkEq : a.tokOk = decide (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId)

/-- Exact post-clock plan properties extracted from `withdrawComputeEval`. -/
structure Kit.WithdrawPlanFacts (a : WithdrawRead) (slot capLimit livePayout : UInt64)
    (plan : WithdrawPlan) : Prop where
  cdOk : 0 < a.cd.toNat → a.depSlot.toNat + a.cd.toNat < 2 ^ 64 ∧ a.depSlot.toNat + a.cd.toNat ≤ slot.toNat
  capZero : a.delay = 0 → capLimit = 0xFFFFFFFFFFFFFFFF
  capPos : 0 < a.delay.toNat →
    0 < a.pendingSh.toNat ∧ a.burn.toNat ≤ a.pendingSh.toNat ∧ a.unlockSlot.toNat ≤ slot.toNat ∧
    capLimit.toNat = MathSpecs.floorMulDiv a.burn.toNat a.exitCap.toNat a.pendingSh.toNat
  totPos : 0 < a.totSh.toNat
  liveEq : livePayout.toNat = MathSpecs.floorMulDiv a.burn.toNat a.ins.toNat a.totSh.toNat
  planEq : plan = mkWithdrawPlan a capLimit livePayout
  minOk : a.minPayout ≤ plan.payout
  gatesOk : 0 < plan.payout →
    a.wDex = true ∧ a.wMkt = true ∧ a.wDest = true ∧ a.wVault = true ∧ a.tokOk = true

private theorem pubkeyEq_eval (p1 p2 : Ptr) (s : SvmState) :
    pubkeyEq p1 p2 s = .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
  (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩

/-- Fast read-only peel of `(withdrawQuery k).run` without invoking `svm_symexec` on `Query`. -/
theorem Kit.withdrawQueryRun_ok {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s s0 : SvmState} {a : WithdrawRead}
    (h : (withdrawQuery k).run ⟨fun i => match i with
      | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
      | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg,
      ix, progId⟩ s = .ok a s0) :
    s0 = s ∧ WithdrawReadFacts k pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ix progId s a := by
  have pkStep {α : Type} (p1 p2 : Ptr) (f : Bool → SolanaM α) :
      (pubkeyEq p1 p2 >>= f) s = f (decide (readPubkey s p1 = readPubkey s p2)) s :=
    CheckedDispatch.bind_ok (pubkeyEq_eval p1 p2 s)
  have wrStep {α : Type} (acc : AccountView) (f : Bool → SolanaM α) :
      (AccountView.isWritable acc >>= f) s = f (s.readU8 (acc + ABI.accIsWritableOffset) != 0) s := rfl
  have sgStep {α : Type} (acc : AccountView) (f : Bool → SolanaM α) :
      (AccountView.isSigner acc >>= f) s = f (s.readU8 (acc + ABI.accIsSignerOffset) != 0) s := rfl
  have dlStep {α : Type} (acc : AccountView) (f : UInt64 → SolanaM α) :
      (AccountView.dataLen acc >>= f) s = f (s.readU64 (acc + ABI.accDataLenOffset)) s := rfl
  have l64Step {α : Type} (p o : Ptr) (f : UInt64 → SolanaM α) :
      (loadU64 p o >>= f) s = f (s.readU64 (p + o)) s := rfl
  have l32Step {α : Type} (p o : Ptr) (f : UInt32 → SolanaM α) :
      (loadU32 p o >>= f) s = f (s.readU32 (p + o)) s := rfl
  have l8Step {α : Type} (p o : Ptr) (f : UInt8 → SolanaM α) :
      (loadU8 p o >>= f) s = f (s.readU8 (p + o)) s := rfl
  have qBind {α β : Type} (q : Query WithdrawPos 9 α) (f : α → Query WithdrawPos 9 β)
      (p : Query.Cursor WithdrawPos) : (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := rfl
  have qPure {α : Type} (x : α) (p : Query.Cursor WithdrawPos) :
      (Pure.pure x : Query WithdrawPos 9 α).run p = Pure.pure x := rfl
  dsimp only [withdrawQuery, queryIsTokenProg] at h
  simp only [qBind, qPure, Query.specialize, Query.check, Query.same,
    Query.writable, Query.signer, Query.size, Query.tag, Query.word, Query.byte, Query.arg, Query.ixLen, Query.argAt,
    Query.branch, Query.Key.ptr, checkInsPool, bind_assoc, pure_bind] at h
  rw [pkStep] at h
  obtain ⟨hNe, h⟩ := SvmPeel.bind_require_ok h
  rw [wrStep] at h
  obtain ⟨hWP, h⟩ := SvmPeel.bind_require_ok h
  rw [wrStep] at h
  obtain ⟨hWR, h⟩ := SvmPeel.bind_require_ok h
  rw [sgStep] at h
  obtain ⟨hAuth, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hPOwn, h⟩ := SvmPeel.bind_require_ok h
  rw [dlStep] at h
  obtain ⟨hPLen, h⟩ := SvmPeel.bind_require_ok h
  rw [l32Step] at h
  obtain ⟨hPMag, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hCore, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hDex, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hMkt, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hMint, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hROwn, h⟩ := SvmPeel.bind_require_ok h
  rw [dlStep] at h
  obtain ⟨hRLen, h⟩ := SvmPeel.bind_require_ok h
  rw [l32Step] at h
  obtain ⟨hRMag, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hRPool, h⟩ := SvmPeel.bind_require_ok h
  rw [pkStep] at h
  obtain ⟨hROwner, h⟩ := SvmPeel.bind_require_ok h
  rw [l64Step] at h
  have hMin : (if (ix.len == 17) = true then loadU64 ix.ptr 9 else pure 0) s =
      .ok (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) s := by
    cases ix.len == 17
    all_goals rfl
  rw [CheckedDispatch.bind_ok hMin] at h
  obtain ⟨hBPos, h⟩ := SvmPeel.bind_require_ok h
  rw [l64Step, l64Step] at h
  obtain ⟨hCLe, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hBLe, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨hTPos, h⟩ := SvmPeel.bind_require_ok h
  rw [l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l64Step, l8Step, pkStep, dlStep] at h
  have hInsEval :
      (if (decide (readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr percProg)) &&
          decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true then
        (do
          let t ← loadU32 (AccountView.dataPtr mkt) MktOff.magic
          let id1 ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
          let id2 ← loadU64 (AccountView.dataPtr pool) InsPoolOff.marketId
          if (t == MAGIC_MARKET && id1 == id2) = true then loadU64 (AccountView.dataPtr mkt) (poolCashOff k)
          else pure 0)
      else pure 0) s =
      .ok (if (decide (accOwner s mkt = accKey s percProg) &&
          decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) then
        (if (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
            s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
              s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
          then s.readU64 (AccountView.dataPtr mkt + poolCashOff k) else 0)
      else 0) s := by
    by_cases hc1 : (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true
    · change (if (decide (accOwner s mkt = accKey s percProg) &&
          decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true then _ else _ : SolanaM UInt64) s = _
      rw [ite_eq_left hc1, ite_eq_left hc1, l32Step, l64Step, l64Step]
      by_cases hc2 : (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
            s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) = true
      · rw [ite_eq_left hc2, ite_eq_left hc2]
        rfl
      · rw [ite_eq_right hc2, ite_eq_right hc2]
        rfl
    · change (if (decide (accOwner s mkt = accKey s percProg) &&
          decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true then _ else _ : SolanaM UInt64) s = _
      rw [ite_eq_right hc1, ite_eq_right hc1]
      rfl
  rw [CheckedDispatch.bind_ok hInsEval] at h
  rw [wrStep, wrStep, wrStep, wrStep] at h
  rw [CheckedDispatch.bind_ok
    ((Token2022Specs.keyIsSplToken_spec (AccountView.keyPtr tokProg) _ s s).mpr ⟨rfl, rfl⟩)] at h
  rw [CheckedDispatch.bind_ok
    ((Token2022Specs.keyIsToken2022_spec (AccountView.keyPtr tokProg) _ s s).mpr ⟨rfl, rfl⟩)] at h
  obtain ⟨ha, hs0⟩ := SvmStep.ok.inj h
  subst ha
  have hNe' : accKey s pool ≠ accKey s receipt := fun heq =>
    Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans hNe)
  refine ⟨hs0.symm, ⟨hNe', bne_iff_ne.mp hWP, bne_iff_ne.mp hWR, bne_iff_ne.mp hAuth,
    of_decide_eq_true hPOwn, of_decide_eq_true hPLen, beq_iff_eq.mp hPMag,
    of_decide_eq_true hCore, of_decide_eq_true hDex, of_decide_eq_true hMkt, of_decide_eq_true hMint,
    of_decide_eq_true hROwn, beq_iff_eq.mp hRLen, beq_iff_eq.mp hRMag,
    of_decide_eq_true hRPool, of_decide_eq_true hROwner,
    of_decide_eq_true hBPos, of_decide_eq_true hCLe, of_decide_eq_true hBLe, of_decide_eq_true hTPos,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (Bool.decide_or _ _).symm⟩⟩

/-- Pure extraction of cooldown, queue cap, live pro-rata payout, `minPayout`, and CPI gates. -/
theorem Kit.withdrawComputeEval_ok {a : WithdrawRead} {slot : UInt64} {plan : WithdrawPlan}
    (h : withdrawComputeEval a slot = .ok plan) :
    ∃ capLimit livePayout : UInt64, WithdrawPlanFacts a slot capLimit livePayout plan := by
  unfold withdrawComputeEval at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hcd : withdrawCheckCdEval a slot with
  | error => simp [hcd] at h
  | ok _ =>
    rw [hcd] at h
    dsimp only at h
    cases hcap : withdrawCapEval a slot with
    | error => simp [hcap] at h
    | ok capLimit =>
      rw [hcap] at h
      dsimp only at h
      cases hlive : (Query.Scalar.mulDiv a.burn a.ins a.totSh).eval with
      | error => simp [hlive] at h
      | ok livePayout =>
        rw [hlive] at h
        dsimp only at h
        cases hgates : withdrawGatesEval a (mkWithdrawPlan a capLimit livePayout).payout with
        | error => simp [hgates] at h
        | ok _ =>
          rw [hgates] at h
          dsimp only at h
          have hPlan : plan = mkWithdrawPlan a capLimit livePayout := (Except.ok.inj h).symm
          have hCdOk : 0 < a.cd.toNat →
              a.depSlot.toNat + a.cd.toNat < 2 ^ 64 ∧ a.depSlot.toNat + a.cd.toNat ≤ slot.toNat := by
            intro hpos
            have hgt : a.cd > 0 := (UInt64.lt_iff_toNat_lt (a := 0)).mpr hpos
            unfold withdrawCheckCdEval Query.Scalar.add at hcd
            by_cases hnw : a.depSlot.toNat + a.cd.toNat < 2 ^ 64
            · by_cases hge : slot ≥ a.depSlot + a.cd
              · have hle := UInt64.le_iff_toNat_le.mp hge
                rw [u64_add_toNat_noWrap hnw] at hle
                exact ⟨hnw, hle⟩
              · simp [hgt, hnw, hge, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcd
            · simp [hgt, hnw, Bind.bind, Except.bind] at hcd
          have hCapZero : a.delay = 0 → capLimit = 0xFFFFFFFFFFFFFFFF := by
            intro h0
            unfold withdrawCapEval at hcap
            rw [h0] at hcap
            simp only [show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte, Pure.pure, Except.pure,
              Except.ok.injEq] at hcap
            exact hcap.symm
          have hCapPos : 0 < a.delay.toNat →
              0 < a.pendingSh.toNat ∧ a.burn.toNat ≤ a.pendingSh.toNat ∧ a.unlockSlot.toNat ≤ slot.toNat ∧
              capLimit.toNat = MathSpecs.floorMulDiv a.burn.toNat a.exitCap.toNat a.pendingSh.toNat := by
            intro hd
            have hgt : a.delay > 0 := (UInt64.lt_iff_toNat_lt (a := 0)).mpr hd
            unfold withdrawCapEval Query.Scalar.mulDiv at hcap
            simp only [hgt, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcap
            by_cases hp : a.pendingSh > 0
            · by_cases hb : a.burn ≤ a.pendingSh
              · by_cases hu : slot ≥ a.unlockSlot
                · simp only [hp, hb, hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcap
                  split at hcap
                  · rename_i hmd
                    have hEq := Except.ok.inj hcap
                    rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmd.2]
                    exact ⟨UInt64.lt_iff_toNat_lt.mp hp, UInt64.le_iff_toNat_le.mp hb,
                      UInt64.le_iff_toNat_le.mp hu, rfl⟩
                  · cases hcap
                · simp [hp, hb, hu] at hcap
              · simp [hp, hb] at hcap
            · simp [hp] at hcap
          have hLive : 0 < a.totSh.toNat ∧
              livePayout.toNat = MathSpecs.floorMulDiv a.burn.toNat a.ins.toNat a.totSh.toNat := by
            dsimp only [Query.Scalar.mulDiv] at hlive
            split at hlive
            · rename_i hmd
              have hEq := Except.ok.inj hlive
              rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmd.2]
              exact ⟨Nat.pos_of_ne_zero fun hz => hmd.1 (UInt64.toNat_inj.mp hz), rfl⟩
            · cases hlive
          have hGates : a.minPayout ≤ plan.payout ∧ (0 < plan.payout →
              a.wDex = true ∧ a.wMkt = true ∧ a.wDest = true ∧ a.wVault = true ∧ a.tokOk = true) := by
            rw [← hPlan] at hgates
            unfold withdrawGatesEval at hgates
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
              throw, throwThe, MonadExceptOf.throw] at hgates
            by_cases hm : plan.payout ≥ a.minPayout
            · simp only [hm, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgates
              refine ⟨hm, fun hpos => ?_⟩
              simp only [hpos, ↓reduceIte] at hgates
              cases hdex : a.wDex
              · rw [hdex] at hgates
                cases hgates
              rw [hdex] at hgates
              cases hmkt : a.wMkt
              · rw [hmkt] at hgates
                cases hgates
              rw [hmkt] at hgates
              cases hdest : a.wDest
              · rw [hdest] at hgates
                cases hgates
              rw [hdest] at hgates
              cases hvlt : a.wVault
              · rw [hvlt] at hgates
                cases hgates
              rw [hvlt] at hgates
              cases htok : a.tokOk
              · rw [htok] at hgates
                cases hgates
              exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · simp [hm] at hgates
          exact ⟨capLimit, livePayout,
            ⟨hCdOk, hCapZero, hCapPos, hLive.1, hLive.2, hPlan, hGates.1, hGates.2⟩⟩

/-- Intermediate state after the 1 pool write and 6 receipt writes of `handleWithdrawK`. -/
abbrev Kit.withdrawMidState (s1 : SvmState) (pool receipt : AccountView) (plan : WithdrawPlan) : SvmState :=
  let t0 := s1.writeU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) plan.newTotSh
  let t1 := t0.writeU64 (AccountView.dataPtr receipt + InsRecOff.shares) plan.newRecSh
  let t2 := t1.writeU64 (AccountView.dataPtr receipt + InsRecOff.minShares) plan.newMin
  let t3 := t2.writeU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) plan.newPending
  let t4 := t3.writeU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) plan.newReqSlot
  let t5 := t4.writeU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) plan.newUnlock
  t5.writeU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) plan.newCap

/-- Unified fast peel of `handleWithdrawK k input s = .ok () s'` down to `s1` (single clock read),
    `withdrawMidState` (1 pool + 6 receipt writes), and `withdrawAfter`. Needs no stack hypothesis. -/
theorem Kit.withdrawKPeel {k : UInt8} {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleWithdrawK k input s = .ok () s') :
    insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧ cursorChain% destTok,
      AccountView.requireNonDup mkt PErr.aliasedAccounts s = .ok () s ∧
      ∃ (a : WithdrawRead) (curSlot capLimit livePayout : UInt64) (s1 : SvmState) (plan : WithdrawPlan),
        WithdrawReadFacts k pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ix progId s a ∧
        InsuranceModule.getClockSlot s = .ok curSlot s1 ∧
        WithdrawPlanFacts a curSlot capLimit livePayout plan ∧
        withdrawAfter k a curSlot plan ⟨fun i => match i with
          | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
          | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg,
          ix, progId⟩ (withdrawMidState s1 pool receipt plan) = .ok () s' := by
  unfold InsuranceModule.handleWithdrawK at h
  obtain ⟨⟨n, pool, ix, progId⟩, hparse, h⟩ := SvmPeel.bind_pureM_ok h
  dsimp -zeta only at h
  obtain ⟨hn, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, hc0, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨owner, hc1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨dex, hc2, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨mkt, hc3, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨destTok, hc4, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨mint, hc5, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨vaultPda, hc6, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨tokProg, hc7, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨percProg, hc8, h⟩ := SvmPeel.bind_pureM_ok h
  have nd {acc : AccountView} {f : Unit → SolanaM Unit} {r : Unit}
      (hr : (InsuranceModule.requireNonDup acc >>= f) s = .ok r s') :
      AccountView.requireNonDup acc PErr.aliasedAccounts s = .ok () s ∧ f () s = .ok r s' := by
    obtain ⟨⟨⟩, u, hnd, hf⟩ := (bind_ok_iff ..).mp hr
    obtain ⟨_, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp hnd
    exact ⟨hnd, hf⟩
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨hNdMkt, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  obtain ⟨_, h⟩ := nd h
  dsimp only [withdrawAction, Query.CpiUpdate2.run] at h
  obtain ⟨hIx9, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨a, s0, hQ, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hRead⟩ := withdrawQueryRun_ok hQ
  obtain ⟨curSlot, s1, hClk, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨plan, s2, hComp, h3⟩ := (bind_ok_iff ..).mp h2
  rw [(withdrawCompute a curSlot).valid s1] at hComp
  change Query.result s1 (withdrawComputeEval a curSlot) = .ok plan s2 at hComp
  cases hEval : withdrawComputeEval a curSlot with
  | error => simp [hEval, Query.result] at hComp
  | ok p0 =>
    rw [hEval] at hComp
    obtain ⟨hp0, hs2⟩ := SvmStep.ok.inj hComp
    cases hp0
    cases hs2
    obtain ⟨capLimit, livePayout, hPlan⟩ := withdrawComputeEval_ok hEval
    exact ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
      hparse, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn), UInt64.le_iff_toNat_le.mp (of_decide_eq_true hIx9),
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hNdMkt, a, curSlot, capLimit, livePayout, s1, plan,
      hRead, hClk, hPlan, h3⟩

private theorem withdrawMid_frame {s s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size)
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size)
    (hF1 : SymExec.SymFrame (fun _ => False) s s1) :
    MemStackOr s (withdrawMidState s1 pool receipt plan) (moduleWrites pool receipt) := by
  intro x hx
  have h1 : s1.mem x = s.mem x :=
    hF1.mem x fun hm => hx (Or.inl (hm.elim (fun h => Nat.lt_of_lt_of_le h hSpHi) False.elim))
  have hPSub : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + (8 : UInt64).toNat ≤ 2 ^ 64 := by
    have hlt := hvP.2
    have hfit : InsPoolOff.totalShares.toNat + (8 : UInt64).toNat ≤ InsPoolOff.size.toNat := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have hNP : ¬ SymExec.WSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x := fun hm =>
    hx (Or.inr (Or.inr ((SymExec.WSpan.iff_inSpan hPSub).mp hm)))
  have hNR : ¬ SymExec.WSpan (AccountView.dataPtr receipt) InsRecOff.size.toNat x := fun hm =>
    hx (Or.inr (Or.inl ((SymExec.WSpan.iff_inSpan (Nat.le_of_lt hvR.2)).mp hm)))
  have notR (off : UInt64) (fit : off.toNat + 8 ≤ InsRecOff.size.toNat) :
      ¬ SymExec.WSpan (AccountView.dataPtr receipt + off) 8 x :=
    SymExec.WSpan.not_of_shift fun h => hNR (SymExec.WSpan.mono h fit)
  dsimp only [withdrawMidState]
  rw [SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.exitCapPayout (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawUnlockSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.withdrawRequestSlot (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.pendingWithdrawShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.minShares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ (notR InsRecOff.shares (by decide)),
    SymExec.mem_writeU64_of_not_wspan _ _ hNP]
  exact h1

private theorem readU64_writeU64_off_ne {s : SvmState} {base o1 o2 v : UInt64} {sz : UInt64}
    (hv : SpanValid base sz) (h1 : o1.toNat + 8 ≤ sz.toNat) (h2 : o2.toNat + 8 ≤ sz.toNat)
    (hdisj : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
    (s.writeU64 (base + o1) v).readU64 (base + o2) = s.readU64 (base + o2) := by
  have hno : base.toNat + sz.toNat < 2 ^ 64 := hv.2
  have ha1 : (base + o1).toNat = base.toNat + o1.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have ha2 : (base + o2).toNat = base.toNat + o2.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hne : spansDisjoint (base + o1) 8 (base + o2) 8 := by
    dsimp only [spansDisjoint]
    rw [ha1, ha2]
    change base.toNat + o1.toNat + 8 ≤ base.toNat + o2.toNat ∨
      base.toNat + o2.toNat + 8 ≤ base.toNat + o1.toNat
    omega
  exact readU64_writeU64_disjoint_span s (base + o1) (base + o2) v (by omega) (by omega) hne

private theorem withdrawMid_recReads {s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size) :
    let mid := withdrawMidState s1 pool receipt plan
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = plan.newRecSh ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = plan.newPending ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = plan.newReqSlot ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = plan.newUnlock ∧
    mid.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = plan.newCap := by
  dsimp only [withdrawMidState]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  · rw [readU64_writeU64_off_ne hvR (by decide) (by decide) (by decide),
      SvmState.readU64_writeU64_same]
  · exact SvmState.readU64_writeU64_same ..

private theorem withdrawMid_poolShares {s1 : SvmState} {pool receipt : AccountView} {plan : WithdrawPlan}
    (hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size)
    (hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size)
    (hDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size) :
    (withdrawMidState s1 pool receipt plan).readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      plan.newTotSh := by
  have hp8 : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ 2 ^ 64 := by
    have hlt := hvP.2
    have hfit : InsPoolOff.totalShares.toNat + 8 ≤ InsPoolOff.size.toNat := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have step (t : SvmState) (off v : UInt64) (fit : off.toNat + (8 : UInt64).toNat ≤ InsRecOff.size.toNat) :
      (t.writeU64 (AccountView.dataPtr receipt + off) v).readU64
        (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      t.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) := by
    have hr8 : (AccountView.dataPtr receipt + off).toNat + 8 ≤ 2 ^ 64 := by
      have hlt := hvR.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have hd := spansDisjoint_sub_left (w1 := 8) hvR fit
      (spansDisjoint_symm (spansDisjoint_sub_left (o1 := InsPoolOff.totalShares) (w1 := 8) hvP (by decide) hDisj))
    exact readU64_writeU64_disjoint_span t _ _ v hr8 hp8 hd
  dsimp only [withdrawMidState]
  rw [step _ InsRecOff.exitCapPayout _ (by decide),
    step _ InsRecOff.withdrawUnlockSlot _ (by decide),
    step _ InsRecOff.withdrawRequestSlot _ (by decide),
    step _ InsRecOff.pendingWithdrawShares _ (by decide),
    step _ InsRecOff.minShares _ (by decide),
    step _ InsRecOff.shares _ (by decide),
    SvmState.readU64_writeU64_same]

private theorem withdrawalKRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdrawK k input s = .ok () s') :
    ((∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) ∧
    (withdrawAccs% accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)) ∧
    (withdrawGate% let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F' := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S' := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout) ∧
       (burn < S → (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) ∧
    (withdrawAccs% (accOwner s mkt = accKey s percProg →
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       WithdrawConsumeBody s s' receipt ix)) ∧
    (withdrawGate% let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       payout.toNat = withdrawPayoutNat s pool receipt mkt ix cashOff ∧ payout.toNat ≤ I ∧ I' = I - payout.toNat ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout))) ∧
    ((withdrawAccs% accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → s'.cpiTrace ≠ s.cpiTrace →
       accOwner s mkt = accKey s percProg ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))) ∧
    (withdrawAccs% (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
       inAccMem mkt (88 + MktOff.size.toNat) →
       spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.cpiTrace = s.cpiTrace ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1)))) := by
  subst cashOff op tag contract
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, a, curSlot, capLimit, livePayout, s1, plan,
    hR, hClk, hP, hAfter⟩ := withdrawKPeel h
  obtain ⟨s1', hCfg1, hF1, hSt1, hCt1, hEq1⟩ :=
    ins_clock_cpi (f := fun v => Pure.pure v) (r := curSlot) (s := s) (t := s1) (by omega)
      (CheckedDispatch.bind_ok hClk)
  obtain ⟨hSlotEq, hS1Eq⟩ := SvmStep.ok.inj hEq1
  subst hSlotEq
  cases hS1Eq
  let mid := withdrawMidState s1 pool receipt plan
  have hMidSp : mid.stackSp = s1.stackSp := rfl
  have hMidCfg : CfgEq s mid := hCfg1
  have hStMid : StackStep s mid 40 := hSt1
  have hp : (if livePayout ≤ capLimit then livePayout else capLimit) = plan.payout := by
    rw [hP.planEq]
    rfl
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  have zeroTrace (h0 : plan.payout = 0) : s'.cpiTrace = s.cpiTrace := by
    have ht := hAfter
    dsimp only [withdrawAfter] at ht
    rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at ht
    exact (cpiTrace_log64 _ _ _ _ _ _ _ _ ht).trans hCt1
  have tailAll (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hLk : s.linkedCalleeProgs = [])
      (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k)) :
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (AccountView.dataPtr receipt + roff) = mid.readU64 (AccountView.dataPtr receipt + roff)) ∧
      ((0 < plan.payout.toNat → SplTokenSpecs.accCallerWritable s mkt = true) →
        debit.effects s mid s' pool receipt mkt (poolCashOff k) plan.payout ∧
        (0 < plan.payout.toNat →
          PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) plan.payout)) := by
    obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
    have hF : MemStackOr s mid (moduleWrites pool receipt) := withdrawMid_frame hSpHi hvP hvR hF1
    have ⟨hlo, hhi⟩ : StackRoom mid 793 := hStMid.room_after ⟨by omega, hSpHi⟩
    have hAfter' : withdrawAfter k a s.slot plan ⟨fun i => match i with
        | .pool => pool | .receipt => receipt | .owner => owner | .dex => dex | .mkt => mkt
        | .dest => destTok | .mint => mint | .vault => vaultPda | .token => tokProg | .core => percProg,
        ix, progId⟩ mid = .ok () s' := hAfter
    dsimp only [withdrawAfter] at hAfter'
    by_cases hc : plan.payout > 0
    · rw [ite_eq_left hc] at hAfter'
      obtain ⟨accs7, sA, hSpA, hCfgA, hMemA, hTabA, hCpiTail⟩ :=
        peel_accs7_alloc (by omega) hhi hAfter'
      obtain ⟨⟨⟩, sC, hCpi, hLog⟩ := (bind_ok_iff ..).mp hCpiTail
      obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
      have hFrameAlloc : MemStackOr s sA (moduleWrites pool receipt) :=
        fun x hx => (hMemA x (fun hm => hx (Or.inl hm))).trans (hF x hx)
      have hBumpEq : a.bump = sA.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
        have hD5 := spansDisjoint_symm hL.poolRecDisj
        have hBumpMem : sA.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
            s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by
          have hbSpan : inAccMem (AccountView.dataPtr pool + InsPoolOff.bump) 1 := inAccMem_sub hvP (by decide)
          have hNotW : ¬ moduleWrites pool receipt (AccountView.dataPtr pool + InsPoolOff.bump) := by
            intro hm
            rcases hm with hrec | hpool
            · have hsub := spansDisjoint_sub_left (o1 := InsPoolOff.bump) (w1 := 1) hvP (by decide) hD5
              exact absurd hrec (by
                dsimp only [spansDisjoint] at hsub
                dsimp only [inSpan]
                have : (1 : UInt64).toNat = 1 := rfl
                omega)
            · have hno := hvP.2
              have h1 : (AccountView.dataPtr pool + InsPoolOff.bump).toNat =
                  (AccountView.dataPtr pool).toNat + InsPoolOff.bump.toNat := by
                rw [u64_add_toNat_noWrap (by
                  have : InsPoolOff.bump.toNat < InsPoolOff.size.toNat := by decide
                  omega)]
              have h2 : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat =
                  (AccountView.dataPtr pool).toNat + InsPoolOff.totalShares.toNat := by
                rw [u64_add_toNat_noWrap (by
                  have : InsPoolOff.totalShares.toNat < InsPoolOff.size.toNat := by decide
                  omega)]
              dsimp only [inSpan] at hpool
              have : InsPoolOff.bump.toNat + 1 ≤ InsPoolOff.totalShares.toNat := by decide
              omega
          exact hFrameAlloc _ (fun h => h.elim (fun hlo => by
            have := hbSpan.1
            have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            omega) hNotW)
        exact hR.bumpEq.trans hBumpMem.symm
      rw [hBumpEq] at hCpi
      obtain ⟨effects, receiptEq, signed⟩ := signedWithdrawal
        (hCfgA.linked.trans (hMidCfg.linked.trans hLk)) hL hFrameAlloc (by omega) (by omega)
        (hCfgA.handler.trans hMidCfg.handler) (hCfgA.privileges.trans hMidCfg.privileges) hTabA
        hMktOwn hMktLen hCore hCpi
      have logEq := readsOfMemEq (show s'.mem = sC.mem from (congrArg SvmState.mem hs').symm)
      have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
        ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho) hMemA))
      refine ⟨receiptKept, fun wrt => ?_⟩
      obtain ⟨allowed, cash, front, status, shares, -⟩ := effects (wrt (UInt64.lt_iff_toNat_lt.mp hc))
      exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
        ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hMemA)),
        receiptKept⟩, fun _ => signed⟩
    · rw [ite_eq_right hc] at hAfter'
      obtain ⟨-, hs'⟩ := SvmStep.ok.inj hAfter'
      have zero : plan.payout = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp hc)
      have market := (withdrawLayoutAfterWrites hL hF hMidCfg.privileges).2.2.2.1
      have logEq := readsOfMemEq (show s'.mem = mid.mem from (congrArg SvmState.mem hs').symm)
      exact ⟨fun _ _ => (logEq _).1, fun _ => ⟨⟨zero ▸ Nat.zero_le _,
        by rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
          ← market.readU64 hvM (poolCashOff_fit k)], ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
        ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩,
        by simp [zero]⟩⟩
  have hm2Split :
      (accOwner s mkt = accKey s percProg ∧ MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
        s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
          s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) ∨ plan.payout = 0 := by
    have hIns := hR.insEq
    by_cases h1 : (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true
    · by_cases h2 : (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
            s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) = true
      · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h2
        exact Or.inl ⟨h1.1, UInt64.le_iff_toNat_le.mp h1.2, h2.1, h2.2⟩
      · have h0 : a.ins = 0 := by
          rw [hIns, ite_eq_left h1, ite_eq_right h2]
        have hLive0 : livePayout.toNat = 0 := by
          rw [hP.liveEq, h0]
          simp [MathSpecs.floorMulDiv]
        exact Or.inr (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_trans hPL (Nat.le_of_eq hLive0))))
    · have h0 : a.ins = 0 := by
        rw [hIns, ite_eq_right h1]
      have hLive0 : livePayout.toNat = 0 := by
        rw [hP.liveEq, h0]
        simp [MathSpecs.floorMulDiv]
      exact Or.inr (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero (Nat.le_trans hPL (Nat.le_of_eq hLive0))))
  suffices body : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
    ⟨⟨⟨n, pool, receipt, owner, ix, progId, hparse, hc0, hc1, hR.auth, fun _ _ hD => by
        obtain ⟨-, hLe, hSl, -⟩ := hP.capPos (hR.delayEq ▸ hD)
        exact ⟨(UInt64.lt_iff_toNat_lt (a := 0)).mp (hR.burnEq ▸ hR.burnPos),
          hR.burnEq ▸ hR.pendEq ▸ hLe, hR.unlockEq ▸ hSl⟩⟩,
      body.1, body.2.1, body.2.2.1, body.2.2.2.1⟩, body.2.2.2.2.1, body.2.2.2.2.2⟩
  refine ⟨?bind, ?live, ?consume, ?exact, ?mktId, ?mismatch⟩
  all_goals refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    ?_⟩
  case' live | exact => refine ⟨h10, hIx9, ?_⟩
  all_goals refine ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, ?_⟩
  case bind => exact hR.mktEq
  case mktId =>
    exact ⟨hR.mktEq, fun _ _ _ hNe => hm2Split.elim id fun h0 => absurd (zeroTrace h0) hNe⟩
  case mismatch =>
    intro hPM hRM _ hDisj hIdNe
    refine hm2Split.elim (fun hc => absurd hc.2.2.2 hIdNe) fun h0 => by
      have ht := hAfter
      dsimp only [withdrawAfter] at ht
      rw [ite_eq_right (h0.symm ▸ (by decide : ¬ ((0 : UInt64) > 0)))] at ht
      obtain ⟨-, hs'⟩ := SvmStep.ok.inj ht
      have logEq := readsOfMemEq (show s'.mem = mid.mem from (congrArg SvmState.mem hs').symm)
      have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
      have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
      have hRecSh := (withdrawMid_recReads (s1 := s1) (pool := pool) (plan := plan) hvR).1
      have hPoolSh := withdrawMid_poolShares (s1 := s1) (plan := plan) hvP hvR hDisj
      refine ⟨zeroTrace h0, ?_, ?_⟩
      · rw [(logEq _).1, hRecSh, hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq]
      · rw [(logEq _).1, hPoolSh, hP.planEq, mkWithdrawPlan, hR.totEq, hR.burnEq]
  case' live | exact =>
    refine ⟨hR.auth, hR.poolOwn, hR.poolMag, hR.coreEq, hR.mktEq, hR.recOwn, hR.recMag, hR.recPool, hR.recOwner, ?_⟩
  all_goals intro hMktOwn hMktLen hMktMag
  case' live | exact => intro hMktId
  all_goals intro hL hLk hCore
  all_goals obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  all_goals obtain ⟨receiptEq, tail⟩ := tailAll hMktOwn hMktLen hL hLk hCore
  all_goals obtain ⟨hMidRec, hMidPend, hMidReq, hMidUnl, hMidCap⟩ :=
    withdrawMid_recReads (s1 := s1) (pool := pool) (plan := plan) hvR
  all_goals have hMidPool :=
    withdrawMid_poolShares (s1 := s1) (plan := plan) hvP hvR (spansDisjoint_symm hL.poolRecDisj)
  case' live | exact =>
    have hInsLive : a.ins = s.readU64 (AccountView.dataPtr mkt + poolCashOff k) := by
      have h1 : (decide (accOwner s mkt = accKey s percProg) &&
          decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hMktOwn, UInt64.le_iff_toNat_le.mpr hMktLen⟩
      have h2 : (s.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET &&
          s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
            s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) = true := by
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
        exact ⟨hMktMag, hMktId⟩
      rw [hR.insEq, ite_eq_left h1, ite_eq_left h2]
    have hLiveEq : livePayout.toNat =
        MathSpecs.floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat
          (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
      rw [hP.liveEq, hR.burnEq, hInsLive, hR.totEq]
    have hPay : plan.payout.toNat = withdrawPayoutNat s pool receipt mkt ix (poolCashOff k) := by
      simp only [withdrawPayoutNat]
      split
      · rename_i hd
        exact (congrArg UInt64.toNat (hPM (hP.capZero (hR.delayEq.trans (UInt64.toNat_inj.mp hd))))).trans hLiveEq
      · rename_i hd
        have hCapEq := (hP.capPos (hR.delayEq.symm ▸ Nat.pos_of_ne_zero hd)).2.2.2
        rw [hR.burnEq, hR.capEq, hR.pendEq] at hCapEq
        refine .trans ?_ (congr (congrArg min hLiveEq) hCapEq)
        rw [← hp, apply_ite UInt64.toNat, Nat.min_def]
        simp only [UInt64.le_iff_toNat_le]
    intro wrt
    obtain ⟨⟨hPayLe, cash, front, status, shares, -⟩, signed⟩ := tail fun pos => wrt (hPay ▸ pos)
  case live =>
    have hPI := Nat.le_trans hPL (Nat.le_of_eq hLiveEq)
    have hTotPos : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat :=
      hR.totEq ▸ hP.totPos
    have hBurnLe : (s.readU64 (ix.ptr + 1)).toNat ≤
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat :=
      UInt64.le_iff_toNat_le.mp (hR.burnEq ▸ hR.curEq ▸ hR.burnLe)
    have hCurLe : (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ≤
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat :=
      UInt64.le_iff_toNat_le.mp (hR.curEq ▸ hR.totEq ▸ hR.curLe)
    refine ⟨plan.payout, (UInt64.lt_iff_toNat_lt (a := 0)).mp (hR.burnEq ▸ hR.burnPos), hBurnLe, hCurLe, hTotPos,
      fun hcd => hR.depEq ▸ hR.cdEq ▸ (hP.cdOk (hR.cdEq.symm ▸ hcd)).2,
      ⟨hPI, fun h0 => (congrArg UInt64.toNat
          (hPM (hP.capZero (hR.delayEq.trans (UInt64.toNat_inj.mp h0))))).trans hLiveEq,
        fun hd => Nat.le_trans hPC (Nat.le_of_eq (by
          have := (hP.capPos (hR.delayEq.symm ▸ hd)).2.2.2
          rwa [hR.burnEq, hR.capEq, hR.pendEq] at this))⟩,
      withdrawPost hTotPos hBurnLe hCurLe hPI cash (congrArg UInt64.toNat front)
        (shares.trans (hMidPool.trans (by rw [hP.planEq, mkWithdrawPlan, hR.totEq, hR.burnEq])))
        (by rw [status])
        ((receiptEq _ (by decide)).trans (hMidRec.trans (by rw [hP.planEq, mkWithdrawPlan, hR.curEq, hR.burnEq])))
        signed⟩
  case consume =>
    intro hD
    have hD' : 0 < a.delay.toNat := hR.delayEq.symm ▸ hD
    have hDgt : a.delay > 0 := (UInt64.lt_iff_toNat_lt (a := 0)).mpr hD'
    obtain ⟨_, hLe, -, hCap⟩ := hP.capPos hD'
    rw [hR.burnEq, hR.pendEq] at hLe
    rw [hR.burnEq, hR.pendEq, hR.capEq] at hCap
    have hRecP : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) =
        s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) - s.readU64 (ix.ptr + 1) := by
      rw [receiptEq _ (by decide), hMidPend, hP.planEq]
      dsimp only [mkWithdrawPlan]
      rw [ite_eq_left hDgt, hR.pendEq, hR.burnEq]
    refine ⟨hLe, hRecP, fun he => ?_, fun hne => ?_⟩
    · have hSub0 : a.pendingSh - a.burn = 0 := by
        rw [hR.pendEq, hR.burnEq, he, UInt64.sub_self]
      refine ⟨?_, ?_, ?_⟩
      · rw [receiptEq _ (by decide), hMidReq, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hSub0, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]
      · rw [receiptEq _ (by decide), hMidUnl, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hSub0, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]
      · rw [receiptEq _ (by decide), hMidCap, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hSub0, beq_self_eq_true, ↓reduceIte]
    · have hSubNe : a.pendingSh - a.burn ≠ 0 := fun h0 =>
        hne (by simpa [hR.pendEq, hR.burnEq] using UInt64.sub_eq_iff_eq_add.mp h0)
      have hBeqF : (a.pendingSh - a.burn == 0) = false := beq_false_of_ne hSubNe
      refine ⟨?_, ?_, ?_⟩
      · rw [receiptEq _ (by decide), hMidReq, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hBeqF, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hR.reqSlotEq]
      · rw [receiptEq _ (by decide), hMidUnl, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hBeqF, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hR.unlockEq]
      · rw [receiptEq _ (by decide), hMidCap, hP.planEq]
        dsimp only [mkWithdrawPlan]
        simp only [hDgt, hBeqF, Bool.false_eq_true, ↓reduceIte, hR.capEq]
        rw [u64_sub_toNat_noWrap (Nat.le_trans (Nat.le_of_eq hCap) (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hLe))),
          hCap]
  case exact =>
    exact ⟨plan.payout, hPay, hPayLe, (congrArg UInt64.toNat cash).trans (u64_sub_toNat_noWrap hPayLe), signed⟩
theorem Kit.withdrawalRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% (withdrawalKRun offEq opEq tagEq contractEq hSpLo hSpHi (runOfPoolKind hK h)).1 :=
  (withdrawalKRun offEq opEq tagEq contractEq hSpLo hSpHi (runOfPoolKind hK h)).1
section
variable {input : Ptr} {k : UInt8} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok k s)
  (h : InsuranceModule.handleWithdraw input s = .ok () s')
include hSpLo hSpHi hK h
theorem compiled_insWithdraw_refines_gen : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_withdraw_timer_gate : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1
theorem compiled_withdraw_consumes_pending :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1
theorem compiled_withdraw_exact_payout :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2
end
-- Conditional marketId binding for `handleWithdraw` is proven at `compiled_withdraw_live_binds_marketId` (final leaf).
theorem withdraw_exact_payout_nonzero {burn dly xCap pend I S payout : Nat}
    (hEq : payout = if dly = 0 then mulDivNat burn I S else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (hS : 0 < S) (hLive : S ≤ burn * I) (hPend : 0 < dly → 0 < pend)
    (hCap : 0 < dly → pend ≤ burn * xCap) : 0 < payout := by
  subst hEq
  split
  · exact Nat.div_pos hLive hS
  · rename_i hd
    exact Nat.lt_min.mpr ⟨Nat.div_pos hLive hS, Nat.div_pos (hCap (Nat.pos_of_ne_zero hd))
      (hPend (Nat.pos_of_ne_zero hd))⟩

theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun (contract := CoreInsWithdrawCpiContract) poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (type_of% ((withdrawalRun (contract := fun pid cpi => CoreWithdrawCpiContract pid cpi IxOp.withdrawBuffer
      MktOff.buffer) poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1)) ∧
      TAG_BUF_POOL ≠ TAG_INS_POOL ∧ (type_of% (compiled_withdraw_timer_gate hSpLo hSpHi hK h)) :=
  ⟨(withdrawalRun poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1,
    by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧ 9 ≤ ix.len.toNat ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ 0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat = MathSpecs.floorMulDiv
           (s.readU64 (ix.ptr + 1)).toNat nav.toNat
           (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  svm_query_run [handleRequestWithdrawK, requestAction, quote] at h
  unfold requestNav at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    obtain ⟨pool, receipt, owner, mkt, ix, progId⟩ := v
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.le_iff_toNat_le.mp hreq, hreq_2, hreq_10, hreq_9,
      hreq_13, UInt64.lt_iff_toNat_lt.mp hreq_11, UInt64.le_iff_toNat_le.mp hreq_15, hreq_16,
      UInt64.lt_iff_toNat_lt.mp hreq_12, fun (_ : SpanValid _ InsRecOff.size) (_ : SpanValid _ 8) _ _ => ?_⟩
    rw [hF₁.slotEq] at *
    refine ⟨by svm_frame_close, by svm_frame_close, (congrArg UInt64.toNat (by svm_frame_close)).trans
      (u64_add_toNat_noWrap ‹s.slot.toNat + _ < 2 ^ 64›), ?_, by svm_frame_close, by svm_frame_close⟩
  · exact ⟨_, (satAdd64_toNat _ _).symm ▸ Nat.min_le_left _ _,
      (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
  all_goals exact ⟨0, Nat.zero_le _, (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩
theorem compiled_requestWithdraw_requires_delay {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat :=
  let ⟨pool, receipt, owner, mkt, ix, progId, hP4, _, _, _, _, _, _, _, _, hDelay, _⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  ⟨pool, receipt, owner, mkt, ix, progId, hP4, hDelay⟩
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  simp only [InsuranceModule.handleCancelWithdraw, RecordAction.runEntry, signedRecord, cancelAction,
    Writes.put, Writes.nil] at h
  svm_symexec h using [ins_clock]
  exact ⟨_, _, _, _, hparse, hreq_1, hreq_5, fun (_ : SpanValid _ InsRecOff.size) => by svm_pres_close⟩
/-! ### Reincarnation guard and market transitions -/
theorem compiled_requestWithdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) ≠ 0 →
       accOwner s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (mkt.dataPtr + MktOff.marketId) = s.readU64 (pool.dataPtr + InsPoolOff.marketId)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  svm_query_run [handleRequestWithdrawK, requestAction, quote] at h
  svm_symexec +split h using [checkInsPool, ins_clock]
  all_goals
    obtain ⟨pool, receipt, owner, mkt, ix, progId⟩ := v
    refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_2, hreq_16, hreq_13,
      fun (hvR : SpanValid _ InsRecOff.size) hNz => ?_⟩
  · exact ⟨hc.1, UInt64.le_iff_toNat_le.mp hc.2, hc_1.1, hc_1.2⟩
  all_goals exact absurd ((show s'.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = x from by
      svm_frame_close).trans (UInt64.toNat_inj.mp (hmulDiv_2.trans (by simp)))) hNz
theorem insPoolTrace_res_implies_f_zero {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN)) (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) : FN = 0 := by
  suffices ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st → st.2.2.2 = true → st.2.1 = 0 from this _ hTr hRes
  intro st hT
  induction hT with
  | refl => exact hPre
  | snoc _ hStep ih => cases hStep with
    | fronting => exact nofun
    | repay => exact fun hR => Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (ih hR)) (by omega))
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED → I1 + F1 ≤ I2 + F2 ∧ ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED → acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))
def acctMktBuffer (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.buffer.toNat
def acctMktCumBadDebtPaid (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.cumBadDebtPaid.toNat
def acctMktBufferAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.bufferAuth.toNat
/-- Status stays unchanged or flips from `STATUS_ACTIVE` to `STATUS_WINDDOWN`. -/
def BufStatusMono (m1 m2 : ChainAcct) : Prop :=
  acctMktStatus m2 = acctMktStatus m1 ∨
    (acctMktStatus m1 = STATUS_ACTIVE ∧ acctMktStatus m2 = STATUS_WINDDOWN)
/-- Pre-sweep market record for `resolveMarket` and `claimResolved`. -/
def bufPreSweep (m1 m2 : ChainAcct) : Market :=
  Core.Kernels.Specs.bufPreSweepM (Market.readBytes m1.data) (Market.readBytes m2.data)
/-- Exact deterministic resolved-dust routing (`Core.Kernels.Specs.dustSweepSpec`). -/
def BufResolvedRouting (m1 m2 : ChainAcct) : Prop :=
  Core.Kernels.Specs.BufResolvedRoutingM (Market.readBytes m1.data) (Market.readBytes m2.data)
/-- Resolution and subsequent claim-resolved sweep law. -/
def BufResolvedSweep (m1 m2 : ChainAcct) : Prop :=
  (acctMktStatus m1 = STATUS_WINDDOWN ∨ acctMktStatus m1 = STATUS_RESOLVED) ∧
  acctMktStatus m2 = STATUS_RESOLVED ∧
  (acctMktStatus m1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted m1).toNat = 0 → (acctMktInsFronted m2).toNat = 0) ∧
  (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat ∧ BufResolvedRouting m1 m2
/-- Full buffer step law across all 21 Core opcodes (#200 / #220): signed buffer-authority withdrawal (with
    insurance/fronted/bad-debt frame), buffer top-up / non-buffer-changing step, non-resolution buffer charge
    preserving `I + F`, `BufStatusMono`, and exact `cumBadDebtPaid` increase, or `BufResolvedSweep`. -/
def MktBufStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let B1 := (acctMktBuffer a1).toNat
    let B2 := (acctMktBuffer a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED →
      (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ (acctMktInsFronted a1).toNat = 0) →
      (acctMktInsFronted a2).toNat = 0) ∧
    ((acctMktBufferAuth a1 ≠ Pubkey.zero ∧ acctMktBufferAuth a1 ∈ signers ∧
        B2 ≤ B1 ∧ acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1 ∧
        (acctMktInsurance a2).toNat = (acctMktInsurance a1).toNat ∧
        (acctMktInsFronted a2).toNat = (acctMktInsFronted a1).toNat) ∨
      (B1 ≤ B2 ∧ (acctMktInsFronted a2).toNat ≤ (acctMktInsFronted a1).toNat ∧
        acctMktStatus a2 = acctMktStatus a1 ∧
        acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1) ∨
      (B2 ≤ B1 ∧ acctMktStatus a2 ≠ STATUS_RESOLVED ∧
        acctMktCumBadDebtPaid a2 = acctMktCumBadDebtPaid a1 + (acctMktBuffer a1 - acctMktBuffer a2) ∧
        (acctMktInsurance a1).toNat + (acctMktInsFronted a1).toNat ≤
          (acctMktInsurance a2).toNat + (acctMktInsFronted a2).toNat ∧
        BufStatusMono a1 a2) ∨
      BufResolvedSweep a1 a2)
private theorem singleTo {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' := e ▸ .single h
private theorem donateTo {m I F S I' : Nat} {r : Bool} (h : I ≤ I') : InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  singleTo _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])
private theorem repayTo {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  singleTo _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])
private theorem frontTo {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) :=
  have hF : F + (I - I') = F' := by omega
  singleTo _ (.fronting I F S (I - I') (Nat.sub_le I I') (hF.symm ▸ hSum ▸ hCap)) (by rw [Nat.sub_sub_self hI, hF])
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2) (hL1 : isLiveMktAcct percProgId m1)
    (hL2 : isLiveMktAcct percProgId m2) (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
  · rw [decide_eq_true hSt2, hB hSt2 ((Decidable.em _).symm.imp_right hPreResF)]
    exact .trans (.single (.resolveSweep _ _ _ _)) (donateTo (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (repayTo hFLe) (donateTo (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact frontTo hI2Le hSumEq hCap
  · exact .trans (repayTo (by omega)) (donateTo (by omega))
/-! ### Issue #98 companion fixes (Item 4) -/
section
variable {kind : UInt8} {input : Ptr} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : InsuranceModule.handleWithdrawK kind input s = .ok () s')
include hSpLo hSpHi h
/-- Issue #98 Item 4 (no cross-marketId payout): if `handleWithdrawK` executes a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`),
    then `mkt` is live (`percProg`-owned, `≥ MktOff.size`, `MAGIC_MARKET`) AND `mkt.marketId = pool.marketId`. -/
theorem insuranceModule_withdrawK_payout_requires_live_matching_marketId :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.1 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.1
/-- Issue #98 Item 4 (zero-cash retirement on mismatched `marketId`): if `mkt.marketId ≠ pool.marketId`
    (e.g. a closed market pubkey reused by a new live market), `handleWithdrawK` treats `ins = 0`,
    sets `payout = 0`, emits ZERO Core CPI (`s'.cpiTrace = s.cpiTrace`), and still burns `burnShares` from
    both the receipt and the pool so LPs can close receipts and reclaim rent. -/
theorem insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.2 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi h).2.2
end
/-- Conditional `marketId` binding for `handleWithdraw`: binds `mkt` to `pool.market` unconditionally, and whenever
    `handleWithdraw` emits a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`), `mkt` is live and `mkt.marketId = pool.marketId`. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi (runOfPoolKind hK h)).2.1 :=
  (withdrawalKRun rfl rfl rfl rfl hSpLo hSpHi (runOfPoolKind hK h)).2.1
/-- Issue #98 Item 4 (`RequestWithdraw`): a mismatched `marketId` forces `exitCapPayout = 0` so LPs can still
    queue and complete zero-payout exits. -/
theorem insuranceModule_requestWithdraw_mismatched_marketId_zero_cap {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP, _, _, _, hNz⟩ :=
    compiled_requestWithdraw_live_binds_marketId hSpLo hSpHi hK h
  exact ⟨pool, receipt, owner, mkt, ix, progId, hP, fun hR hNe =>
    Decidable.byContradiction fun hNZ => hNe (hNz hR hNZ).2.2.2⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
