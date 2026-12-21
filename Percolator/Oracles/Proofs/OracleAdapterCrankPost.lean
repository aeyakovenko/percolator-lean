import Percolator.Oracles.Proofs.OracleAdapterCrank

/-!
# Percolator.Oracles.Proofs.OracleAdapterCrankPost

Kernel-pure proof of `AdapterCrankGuardAndClamp` directly over REAL compiled
`Percolator.OracleAdapter.dispatch`, tying the ACTUAL `UpdateOracle` CPI payload
(`post.cpiTrace = [inv]`, `cpiNewP = post.readU64 (inv.dataPtr + 1)`,
`cpiFundE6 = post.readU64 (inv.dataPtr + 10)`) to:
- Adapter/program/market/feed/owner/Pyth-`feedId` and `MAGIC_MARKET` pinning,
- Non-hybrid Custom feed freshness/price/confidence bounds,
- Hybrid After-Hours (`FLAG_HYBRID_AH`) 328B publication-monotonicity or
  `mkt.maxStaleness` carry-horizon enforcement,
- Loaded-market step+funding clamp (`diff + cpiFundE6 ≤ ⌊oldP * effMaxMove / 10000⌋`),
  empty-market zero-funding snap, and single-leg Custom EWMA convexity.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

private theorem oa_basePublicationId_ok {feed : AccountView} {feedType : UInt8}
    {pubId : UInt64} {s s' : SvmState}
    (h : basePublicationId feed feedType s = .ok pubId s') :
    s' = s ∧
    (feedType = FEED_CUSTOM → pubId = s.readU64 (dataPtr feed + FeedOff.publishSlot)) := by
  unfold basePublicationId at h
  by_cases hC : feedType = FEED_CUSTOM
  · subst hC
    simp only [beq_self_eq_true, ↓reduceIte, loadU64, rawLoadU64] at h
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  · have hCF : (feedType == FEED_CUSTOM) = false := beq_false_of_ne hC
    simp only [hCF, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
      exact ⟨rfl, fun hc => absurd hc hC⟩
    · split at h
      · simp only [Bind.bind, SolanaM.bind, loadU32, rawLoadU32, Pure.pure, SolanaM.pure] at h
        cases h
        exact ⟨rfl, fun hc => absurd hc hC⟩
      · cases h
        exact ⟨rfl, fun hc => absurd hc hC⟩

private theorem oa_prepareHybridBase_ok_facts
    {adp mkt feed percProg : AccountView} {adpLen curSlot : UInt64}
    {feedType : UInt8} {baseValid : Bool} {newBaseId : UInt64} {s s' : SvmState}
    (h : prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid s = .ok newBaseId s') :
    s' = s ∧
    adpLen = AdpOff.hybridSize ∧
    ((newBaseId ≠ 0 ∧ baseValid = true ∧
        ∃ pubId : UInt64,
          pubId ≠ 0xffffffffffffffff ∧
          s.readU64 (dataPtr adp + AdpOff.lastBaseId) < pubId + 1 ∧
          newBaseId = pubId + 1 ∧
          (feedType = FEED_CUSTOM → pubId = s.readU64 (dataPtr feed + FeedOff.publishSlot))) ∨
     (newBaseId = 0 ∧
        s.readU64 (dataPtr adp + AdpOff.lastBaseId) ≠ 0 ∧
        s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤ curSlot ∧
        curSlot - s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤
          s.readU64 (dataPtr mkt + MktOff.maxStaleness))) := by
  unfold prepareHybridBase at h
  obtain ⟨_, _, hReqSz, h⟩ := step_bind h
  unfold SolanaM.require at hReqSz
  split at hReqSz
  · rename_i hSzEq
    cases hReqSz
    have hAdpSz : adpLen = AdpOff.hybridSize := beq_iff_eq.mp hSzEq
    obtain ⟨lastId, _, hLast, h⟩ := step_bind h
    cases hLast
    have hFall : (do
        SolanaM.require (s.readU64 (dataPtr adp + AdpOff.lastBaseId) != 0) OErr.feedStale
        SolanaM.require (← pubkeyEq (ownerPtr mkt) (keyPtr percProg)) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
        let horizon ← loadU64 (dataPtr mkt) MktOff.maxStaleness
        let lastValidBaseSlot ← loadU64 (dataPtr adp) AdpOff.lastValidBaseSlot
        requireHybridFallback curSlot lastValidBaseSlot horizon
        pure 0) s = .ok newBaseId s' →
        s' = s ∧
        newBaseId = 0 ∧
        s.readU64 (dataPtr adp + AdpOff.lastBaseId) ≠ 0 ∧
        s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤ curSlot ∧
        curSlot - s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤
          s.readU64 (dataPtr mkt + MktOff.maxStaleness) := by
      intro hF
      obtain ⟨_, _, hR1, hF⟩ := step_bind hF
      unfold SolanaM.require at hR1
      split at hR1
      · rename_i hNz
        cases hR1
        obtain ⟨bPk, sPk, hPk, hF⟩ := step_bind hF
        obtain ⟨_, hSPk⟩ := (pubkeyEq_ok_iff ..).mp hPk
        subst sPk
        obtain ⟨_, _, hR2, hF⟩ := step_bind hF
        unfold SolanaM.require at hR2
        split at hR2
        · cases hR2
          obtain ⟨dL, _, hDL, hF⟩ := step_bind hF
          cases hDL
          obtain ⟨_, _, hR3, hF⟩ := step_bind hF
          unfold SolanaM.require at hR3
          split at hR3
          · cases hR3
            obtain ⟨_, _, hHor, hF⟩ := step_bind hF
            cases hHor
            obtain ⟨_, _, hLvb, hF⟩ := step_bind hF
            cases hLvb
            obtain ⟨_, _, hReqFb, hRet⟩ := step_bind hF
            unfold requireHybridFallback SolanaM.require at hReqFb
            split at hReqFb
            · rename_i hFbOk
              cases hReqFb
              cases hRet
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hFbOk
              exact ⟨rfl, rfl, bne_iff_ne.mp hNz, hFbOk.1, hFbOk.2⟩
            · cases hReqFb
          · cases hR3
        · cases hR2
      · cases hR1
    cases baseValid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, h0, hNz, hSl, hHor⟩ := hFall h
      exact ⟨rfl, hAdpSz, Or.inr ⟨h0, hNz, hSl, hHor⟩⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨pubId, sPub, hPub, h⟩ := step_bind h
      obtain ⟨hSPub, hPubCust⟩ := oa_basePublicationId_ok hPub
      subst sPub
      obtain ⟨_, _, hReqMax, h⟩ := step_bind h
      unfold SolanaM.require at hReqMax
      split at hReqMax
      · rename_i hNotMax
        cases hReqMax
        have hPubNeMax : pubId ≠ 0xffffffffffffffff := bne_iff_ne.mp hNotMax
        by_cases hGt : pubId + 1 > s.readU64 (dataPtr adp + AdpOff.lastBaseId)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hGt)] at h
          cases h
          have hNzNext : pubId + 1 ≠ 0 := by
            intro hZ
            have h1 := congrArg UInt64.toNat hZ
            have hLt : pubId.toNat < 2 ^ 64 - 1 := by
              have hNe : pubId.toNat ≠ 2 ^ 64 - 1 := fun heq =>
                hPubNeMax (UInt64.toNat_inj.mp heq)
              have := pubId.toNat_lt
              omega
            rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
              show (0 : UInt64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at h1
            omega
          exact ⟨rfl, hAdpSz, Or.inl ⟨hNzNext, rfl, pubId, hPubNeMax, hGt, rfl, hPubCust⟩⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hGt)] at h
          obtain ⟨rfl, h0, hNz, hSl, hHor⟩ := hFall h
          exact ⟨rfl, hAdpSz, Or.inr ⟨h0, hNz, hSl, hHor⟩⟩
      · cases hReqMax
  · cases hReqSz

private theorem oa_baseP_ok_facts
    {adp : AccountView} {flags : UInt8} {alphaBps prevEwma rawBaseP newBaseId baseP : UInt64}
    {baseConfOk : Bool} {s s' : SvmState}
    (hSp : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAdpNW : (dataPtr adp + AdpOff.ewmaPrice).toNat + 8 ≤ 2 ^ 64)
    (h : (let aData := dataPtr adp
      let isHybrid := (flags &&& FLAG_HYBRID_AH) != 0
      let useEwma := alphaBps > 0 || isHybrid
      if rawBaseP > 0 && baseConfOk && (!isHybrid || newBaseId != 0) then do
        if useEwma then
          SolanaM.require (← AccountView.isWritable adp) Err.invalidAccountData
          let maxDevBps ← loadU64 aData AdpOff.ewmaMaxDevBps
          let clampedBase ← if maxDevBps > 0 && prevEwma > 0 then do
              let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
              if rawBaseP > prevEwma then
                let d := rawBaseP - prevEwma
                pure (if d > maxDev then prevEwma + maxDev else rawBaseP)
              else
                let d := prevEwma - rawBaseP
                pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawBaseP)
            else pure rawBaseP
          let nextEwma := ewmaBlendU64 prevEwma clampedBase alphaBps
          storeU64 aData AdpOff.ewmaPrice nextEwma
          pure nextEwma
        else pure rawBaseP
      else if isHybrid then do
        if rawBaseP == 0 then
          SolanaM.require (prevEwma > 0) OErr.feedStale
        else
          SolanaM.require (prevEwma > 0) OErr.feedWideConf
        pure prevEwma
      else SolanaM.fail OErr.feedWideConf) s = .ok baseP s') :
    s'.stackSp = s.stackSp ∧
    s'.cpiTrace = s.cpiTrace ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (dataPtr adp + AdpOff.ewmaPrice) 8 x → s'.mem x = s.mem x) ∧
    ((flags &&& FLAG_HYBRID_AH) = 0 → 0 < rawBaseP ∧ baseConfOk = true) ∧
    ((flags &&& FLAG_HYBRID_AH) ≠ 0 → newBaseId = 0 → 0 < prevEwma) ∧
    ((flags &&& FLAG_HYBRID_AH) = 0 → 0 < alphaBps →
      s.readU64 (dataPtr adp + AdpOff.ewmaMaxDevBps) = 0 →
      baseP = ewmaBlendU64 prevEwma rawBaseP alphaBps) := by
  dsimp only at h
  by_cases hLive : (decide (rawBaseP > 0) && baseConfOk &&
      (!((flags &&& FLAG_HYBRID_AH) != 0) || newBaseId != 0)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hLive)] at h
    have hPos : 0 < rawBaseP := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hLive).1).1
    have hBC : baseConfOk = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hLive).1).2
    have hHybNew : (!((flags &&& FLAG_HYBRID_AH) != 0) || newBaseId != 0) = true :=
      (Bool.and_eq_true_iff.mp hLive).2
    have hNotCarry : (flags &&& FLAG_HYBRID_AH) ≠ 0 → newBaseId = 0 → False := fun hH h0 => by
      simp [bne_iff_ne.mpr hH, h0] at hHybNew
    by_cases hUse : (decide (alphaBps > 0) || ((flags &&& FLAG_HYBRID_AH) != 0)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hUse)] at h
      obtain ⟨wB, _, hWrt, h⟩ := step_bind h
      cases hWrt
      obtain ⟨_, _, hReqW, h⟩ := step_bind h
      unfold SolanaM.require at hReqW
      split at hReqW
      · cases hReqW
        obtain ⟨maxDevBps, _, hLD, h⟩ := step_bind h
        cases hLD
        have hClampStep : ∃ clampedBase : UInt64,
            (s.readU64 (dataPtr adp + AdpOff.ewmaMaxDevBps) = 0 → clampedBase = rawBaseP) ∧
            (do
              let nextEwma := ewmaBlendU64 prevEwma clampedBase alphaBps
              storeU64 (dataPtr adp) AdpOff.ewmaPrice nextEwma
              pure nextEwma) s = .ok baseP s' := by
          by_cases hMD : (decide (s.readU64 (dataPtr adp + AdpOff.ewmaMaxDevBps) > 0) &&
              decide (prevEwma > 0)) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hMD)] at h
            have hPosD : 0 < s.readU64 (dataPtr adp + AdpOff.ewmaMaxDevBps) :=
              of_decide_eq_true (Bool.and_eq_true_iff.mp hMD).1
            obtain ⟨maxDev, sM, hMC, h⟩ := step_bind h
            have hSM : sM = s := by
              unfold mulDiv64Ceil at hMC
              obtain ⟨_, _, hR0, hMC⟩ := step_bind hMC
              unfold SolanaM.require at hR0
              split at hR0
              · cases hR0
                split at hMC
                · cases hMC
                  rfl
                · obtain ⟨q, sQ, hQ, hMC⟩ := step_bind hMC
                  have hSQ : sQ = s := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hQ).2.2
                  subst sQ
                  have hCA : ∀ {a b r : UInt64} {st1 st2 : SvmState},
                      checkedAdd64 a b st1 = .ok r st2 → st2 = st1 := by
                    intro a b r st1 st2 hA
                    unfold checkedAdd64 at hA
                    obtain ⟨_, _, hR, hRet⟩ := step_bind hA
                    unfold SolanaM.require at hR
                    split at hR
                    · cases hR
                      cases hRet
                      rfl
                    · cases hR
                  split at hMC
                  · split at hMC
                    · cases hMC
                      rfl
                    · exact hCA hMC
                  · split at hMC
                    · cases hMC
                      rfl
                    · exact hCA hMC
              · cases hR0
            subst sM
            by_cases hGt : rawBaseP > prevEwma
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hGt)] at h
              obtain ⟨cb, _, hP, h⟩ := step_bind h
              cases hP
              exact ⟨_, fun h0 => absurd (h0 ▸ hPosD) (UInt64.lt_irrefl 0), h⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hGt)] at h
              obtain ⟨cb, _, hP, h⟩ := step_bind h
              cases hP
              exact ⟨_, fun h0 => absurd (h0 ▸ hPosD) (UInt64.lt_irrefl 0), h⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hMD)] at h
            obtain ⟨cb, _, hP, h⟩ := step_bind h
            cases hP
            exact ⟨rawBaseP, fun _ => rfl, h⟩
        obtain ⟨clampedBase, hClEq, h⟩ := hClampStep
        obtain ⟨_, sSt, hSt, hRet⟩ := step_bind h
        cases hRet
        have hStPr : s'.stackSp = s.stackSp ∧ s'.cpiTrace = s.cpiTrace ∧
            ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
              ¬ inSpanNat (dataPtr adp + AdpOff.ewmaPrice) 8 x → s'.mem x = s.mem x := by
          have hSpTr : s'.stackSp = s.stackSp ∧ s'.cpiTrace = s.cpiTrace := by
            unfold storeU64 rawStoreU64 at hSt
            cases hSt
            exact ⟨rfl, rfl⟩
          svm_symexec hSt
          refine ⟨hSpTr.1, hSpTr.2, fun x hAcc hx => hframe.1 x fun hW => ?_⟩
          rcases hW with h1 | h2
          · omega
          · exact hx (by
              unfold WSpan at h2
              unfold inSpanNat
              have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
              omega)
        exact ⟨hStPr.1, hStPr.2.1, hStPr.2.2, fun _ => ⟨hPos, hBC⟩,
          fun hH h0 => (hNotCarry hH h0).elim,
          fun _ _ hDev0 => by rw [hClEq hDev0]⟩
      · cases hReqW
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hUse)] at h
      cases h
      exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => ⟨hPos, hBC⟩,
        fun hH h0 => (hNotCarry hH h0).elim,
        fun _ hAPos _ => False.elim (hUse (by simp [hAPos]))⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hLive)] at h
    by_cases hHyb : ((flags &&& FLAG_HYBRID_AH) != 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hHyb)] at h
      have hPrevPos : 0 < prevEwma ∧ s' = s := by
        split at h
        · obtain ⟨_, _, hReq, hRet⟩ := step_bind h
          unfold SolanaM.require at hReq
          split at hReq
          · rename_i hP
            cases hReq
            cases hRet
            exact ⟨of_decide_eq_true hP, rfl⟩
          · cases hReq
        · obtain ⟨_, _, hReq, hRet⟩ := step_bind h
          unfold SolanaM.require at hReq
          split at hReq
          · rename_i hP
            cases hReq
            cases hRet
            exact ⟨of_decide_eq_true hP, rfl⟩
          · cases hReq
      obtain ⟨hP, rfl⟩ := hPrevPos
      have hHybNe : (flags &&& FLAG_HYBRID_AH) ≠ 0 := bne_iff_ne.mp hHyb
      exact ⟨rfl, rfl, fun _ _ _ => rfl,
        fun h0 => absurd h0 hHybNe, fun _ _ => hP, fun h0 => absurd h0 hHybNe⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hHyb)] at h
      cases h

private theorem oa_quote_ok_facts
    {adp percProg : AccountView} {n maxAge maxConfBps curSlot curTs baseP feedPrice : UInt64}
    {flags : UInt8} {s s' : SvmState}
    (h : (if (flags &&& FLAG_HAS_QUOTE) != 0 then do
        SolanaM.require (n >= 6) Err.notEnoughAccountKeys
        let qFeed ← AccountView.nextCursor percProg
        SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
        let qType ← loadU8 (dataPtr adp) AdpOff.quoteFeedType
        let (qP, qC) ← parseOracleFeed qFeed
          (dataPtr adp + AdpOff.quoteFeed) (dataPtr adp + AdpOff.quoteFeedOwner)
          (dataPtr adp + AdpOff.quoteFeedId)
          qType ((flags &&& FLAG_PIN_QFID) != 0) false maxAge curSlot curTs
        let maxQC ← mulDiv64 qP maxConfBps BPS_DEN
        SolanaM.require (qC <= maxQC) OErr.feedWideConf
        let ratioP ← mulDiv64 baseP POS_SCALE qP
        SolanaM.require (ratioP > 0 && ratioP <= MAX_PRICE) PErr.invalidParams
        pure ratioP
      else pure baseP) s = .ok feedPrice s') :
    s' = s ∧ ((flags &&& FLAG_HAS_QUOTE) = 0 → feedPrice = baseP) := by
  by_cases hQ : ((flags &&& FLAG_HAS_QUOTE) != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hQ)] at h
    obtain ⟨_, _, hR1, h⟩ := step_bind h
    unfold SolanaM.require at hR1
    split at hR1
    · cases hR1
      obtain ⟨qF, s1, hNC, h⟩ := step_bind h
      obtain ⟨hS1, _⟩ := (nextCursor_ok_iff ..).mp hNC
      subst s1
      obtain ⟨_, _, hRaw, h⟩ := step_bind h
      cases hRaw
      obtain ⟨_, _, hR2, h⟩ := step_bind h
      unfold SolanaM.require at hR2
      split at hR2
      · cases hR2
        obtain ⟨qType, _, hQT, h⟩ := step_bind h
        cases hQT
        obtain ⟨⟨qP, qC⟩, s2, hPF, h⟩ := step_bind h
        dsimp only at h
        have hS2 : s2 = s := (parseOracleFeed_state_eq _ _ _ _ _ _ _ _ _ _).elim hPF
        subst s2
        obtain ⟨maxQC, s3, hM1, h⟩ := step_bind h
        have hS3 : s3 = s := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM1).2.2
        subst s3
        obtain ⟨_, _, hR3, h⟩ := step_bind h
        unfold SolanaM.require at hR3
        split at hR3
        · cases hR3
          obtain ⟨ratioP, s4, hM2, h⟩ := step_bind h
          have hS4 : s4 = s := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hM2).2.2
          subst s4
          obtain ⟨_, _, hR4, hRet⟩ := step_bind h
          unfold SolanaM.require at hR4
          split at hR4
          · cases hR4
            cases hRet
            exact ⟨rfl, fun h0 => absurd h0 (bne_iff_ne.mp hQ)⟩
          · cases hR4
        · cases hR3
      · cases hR2
    · cases hR1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hQ)] at h
    cases h
    exact ⟨rfl, fun _ => rfl⟩

private theorem oa_commitBasePublication_pres {aData newBaseId curSlot : UInt64} {s post : SvmState}
    (hAcc : ACC_MEM_LO.toNat ≤ (aData + AdpOff.lastValidBaseSlot).toNat)
    (hAcc2 : ACC_MEM_LO.toNat ≤ (aData + AdpOff.lastBaseId).toNat)
    (hNW1 : (aData + AdpOff.lastValidBaseSlot).toNat + 8 ≤ 2 ^ 64)
    (hNW2 : (aData + AdpOff.lastBaseId).toNat + 8 ≤ 2 ^ 64)
    (h : commitBasePublication aData newBaseId curSlot s = .ok () post) :
    post.cpiTrace = s.cpiTrace ∧
    ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = s.mem x := by
  unfold commitBasePublication at h
  by_cases hNz : (newBaseId != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hNz)] at h
    obtain ⟨_, s1, h1, h2⟩ := step_bind h
    have hP1 := storeU64_preserves_stack_and_cpiTrace hAcc hNW1 h1
    have hP2 := storeU64_preserves_stack_and_cpiTrace hAcc2 hNW2 h2
    refine ⟨hP2.1.trans hP1.1, fun x hx => (hP2.2 x hx).trans (hP1.2 x hx)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hNz)] at h
    cases h
    exact ⟨rfl, fun _ _ => rfl⟩

private theorem oa_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  cases h : m s with
  | ok a s1 => simp [Bind.bind, SolanaM.bind, h]
  | err e s1 => simp [Bind.bind, SolanaM.bind, h]

private theorem oa_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (Pure.pure a >>= f) = f a := rfl

private theorem oa_ite_bind {α β : Type} (p : Prop) [Decidable p]
    (t f : SolanaM α) (g : α → SolanaM β) :
    ((if p then t else f) >>= g) = (if p then t >>= g else f >>= g) := by
  split
  · rfl
  · rfl

private theorem crankCorePost_eq_seq
    (n : UInt64) (adp mkt feed oracAuthPda percProg : AccountView)
    (adpLen curSlot curTs maxAge maxConfBps : UInt64) (feedType flags : UInt8)
    (alphaBps prevEwma rawBaseP baseC : UInt64) (baseConfOk : Bool) :
    crankCorePost (n, adp, mkt, feed, oracAuthPda, percProg, adpLen, curSlot, curTs,
      maxAge, maxConfBps, feedType, flags, alphaBps, prevEwma, rawBaseP, baseC, baseConfOk) =
    ((if (flags &&& FLAG_HYBRID_AH) != 0 then
        prepareHybridBase adp mkt feed percProg adpLen curSlot feedType (rawBaseP > 0 && baseConfOk)
      else pure 0) >>= fun newBaseId =>
     (let aData := dataPtr adp
      let isHybrid := (flags &&& FLAG_HYBRID_AH) != 0
      let useEwma := alphaBps > 0 || isHybrid
      if rawBaseP > 0 && baseConfOk && (!isHybrid || newBaseId != 0) then do
        if useEwma then
          SolanaM.require (← AccountView.isWritable adp) Err.invalidAccountData
          let maxDevBps ← loadU64 aData AdpOff.ewmaMaxDevBps
          let clampedBase ← if maxDevBps > 0 && prevEwma > 0 then do
              let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
              if rawBaseP > prevEwma then
                let d := rawBaseP - prevEwma
                pure (if d > maxDev then prevEwma + maxDev else rawBaseP)
              else
                let d := prevEwma - rawBaseP
                pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawBaseP)
            else pure rawBaseP
          let nextEwma := ewmaBlendU64 prevEwma clampedBase alphaBps
          storeU64 aData AdpOff.ewmaPrice nextEwma
          pure nextEwma
        else pure rawBaseP
      else if isHybrid then do
        if rawBaseP == 0 then
          SolanaM.require (prevEwma > 0) OErr.feedStale
        else
          SolanaM.require (prevEwma > 0) OErr.feedWideConf
        pure prevEwma
      else SolanaM.fail OErr.feedWideConf) >>= fun baseP =>
     (if (flags &&& FLAG_HAS_QUOTE) != 0 then do
        SolanaM.require (n >= 6) Err.notEnoughAccountKeys
        let qFeed ← AccountView.nextCursor percProg
        SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
        let qType ← loadU8 (dataPtr adp) AdpOff.quoteFeedType
        let (qP, qC) ← parseOracleFeed qFeed
          (dataPtr adp + AdpOff.quoteFeed) (dataPtr adp + AdpOff.quoteFeedOwner)
          (dataPtr adp + AdpOff.quoteFeedId)
          qType ((flags &&& FLAG_PIN_QFID) != 0) false maxAge curSlot curTs
        let maxQC ← mulDiv64 qP maxConfBps BPS_DEN
        SolanaM.require (qC <= maxQC) OErr.feedWideConf
        let ratioP ← mulDiv64 baseP POS_SCALE qP
        SolanaM.require (ratioP > 0 && ratioP <= MAX_PRICE) PErr.invalidParams
        pure ratioP
      else pure baseP) >>= fun feedPrice => do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
      let mData := AccountView.dataPtr mkt
      SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
      let oldP ← loadU64 mData MktOff.markPrice
      let lastSlot ← loadU64 mData MktOff.lastOracleSlot
      let oiL ← loadU64 mData MktOff.oiLong
      let oiS ← loadU64 mData MktOff.oiShort
      let rL  ← loadU64 mData MktOff.rawBasisLong
      let rS  ← loadU64 mData MktOff.rawBasisShort
      let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
      let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
      let mktFundCfg ← loadU64 mData MktOff.fundingCfg
      let rawFundBps ← loadU64 (dataPtr adp) AdpOff.fundingBpsPerStep
      let (newP, fundSign,
          fundE6) ← computeCrankStep oldP feedPrice rawMaxMove rawFundBps mktFundCfg curSlot lastSlot isEmpty
      invokeOracleUpdate adp mkt oracAuthPda percProg newP fundSign fundE6
      commitBasePublication (dataPtr adp) newBaseId curSlot) := by
  unfold crankCorePost
  dsimp only
  simp only [oa_bind_assoc, oa_pure_bind, oa_ite_bind]

/-- **Promise 3 (`AdapterCrankGuardAndClamp`)**: directly ties `post.cpiTrace = [inv]`,
    the actual CPI payload `(cpiNewP, cpiFundE6)`, Hybrid AH horizon enforcement, loaded-market
    clamp, empty-market snap, and single-leg Custom EWMA convexity to `adapterDispatchWith`! -/
theorem adapterCrankGuardAndClamp_proved : AdapterCrankGuardAndClamp := by
  intro c pid ms sg ix cpiH post hB hPos hOp1 hOk
  have hD := dispatch_with_eq_op (pid := pid) (cpiH := cpiH) hB hPos
  simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
  unfold adapterDispatchWith at hOk
  rw [hD, handleCrank_eq_pre_bind_post] at hOk
  obtain ⟨r, u, hPre, hPost0⟩ := step_bind hOk
  obtain ⟨adp, mkt, feed, oracPda, percProg, rest, curTs, rawBaseP, baseC, baseConfOk, rfl,
    ⟨hnd0, hnd1, hnd2, hnd3, hnd4⟩, hUSp, hUTr, hUMem, hREq,
    hAdpOwn, hAdpVSz, hAdpMag, hPercPin, hMktPin, hFeedPin, hFeedOwn, hPyth, hCust⟩ :=
    crankCorePre_ok_facts hB hPre
  rw [hREq, crankCorePost_eq_seq] at hPost0
  have hI0 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (j := 0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (j := 1) (by simp) hnd1
  have hI2 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (j := 2) (by simp) hnd2
  have hI3 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (j := 3) (by simp) hnd3
  have hI4 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
    sg ix pid hB (j := 4) (by simp) hnd4
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hI0 hI1 hI2 hI3 hI4
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hPad2 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have hAdpSzCases : (c.acctOrEmpty adp.key).data.size = 312 ∨
      (c.acctOrEmpty adp.key).data.size = 328 :=
    validAdapterSize_cases (by
      have := hI0.2.1
      omega) hAdpVSz
  have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) (by omega)
  have hD1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) (by omega)
  have hO1 := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) (by omega)
  have hD2 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hK4 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO
    (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4) (by omega)
  have hSpLt : u.stackSp.toNat < ACC_MEM_LO.toNat := by
    rw [hUSp]
    decide
  -- Step 1: `newBaseId` (`prepareHybridBase` if hybrid, else `0`)
  obtain ⟨newBaseId, s1, hNewId, hPost1⟩ := step_bind hPost0
  have hHybStep :
      s1 = u ∧
      ((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH ≠ 0 →
        (c.acctOrEmpty adp.key).data.size = AdpOff.hybridSize.toNat ∧
        ((newBaseId ≠ 0 ∧ 0 < rawBaseP ∧ baseConfOk = true ∧
          ∃ pubId : UInt64, pubId ≠ 0xffffffffffffffff ∧
            u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId) < pubId + 1 ∧
            ( (readAdapter (c.acctOrEmpty adp.key).data).feedType = FEED_CUSTOM →
              pubId = u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot))) ∨
         (newBaseId = 0 ∧
          u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId) ≠ 0 ∧
          u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot) ≤ c.slot ∧
          c.slot - u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot) ≤
            u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.maxStaleness)))) := by
    by_cases hH : (((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) != 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hH)] at hNewId
      obtain ⟨hS1Eq, hSzEq, hDisj⟩ := oa_prepareHybridBase_ok_facts hNewId
      have hAdp328 : (c.acctOrEmpty adp.key).data.size = AdpOff.hybridSize.toNat := by
        have hT := congrArg UInt64.toNat hSzEq
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := hI0.2.1
          omega)] at hT
        exact hT
      refine ⟨hS1Eq, fun _ => ⟨hAdp328, ?_⟩⟩
      rcases hDisj with ⟨hNz, hBV, pubId, hNeMax, hLtId, _, hPubC⟩ | ⟨h0, hNz, hSl, hHor⟩
      · exact Or.inl ⟨hNz, of_decide_eq_true (Bool.and_eq_true_iff.mp hBV).1,
          (Bool.and_eq_true_iff.mp hBV).2, pubId, hNeMax, hLtId, hPubC⟩
      · exact Or.inr ⟨h0, hNz, hSl, hHor⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hH)] at hNewId
      cases hNewId
      exact ⟨rfl, fun hNe => False.elim (hH (bne_iff_ne.mpr hNe))⟩
  obtain ⟨hS1Eq, hHybPre⟩ := hHybStep
  subst s1
  -- Step 2: `baseP`
  obtain ⟨baseP, s2, hBaseP, hPost2⟩ := step_bind hPost1
  have hEwmaOff : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaPrice).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c
        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 + 296 := by
    rw [UInt64.toNat_add, hD0, show AdpOff.ewmaPrice.toNat = 296 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hS2Sp, hS2Tr, hS2Fr, hNoHybLive, hHybCarryPos, hBaseEwma⟩ :=
    oa_baseP_ok_facts hSpLt (by omega) hBaseP
  -- Step 3: `feedPrice` (quote leg)
  obtain ⟨feedPrice, s3, hQuote, hPost⟩ := step_bind hPost2
  obtain ⟨hS3Eq, hNoQuoteEq⟩ := oa_quote_ok_facts hQuote
  subst s3
  -- `s2` agrees with `serializeTx` on every byte outside `adp.data + 296` (hence on all of `mkt`, `feed`, `percProg`!)
  have hDj01 := serializeTx_nonDup_disj_slots c
    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd1
  have hDj03 := serializeTx_nonDup_disj_slots c
    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd3
  have hDj04 := serializeTx_nonDup_disj_slots c
    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (by simp) (by simp) (by decide) hnd0 hnd4
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hDj01 hDj03 hDj04
  have hS2MktMem : ∀ x : UInt64,
      (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat +
        88 + (c.acctOrEmpty mkt.key).data.size →
      s2.mem x = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem x := by
    intro x hLo hHi
    exact (hS2Fr x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hEwmaOff] at hIn
      rcases hDj01 with h1 | h2
      · omega
      · omega).trans (hUMem x (by omega))
  have hS2PercMem : ∀ x : UInt64,
      (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4).toNat + 88 →
      s2.mem x = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).mem x := by
    intro x hLo hHi
    exact (hS2Fr x (by omega) fun hIn => by
      unfold inSpanNat at hIn
      rw [hEwmaOff] at hIn
      rcases hDj04 with h1 | h2
      · omega
      · omega).trans (hUMem x (by omega))
  -- Step 4: market checks & loads on `s2`
  obtain ⟨bMktOwn, sA, hMOwn, hPost⟩ := step_bind hPost
  obtain ⟨hMOwnIff, hSA⟩ := (pubkeyEq_ok_iff ..).mp hMOwn
  subst sA
  obtain ⟨_, _, hRMOwn, hPost⟩ := step_bind hPost
  unfold SolanaM.require at hRMOwn
  split at hRMOwn
  · rename_i hMOwnT
    cases hRMOwn
    have hMktOwn : (c.acctOrEmpty mkt.key).owner = percProg.key := by
      have hPkEq := of_decide_eq_true (hMOwnT ▸ hMOwnIff).symm
      have h1 : readPubkey s2 (ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1)) =
          readPubkey (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid)
            (ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1)) :=
        readPubkey_eq_of_inSpanNat (by omega) fun x hx =>
          hS2MktMem x (by unfold inSpanNat at hx
                          omega) (by unfold inSpanNat at hx
                                     omega)
      have h2 : readPubkey s2 (keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4)) =
          readPubkey (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid)
            (keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4)) :=
        readPubkey_eq_of_inSpanNat (by omega) fun x hx =>
          hS2PercMem x (by unfold inSpanNat at hx
                           omega) (by unfold inSpanNat at hx
                                      omega)
      rw [h1, h2, hI1.2.2.2.2.1, hI4.2.2.2.1] at hPkEq
      exact hPkEq
    obtain ⟨mLen, _, hMLen, hPost⟩ := step_bind hPost
    cases hMLen
    obtain ⟨_, _, hRMLen, hPost⟩ := step_bind hPost
    unfold SolanaM.require at hRMLen
    split at hRMLen
    · rename_i hMSzEq
      cases hRMLen
      have hMktSz : (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have h1 : s2.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset) =
            (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
              (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset) :=
          readU64_eq_of_inSpanNat (by omega) fun x hx =>
            hS2MktMem x (by unfold inSpanNat at hx
                            omega) (by unfold inSpanNat at hx
                                       omega)
        have hEq := beq_iff_eq.mp hMSzEq
        rw [h1, hI1.2.2.2.2.2.2.1] at hEq
        have hT := congrArg UInt64.toNat hEq
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := hI1.2.1
          omega)] at hT
        exact hT
      have h464 : MktOff.size.toNat = 464 := rfl
      have hMktOff : ∀ off : Nat, off + 8 ≤ 464 →
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + UInt64.ofNat off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat + 88 + off := fun off ho => by
        rw [UInt64.toNat_add, hD1, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hMktR64 : ∀ off : Nat, off + 8 ≤ 464 →
          s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + UInt64.ofNat off) =
          byteArrayReadU64 (c.acctOrEmpty mkt.key).data off := fun off ho => by
        have h1 : s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + UInt64.ofNat off) =
            (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
              (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + UInt64.ofNat off) :=
          readU64_eq_of_inSpanNat (by
            rw [hMktOff off ho]
            omega) fun x hx =>
            hS2MktMem x (by unfold inSpanNat at hx
                            rw [hMktOff off ho] at hx
                            omega) (by unfold inSpanNat at hx
                                       rw [hMktOff off ho] at hx
                                       omega)
        have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
          sg ix pid hB (j := 1) (by simp) hnd1 off (by
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
            omega)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
        exact h1.trans h2
      obtain ⟨mMag, _, hMMagL, hPost⟩ := step_bind hPost
      cases hMMagL
      obtain ⟨_, _, hRMMag, hPost⟩ := step_bind hPost
      unfold SolanaM.require at hRMMag
      split at hRMMag
      · rename_i hMMagEq
        cases hRMMag
        have hMktMag : byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat =
            MAGIC_MARKET := by
          have h1 : s2.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.magic) =
              (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU32
                (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.magic) :=
            readU32_eq_of_inSpanNat (by
              rw [show MktOff.magic = UInt64.ofNat 0 from rfl, hMktOff 0 (by decide)]
              omega)
              fun x hx => hS2MktMem x (by
                unfold inSpanNat at hx
                rw [show MktOff.magic = UInt64.ofNat 0 from rfl, hMktOff 0 (by decide)] at hx
                omega) (by
                unfold inSpanNat at hx
                rw [show MktOff.magic = UInt64.ofNat 0 from rfl, hMktOff 0 (by decide)] at hx
                omega)
          have h2 := serializeTx_slot_readU32 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
            sg ix pid hB (j := 1) (by simp) hnd1 0 (by
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
              decide)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
          simpa [MktOff.magic] using (h1.trans h2).symm.trans (beq_iff_eq.mp hMMagEq)
        -- Step 5: market field loads + `computeCrankStep` + `invokeOracleUpdate` + `commitBasePublication`
        obtain ⟨oldP, _, hL1, hPost⟩ := step_bind hPost
        cases hL1
        obtain ⟨lastSlot, _, hL2, hPost⟩ := step_bind hPost
        cases hL2
        obtain ⟨oiL, _, hL3, hPost⟩ := step_bind hPost
        cases hL3
        obtain ⟨oiS, _, hL4, hPost⟩ := step_bind hPost
        cases hL4
        obtain ⟨rL, _, hL5, hPost⟩ := step_bind hPost
        cases hL5
        obtain ⟨rS, _, hL6, hPost⟩ := step_bind hPost
        cases hL6
        obtain ⟨rawMaxMove, _, hL7, hPost⟩ := step_bind hPost
        cases hL7
        obtain ⟨mktFundCfg, _, hL8, hPost⟩ := step_bind hPost
        cases hL8
        obtain ⟨rawFundBps, _, hL9, hPost⟩ := step_bind hPost
        cases hL9
        obtain ⟨⟨newP, fundSign, fundE6⟩, sStep, hStep, hPost⟩ := step_bind hPost
        dsimp only at hPost
        obtain ⟨hSStep, hEmpStep, hLoadStep⟩ := oa_computeCrankStep_ok_facts hStep
        subst sStep
        obtain ⟨_, sCpi, hCpi, hCommit⟩ := step_bind hPost
        have hS2SpEq : s2.stackSp = STACK_MEM_HI - 40 := hS2Sp.trans hUSp
        have hS2TrEq : s2.cpiTrace = [] := hS2Tr.trans hUTr
        have hMktDLN : (s2.readU64 (accPtr ACC_MEM_LO
            (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset)).toNat =
            (c.acctOrEmpty mkt.key).data.size := by
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 +
              ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1).toNat + 80 :=
            u64_add_toNat_noWrap (by omega)
          have hEq : s2.readU64 (accPtr ACC_MEM_LO
              (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1 + ABI.accDataLenOffset) =
              UInt64.ofNat (c.acctOrEmpty mkt.key).data.size :=
            (readU64_eq_of_inSpanNat (by omega) fun x hx =>
              hS2MktMem x (by unfold inSpanNat at hx
                              omega) (by unfold inSpanNat at hx
                                         omega)).trans hI1.2.2.2.2.2.2.1
          rw [hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hPdaDLN : (s2.readU64 (accPtr ACC_MEM_LO
            (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 3 + ABI.accDataLenOffset)).toNat =
            (c.acctOrEmpty oracPda.key).data.size := by
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 3 +
              ABI.accDataLenOffset).toNat =
              (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 3).toNat + 80 :=
            u64_add_toNat_noWrap (by omega)
          have hEq : s2.readU64 (accPtr ACC_MEM_LO
              (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 3 + ABI.accDataLenOffset) =
              UInt64.ofNat (c.acctOrEmpty oracPda.key).data.size :=
            (readU64_eq_of_inSpanNat (by omega) fun x hx =>
              (hS2Fr x (by unfold inSpanNat at hx
                           omega) fun hIn => by
                unfold inSpanNat at hx hIn
                rw [hEwmaOff] at hIn
                rcases hDj03 with h1 | h2
                · omega
                · omega).trans (hUMem x (by unfold inSpanNat at hx
                                            omega))).trans hI3.2.2.2.2.2.2.1
          rw [hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        obtain ⟨inv, hTrCpi, hMLen, hDLen, hPtrEq, _, hOpCpi, hNewPCpi, _, hFundCpi⟩ :=
          oa_invokeOracleUpdate_ok_payload (by
            rw [hS2SpEq]
            decide) (by
            rw [hS2SpEq]
            decide) hS2TrEq (by omega) (by rw [hMktDLN]
                                           omega) (by omega) (by rw [hPdaDLN]
                                                                 omega) hCpi
        have hComNW1 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 + 312 := by
          rw [UInt64.toNat_add, hD0, show AdpOff.lastValidBaseSlot.toNat = 312 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hComNW2 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 + 320 := by
          rw [UInt64.toNat_add, hD0, show AdpOff.lastBaseId.toNat = 320 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        obtain ⟨hPostTr, hPostStack⟩ := oa_commitBasePublication_pres
          (by omega) (by omega) (by omega) (by omega) hCommit
        have hPostOp : post.readU8 inv.dataPtr = IxOp.updateOracle := by
          have h1 : post.mem inv.dataPtr = sCpi.mem inv.dataPtr :=
            hPostStack inv.dataPtr (by
              rw [hPtrEq, hS2SpEq]
              decide)
          exact h1.trans hOpCpi
        have hPostNewP : post.readU64 (inv.dataPtr + 1) = newP :=
          (readU64_eq_of_inSpanNat (by
            rw [hPtrEq, hS2SpEq]
            decide) fun x hx => hPostStack x (by
              unfold inSpanNat at hx
              rw [hPtrEq, hS2SpEq] at hx
              have : (STACK_MEM_HI - 40 - 280 + 184 + 1).toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
              omega)).trans hNewPCpi
        have hPostFund : post.readU64 (inv.dataPtr + 10) = fundE6 :=
          (readU64_eq_of_inSpanNat (by
            rw [hPtrEq, hS2SpEq]
            decide) fun x hx => hPostStack x (by
              unfold inSpanNat at hx
              rw [hPtrEq, hS2SpEq] at hx
              have : (STACK_MEM_HI - 40 - 280 + 184 + 10).toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
              omega)).trans hFundCpi
        have hOldEq : s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.markPrice) =
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.markPrice.toNat :=
          hMktR64 80 (by decide)
        have hLastEq : s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.lastOracleSlot) =
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.lastOracleSlot.toNat :=
          hMktR64 88 (by decide)
        have hMMoveEq : s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.maxMoveBps) =
            byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxMoveBps.toNat :=
          hMktR64 160 (by decide)
        have hEmpEq :
            (s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.oiLong) == 0 &&
             s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.oiShort) == 0 &&
             s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.rawBasisLong) == 0 &&
             s2.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
              (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.rawBasisShort) == 0) =
            (byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiLong.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.oiShort.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisLong.toNat == 0 &&
             byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.rawBasisShort.toNat == 0) := by
          rw [show MktOff.oiLong = UInt64.ofNat 208 from rfl, hMktR64 208 (by decide),
            show MktOff.oiShort = UInt64.ofNat 216 from rfl, hMktR64 216 (by decide),
            show MktOff.rawBasisLong = UInt64.ofNat 224 from rfl, hMktR64 224 (by decide),
            show MktOff.rawBasisShort = UInt64.ofNat 232 from rfl, hMktR64 232 (by decide)]
          rfl
        refine ⟨adp, mkt, feed, oracPda, percProg, rest, inv, rfl,
          hAdpOwn, hAdpVSz, hAdpMag, hPercPin, hMktPin, hFeedPin, hFeedOwn,
          hMktOwn, hMktSz, hMktMag, hPyth,
          fun hC hNH => by
            obtain ⟨hFSz, hFM, hPub, hAge, hPPos, hPMax, _, hBCIff⟩ := hCust hC (Or.inl hNH)
            exact ⟨hFSz, hFM, hPub, hAge, hPPos, hPMax, hBCIff.mp (hNoHybLive hNH).2⟩,
          fun hHyb => by
            obtain ⟨hSz328, hDisj⟩ := hHybPre hHyb
            have h328 : AdpOff.hybridSize.toNat = 328 := rfl
            have hULvb : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot) =
                (readAdapter (c.acctOrEmpty adp.key).data).lastValidBaseSlot := by
              have h1 : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot) =
                  (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
                    (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastValidBaseSlot) :=
                readU64_eq_of_inSpanNat (by omega) fun x hx =>
                  hUMem x (by unfold inSpanNat at hx
                              omega)
              have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
                sg ix pid hB (j := 0) (by simp) hnd0 312 (by
                  simp only [List.getElem_cons_zero]
                  omega)
              simp only [List.getElem_cons_zero] at h2
              exact h1.trans (by rw [show AdpOff.lastValidBaseSlot = UInt64.ofNat 312 from rfl]
                                 exact h2)
            have hULid : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId) =
                (readAdapter (c.acctOrEmpty adp.key).data).lastBaseId := by
              have h1 : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId) =
                  (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
                    (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.lastBaseId) :=
                readU64_eq_of_inSpanNat (by omega) fun x hx =>
                  hUMem x (by unfold inSpanNat at hx
                              omega)
              have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
                sg ix pid hB (j := 0) (by simp) hnd0 320 (by
                  simp only [List.getElem_cons_zero]
                  omega)
              simp only [List.getElem_cons_zero] at h2
              exact h1.trans (by rw [show AdpOff.lastBaseId = UInt64.ofNat 320 from rfl]
                                 exact h2)
            refine ⟨hSz328, ?_⟩
            rcases hDisj with ⟨_, hPosRaw, hBCT, pubId, hNeMax, hLtId, hPubC⟩ | ⟨h0, hNz, hSl, hHor⟩
            · refine Or.inl ⟨fun hC => ?_, fun _ => ⟨pubId, hNeMax, hULid ▸ hLtId⟩⟩
              obtain ⟨hFSz, hFM, hPub, hAge, hPPos, hPMax, _, hBCIff⟩ := hCust hC (Or.inr hPosRaw)
              have hFSz32 : FeedOff.size.toNat = 32 := rfl
              have hFSlEq : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
                  (readCustomFeed (c.acctOrEmpty feed.key).data).publishSlot := by
                have h24 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot).toNat =
                    (accPtr ACC_MEM_LO (txAccSpecs c
                      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2).toNat + 88 + 24 := by
                  rw [UInt64.toNat_add, hD2, show FeedOff.publishSlot.toNat = 24 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have h1 : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
                    (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
                      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) :=
                  readU64_eq_of_inSpanNat (by omega) fun x hx =>
                    hUMem x (by unfold inSpanNat at hx
                                omega)
                have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
                  sg ix pid hB (j := 2) (by simp) hnd2 24 (by
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                    omega)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
                exact h1.trans (by rw [show FeedOff.publishSlot = UInt64.ofNat 24 from rfl]
                                   exact h2)
              have hPubEq : pubId = (readCustomFeed (c.acctOrEmpty feed.key).data).publishSlot :=
                hFSlEq ▸ hPubC hC
              exact ⟨hFSz, hFM, hPubEq ▸ hNeMax, hPubEq ▸ hULid ▸ hLtId,
                hPub, hAge, hPPos, hPMax, hBCIff.mp hBCT⟩
            · have hUMktStale : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.maxStaleness) =
                  byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.maxStaleness.toNat := by
                have h1 : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.maxStaleness) =
                    (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
                      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1) + MktOff.maxStaleness) :=
                  readU64_eq_of_inSpanNat (by
                    rw [show MktOff.maxStaleness = UInt64.ofNat 112 from rfl, hMktOff 112 (by decide)]
                    omega) fun x hx => hUMem x (by
                      unfold inSpanNat at hx
                      rw [show MktOff.maxStaleness = UInt64.ofNat 112 from rfl, hMktOff 112 (by decide)] at hx
                      omega)
                have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
                  sg ix pid hB (j := 1) (by simp) hnd1 112 (by
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero, hMktSz]
                    decide)
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
                exact h1.trans (by rw [show MktOff.maxStaleness = UInt64.ofNat 112 from rfl]
                                   exact h2)
              exact Or.inr ⟨hULid ▸ hNz, hULvb ▸ hSl, hULvb ▸ hUMktStale ▸ hHor, hHybCarryPos hHyb h0⟩,
          hPostTr.trans hTrCpi, hDLen, hMLen, hPostOp,
          fun hEmp => by
            rw [hPostFund]
            exact (hEmpStep (hEmpEq ▸ hEmp)).2,
          fun hNotEmp hOld1 hNW => by
            rw [hPostNewP, hPostFund]
            have hL := hLoadStep (hEmpEq ▸ hNotEmp) (hOldEq.symm ▸ hOld1)
              (by rw [hOldEq, hLastEq, hMMoveEq]
                  exact hNW)
            simpa [hOldEq, hLastEq, hMMoveEq] using hL,
          fun hEmp hC hNH hNQ hAlphaPos hDev0 hPrevPos hPrevMax => by
            obtain ⟨_, _, _, _, _, hFMax, hRawEq, _⟩ := hCust hC (Or.inl hNH)
            have hDevEq : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaMaxDevBps) =
                (readAdapter (c.acctOrEmpty adp.key).data).ewmaMaxDevBps := by
              have h304 : (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaMaxDevBps).toNat =
                  (accPtr ACC_MEM_LO (txAccSpecs c
                    (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 + 304 := by
                rw [UInt64.toNat_add, hD0, show AdpOff.ewmaMaxDevBps.toNat = 304 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have h1 : u.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                  (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaMaxDevBps) =
                  (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64
                    (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
                      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaMaxDevBps) :=
                readU64_eq_of_inSpanNat (by omega) fun x hx =>
                  hUMem x (by unfold inSpanNat at hx
                              omega)
              have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
                sg ix pid hB (j := 0) (by simp) hnd0 304 (by
                  simp only [List.getElem_cons_zero]
                  omega)
              simp only [List.getElem_cons_zero] at h2
              exact h1.trans (by rw [show AdpOff.ewmaMaxDevBps = UInt64.ofNat 304 from rfl]
                                 exact h2)
            have hNewEq : post.readU64 (inv.dataPtr + 1) =
                ewmaBlendU64 (readAdapter (c.acctOrEmpty adp.key).data).ewmaPrice
                  (readCustomFeed (c.acctOrEmpty feed.key).data).price
                  (readAdapter (c.acctOrEmpty adp.key).data).ewmaAlphaBps := by
              rw [hPostNewP, (hEmpStep (hEmpEq ▸ hEmp)).1, hNoQuoteEq hNQ,
                hBaseEwma hNH hAlphaPos (hDevEq.trans hDev0), hRawEq]
            rw [hNewEq]
            exact ewmaBlendU64_bounds _ _ _ hPrevMax hFMax hPrevPos⟩
      · cases hRMMag
    · cases hRMLen
  · cases hRMOwn

end Percolator.Oracles.Proofs
