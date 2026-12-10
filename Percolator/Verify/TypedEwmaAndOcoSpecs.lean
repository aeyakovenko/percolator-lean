/-
Percolator.Verify.TypedEwmaAndOcoSpecs — handler proofs on compiled SolanaM terms.
Kernel only: [propext, Classical.choice, Quot.sound], no custom axioms, no admitted goals.
-/
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.SymExec
import Percolator.EwmaOracle
import Percolator.LimitMatcher
namespace Percolator.Verify.TypedEwmaAndOcoSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable
  requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Input LeanSVM.CPI LeanSVM.Math
open Percolator Percolator.LimitMatcher Percolator.EwmaOracle Percolator.OracleAdapter Percolator.Verify

private theorem zeroed {op : UInt64} {s s' : SvmState} (hNW : op.toNat + 80 < 2 ^ 64)
    (h : zeroWords op 0 (BookOff.orderStride >>> 3) s = .ok () s') :
    (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
      s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0 := by
  have hz (x : UInt64) (h1 : op.toNat ≤ x.toNat) (h2 : x.toNat < op.toNat + 80) : s'.mem x = 0 :=
    (zeroWords_exact op 0 (BookOff.orderStride >>> 3) s s' (show op.toNat + 0 + 10 * 8 < 2 ^ 64 by omega) h).2.1 x
      (show op.toNat + 0 ≤ x.toNat by omega) (show x.toNat < op.toNat + 0 + 10 * 8 by omega)
  have a : (op + OrdOff.active).toNat = op.toNat + 0 := u64_add_toNat_noWrap (show op.toNat + 0 < _ by omega)
  have r : (op + OrdOff.remainingQty).toNat = op.toNat + 32 := u64_add_toNat_noWrap (show _ + 32 < _ by omega)
  exact ⟨hz, hz _ (by omega) (by omega), readU64_of_mem_zero s' _ (by omega) fun x _ _ => hz x (by omega) (by omega)⟩

theorem limitMatcher_oco_cancel_clears_slot (input : Ptr) (s s' : SvmState)
    (h : handleCancelOrder input s = .ok () s') :
    ∃ (ctx owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slot : UInt64),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (AccountView.keyPtr owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧ slot = (s.readU8 (ix.ptr + 1)).toUInt64 ∧
      slot < MAX_ORDERS ∧ ((orderPtrAt (AccountView.dataPtr ctx) slot).toNat + 80 < 2 ^ 64 →
        let op := orderPtrAt (AccountView.dataPtr ctx) slot
        (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
        s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0) := by
  unfold handleCancelOrder at h
  svm_symexec h
  refine ⟨_, _, _, _, _, hparse, hreq_1, hreq_6, rfl, hreq_7, fun hNW => ?_⟩
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals exact zeroed hNW hzero

private def PriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧
      (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧ (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨
    next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧ (next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)))

/-- `mulDiv64` under a local name (equal by `rfl`), so `svm_symexec` steps over the divisions without stack room. -/
private def md (a b c : UInt64) : SolanaM UInt64 :=
  mulDiv64 a b c

/-- The live-feed arm of `handleCrank` after `parseOracleFeed`, with the CPI and stores abstracted as `k`. -/
private def liveK {β : Type} (d mData curMark lastSlot rawMaxMove curSlot maxAllowed maxConfBps rawP rawC : UInt64)
    (isEmpty : Bool) (k : UInt64 → SolanaM β) : SolanaM β := do
  let liveConfOk : Bool ← if rawP > 0 then do
      let maxC ← md rawP maxConfBps BPS_DEN
      pure (rawC <= maxC)
    else pure false
  let nextMark ← if rawP > 0 && liveConfOk then
      pure (computeSettleStepU64 curMark (if rawP < BPS_DEN then BPS_DEN else rawP) maxAllowed isEmpty)
    else if isEmpty then
      pure curMark
    else do
      let premBiased ← loadU64 mData MktOff.premiumEwma
      if premBiased == 0 || premBiased == PREM_ZERO then
        pure curMark
      else
        let premUp := premBiased > PREM_ZERO
        let premMag := if premUp then premBiased - PREM_ZERO else PREM_ZERO - premBiased
        let premClamped := if premMag < rawMaxMove * 100 then premMag else rawMaxMove * 100
        let decaySlots ← loadU64 d EwoOff.decaySlots
        let horizon ← loadU64 d EwoOff.markHorizonSlots
        let dtRaw := if curSlot > lastSlot then curSlot - lastSlot else 0
        let step1 ← md curMark premClamped POS_SCALE
        let rawNudge ← md step1 (if dtRaw < decaySlots then dtRaw else decaySlots) horizon
        let nudge := if rawNudge < maxAllowed then rawNudge else maxAllowed
        if premUp then
          pure (if curMark + nudge <= MAX_PRICE then curMark + nudge else MAX_PRICE)
        else
          pure (if curMark > nudge + BPS_DEN then curMark - nudge else BPS_DEN)
  if !(rawP > 0 && liveConfOk) && !isEmpty then
    SolanaM.require (nextMark != curMark) OErr.feedStale
  k nextMark

private theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

private theorem liveK_split {β : Type} {d m c l r sl mx cb rp rc : UInt64} {e : Bool} {k : UInt64 → SolanaM β}
    {s s' : SvmState} {x : β} (h : liveK d m c l r sl mx cb rp rc e k s = .ok x s') :
    ∃ nm sB, liveK d m c l r sl mx cb rp rc e pure s = .ok nm sB ∧ k nm sB = .ok x s' := by
  have eq : liveK d m c l r sl mx cb rp rc e k = liveK d m c l r sl mx cb rp rc e pure >>= k := by
    unfold liveK
    simp only [bind_assoc, pure_bind, ite_bind']
  rw [eq] at h
  exact step_bind h

private abbrev Readback (s' sC : SvmState) (d next slot : UInt64) : Prop :=
  s'.readU64 (d + EwoOff.ewmaPrice) = next ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = slot ∧
  s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
  readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
  readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
  (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨ s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)

/-- The crank's run from `s`: every state is the output of a compiled step (clock, `mulDiv64`, feed
    parse, live pricing, CPI) and `sC` is the CPI's post-state, which `s'` extends by the crank's stores. -/
private abbrev CrankOut (s s' : SvmState) (cfg mkt live ewo perc : AccountView) (st : UInt8) (sC : SvmState) : Prop :=
  let d := AccountView.dataPtr cfg
  let m := AccountView.dataPtr mkt
  ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB : SvmState),
    getClockSlotAndTs s = .ok (curSlot, curTs) sClk ∧
    let curMark := sClk.readU64 (m + MktOff.markPrice)
    let lastSlot := sClk.readU64 (m + MktOff.lastOracleSlot)
    let rawMax := sClk.readU64 (m + MktOff.maxMoveBps)
    let isEmpty := sClk.readU64 (m + MktOff.oiLong) == 0 && sClk.readU64 (m + MktOff.oiShort) == 0 &&
      sClk.readU64 (m + MktOff.rawBasisLong) == 0 && sClk.readU64 (m + MktOff.rawBasisShort) == 0
    let eff := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax
    mulDiv64 curMark eff BPS_DEN sClk = .ok maxAllowed sMd ∧
    (8 ≤ sClk.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧
    PriceStep curMark nextMark maxAllowed isEmpty ∧
    cpiUpdateOracle cfg mkt ewo perc nextMark (sMd.readU8 (d + EwoOff.pdaBump)) sB = .ok () sC ∧
    Readback s' sC d nextMark curSlot ∧
    ((st == STATE_SETTLING) = true ∧ sB = sMd ∧
        nextMark = computeSettleStepU64 curMark (sMd.readU64 (d + EwoOff.settledPrice)) maxAllowed isEmpty ∨
      (st == STATE_SETTLING) = false ∧ ∃ (rawP rawC : UInt64) (sF : SvmState),
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
            (sMd.readU8 (d + EwoOff.feedKind)) (sMd.readU8 (d + EwoOff.flags) &&& FLAG_PIN_LIVE_FID != 0) true
            (sMd.readU64 (d + EwoOff.maxFeedAge)) curSlot curTs sMd = .ok (rawP, rawC) sF ∧
          liveK d m curMark lastSlot rawMax curSlot maxAllowed (sMd.readU64 (d + EwoOff.maxConfBps)) rawP rawC
            isEmpty pure sF = .ok nextMark sB)

private theorem settleStep (cur target step : UInt64) (empty : Bool) :
    PriceStep cur (computeSettleStepU64 cur target step empty) step empty :=
  Or.inl ⟨target, rfl, fun h => by simp [computeSettleStepU64, h], fun h hg => by
    simp [computeSettleStepU64, h, hg], fun h hg => by simp [computeSettleStepU64, h, hg]⟩

private theorem minLe (a b : UInt64) : (if a < b then a else b).toNat ≤ b.toNat := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]

private theorem md_step {β : Type} {a b c : UInt64} {f : UInt64 → SolanaM β} {s s' : SvmState} {r : β}
    (h : (md a b c >>= f) s = .ok r s') : ∃ q s₁, md a b c s = .ok q s₁ ∧ f q s₁ = .ok r s' :=
  step_bind h

private theorem stores {d next slot : UInt64} {sC s' : SvmState} (hD : d.toNat + 368 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot) sC = .ok () s') :
    Readback s' sC d next slot := by
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> svm_frame_close

private theorem storesT {d next slot : UInt64} {c : Bool} {sC s' : SvmState} (hD : d.toNat + 368 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot >>= fun _ =>
      if c = true then storeU8 d EwoOff.state STATE_TERMINATED else pure ()) sC = .ok () s') :
    Readback s' sC d next slot := by
  svm_symexec +split h
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | svm_frame_close | exact Or.inl (by svm_frame_close) | exact Or.inr (by svm_frame_close)

theorem ewmaOracle_crank_price_clamp_and_horizon (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkt live ewo perc : AccountView)
      (st : UInt8),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok ewo s ∧ AccountView.nextCursor ewo s = .ok perc s ∧
      let d := AccountView.dataPtr cfg
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
      s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧ (st == STATE_LIVE || st == STATE_SETTLING) = true ∧
      st = s.readU8 (d + EwoOff.state) ∧ readPubkey s (AccountView.keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr perc) ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (d.toNat + 368 ≤ 2 ^ 64 → ∃ sC, CrankOut s s' cfg mkt live ewo perc st sC) := by
  unfold EwmaOracle.handleCrank at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_2, hreq_3, hreq_4,
    hreq_5, by simpa using hreq_6, rfl, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, fun hD => ?_⟩
  obtain ⟨⟨curSlot, curTs⟩, sClk, hClk, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxAllowed, sMd, hMd, h⟩ := step_bind h
  have quot (h8 : 8 ≤ sClk.stackSp.toNat) := (mulDiv64_ok_spec _ _ _ _ _ _ h8 hMd).2.1
  svm_symexec +split h
  · obtain ⟨_, sC, hC, h⟩ := step_bind h
    exact ⟨sC, _, _, _, _, sClk, sMd, sMd, hClk, hMd, quot, settleStep .., hC, storesT hD h,
      Or.inl ⟨by simpa using hc, rfl, rfl⟩⟩
  · obtain ⟨⟨rawP, rawC⟩, sF, hF, h⟩ := step_bind h
    svm_symexec h 1
    obtain ⟨nm, sB, hL, h⟩ := liveK_split (k := fun nextMark => do
        cpiUpdateOracle _ _ _ _ nextMark _
        storeU64 _ EwoOff.ewmaPrice nextMark
        storeU64 _ EwoOff.lastCrankSlot curSlot) h
    obtain ⟨_, sC, hC, h⟩ := step_bind h
    refine ⟨sC, _, _, _, _, sClk, sMd, sB, hClk, hMd, quot, ?_, hC, stores hD h,
      Or.inr ⟨by simpa using hc, _, _, _, hF, hL⟩⟩
    unfold liveK at hL
    svm_symexec +split hL using [md_step]
    all_goals
      subst hret
      first
        | exact settleStep ..
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr ⟨_, minLe _ _, Or.inl rfl⟩)
        | exact Or.inr (Or.inr ⟨_, minLe _ _, Or.inr rfl⟩)

theorem ewmaOracle_init_pins_authorities (input : Ptr) (s s' : SvmState)
    (h : handleInitEwmaOracle input s = .ok () s') :
    ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64) (mode : UInt8)
      (s1 : SvmState),
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ s.readU32 (AccountView.dataPtr cfg + EwoOff.magic) = 0 ∧
      s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧ readPubkey s (AccountView.keyPtr perc) ≠ readPubkey s progId ∧
      mode = s.readU8 (ix.ptr + 2) ∧ verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧
      readPubkey s1 (AccountView.ownerPtr mkt) = readPubkey s1 (AccountView.keyPtr perc) ∧
      s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s1.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s1.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      readPubkey s1 (AccountView.dataPtr mkt + MktOff.oracleAuth) =
        readPubkey s1 (AccountView.keyPtr ewo) ∧ (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  unfold handleInitEwmaOracle at h
  svm_symexec h
  obtain ⟨_, s1, hV, h⟩ := step_bind h
  svm_symexec h
  exact ⟨_, _, _, _, _, _, _, s1, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, rfl, hV, hreq_12,
    hreq_13, hreq_14, hreq_15, hreq_16, by simpa using hreq_17⟩

theorem ewmaOracle_terminal_monotonic (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkt live ewo perc : AccountView)
      (st : UInt8),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok ewo s ∧ AccountView.nextCursor ewo s = .ok perc s ∧
      let d := AccountView.dataPtr cfg
      (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧
      (d.toNat + 368 ≤ 2 ^ 64 → ∃ (sC : SvmState), CrankOut s s' cfg mkt live ewo perc st sC ∧
        s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
        (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
          s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)) := by
  obtain ⟨_, _, _, _, _, _, _, _, st, hP, h1, h2, h3, h4, _, _, _, _, hG, hSt, _, _, _, _, _, hD⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon input s s' h
  refine ⟨_, _, _, _, _, _, _, _, st, hP, h1, h2, h3, h4, hG, hSt, fun hw => ?_⟩
  obtain ⟨sC, hC⟩ := hD hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, hSet, _, _, hSt'⟩, _⟩ := id hC
  exact ⟨sC, hC, hSet, hSt'⟩

theorem limitMatcher_oco_fill_cancels_sibling (d oPtr : UInt64) (qOff slot cur : UInt64) (s s' : SvmState) (b : Bool)
    (hAct : s.readU8 (orderPtrAt d slot + OrdOff.active) = 0)
    (h : tryFillOrderSlot d oPtr qOff slot cur s = .ok b s') :
    b = false ∧ s' = s := by
  unfold tryFillOrderSlot at h
  svm_symexec h
  exact ⟨hret, hpost⟩

end Percolator.Verify.TypedEwmaAndOcoSpecs
