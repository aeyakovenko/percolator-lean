/-
Percolator.Verify.TypedEwmaAndOcoSpecs — handler proofs on compiled SolanaM terms.
Kernel only: [propext, Classical.choice, Quot.sound]. No sorry, no custom axioms.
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
  have hz := (zeroWords_exact op 0 (BookOff.orderStride >>> 3) s s'
    (show op.toNat + 0 + 10 * 8 < 2 ^ 64 by omega) h).2.1
  have e (c : UInt64) (hc : c.toNat ≤ 32) : (op + c).toNat = op.toNat + c.toNat := by
    rw [UInt64.toNat_add]
    omega
  have hz' (x : UInt64) (h1 : op.toNat ≤ x.toNat) (h2 : x.toNat < op.toNat + 80) : s'.mem x = 0 :=
    hz x (show op.toNat + 0 ≤ x.toNat by omega) (show x.toNat < op.toNat + 0 + 10 * 8 by omega)
  have a : (op + OrdOff.active).toNat = op.toNat + 0 := e _ (by decide)
  have r : (op + OrdOff.remainingQty).toNat = op.toNat + 32 := e _ (by decide)
  exact ⟨hz', hz' _ (by omega) (by omega),
    readU64_of_mem_zero s' _ (by omega) fun x h1 h2 => hz' x (by omega) (by omega)⟩

theorem limitMatcher_oco_cancel_clears_slot
    (input : Ptr) (s s' : SvmState)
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

private abbrev CrankOut (s' : SvmState) (d : UInt64) (st : UInt8) (mkt live : AccountView) : Prop :=
  ∃ (nextMark curMark curSlot maxAllowed : UInt64) (sC : SvmState) (isEmpty : Bool)
    (eff lastSlot rawMax : UInt64) (sPre sPost : SvmState),
    s'.readU64 (d + EwoOff.ewmaPrice) = nextMark ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = curSlot ∧
    s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
    readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
    readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
    (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
      s'.readU8 (d + EwoOff.state) = STATE_TERMINATED) ∧
    isEmpty = (sPre.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) == 0 &&
      sPre.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) == 0 &&
      sPre.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong) == 0 &&
      sPre.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort) == 0) ∧
    PriceStep curMark nextMark maxAllowed isEmpty ∧
    eff = (if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax) ∧
    mulDiv64 curMark eff BPS_DEN sPre = .ok maxAllowed sPost ∧
    (8 ≤ sPre.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧
    ((st == STATE_SETTLING) = true ∨
      ∃ (fk : UInt8) (pin : Bool) (maxAge ts : UInt64) (sP sR : SvmState) (rawP rawC : UInt64),
        parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner)
          (d + EwoOff.liveFeedId) fk pin true maxAge curSlot ts sP = .ok (rawP, rawC) sR)

private theorem settleStep (cur target step : UInt64) (empty : Bool) :
    PriceStep cur (computeSettleStepU64 cur target step empty) step empty :=
  Or.inl ⟨target, rfl, fun h => by simp [computeSettleStepU64, h], fun h hg => by
    simp [computeSettleStepU64, h, hg], fun h hg => by simp [computeSettleStepU64, h, hg]⟩

private theorem minLe (a b : UInt64) : (if a < b then a else b).toNat ≤ b.toNat := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]

/-- Opaque copy of `mulDiv64` so `svm_symexec` steps over inner divisions without stack room. -/
private def md (a b c : UInt64) : SolanaM UInt64 :=
  mulDiv64 a b c

private theorem md_eq : @mulDiv64 = md :=
  rfl

private theorem md_step {a b c : UInt64} {f : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (md a b c >>= f) s = .ok () s') : ∃ q s₁, md a b c s = .ok q s₁ ∧ f q s₁ = .ok () s' :=
  step_bind h

private abbrev Readback (s' sC : SvmState) (d next slot : UInt64) : Prop :=
  s'.readU64 (d + EwoOff.ewmaPrice) = next ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = slot ∧
  s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
  readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
  readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market)

private theorem stores {d next slot : UInt64} {sC s' : SvmState} (hD : d.toNat + 368 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot) sC = .ok () s') :
    Readback s' sC d next slot ∧ s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) := by
  svm_symexec h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> svm_frame_close

private theorem storesT {d next slot : UInt64} {c : Bool} {sC s' : SvmState} (hD : d.toNat + 368 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot >>= fun _ =>
      if c = true then storeU8 d EwoOff.state STATE_TERMINATED else pure ()) sC = .ok () s') :
    Readback s' sC d next slot ∧ (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
      s'.readU8 (d + EwoOff.state) = STATE_TERMINATED) := by
  svm_symexec +split h
  all_goals refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first | svm_frame_close | exact Or.inl (by svm_frame_close) | exact Or.inr (by svm_frame_close)

theorem ewmaOracle_crank_price_clamp_and_horizon
    (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (cfg mkt live ewo perc : AccountView) (progId d : UInt64) (st : UInt8),
      AccountView.nextCursor cfg s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok live s ∧
      AccountView.nextCursor live s = .ok ewo s ∧ AccountView.nextCursor ewo s = .ok perc s ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ readPubkey s (AccountView.ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ d = AccountView.dataPtr cfg ∧
      s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧ (st == STATE_LIVE || st == STATE_SETTLING) = true ∧
      st = s.readU8 (d + EwoOff.state) ∧ readPubkey s (AccountView.keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
      readPubkey s (AccountView.keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s (AccountView.keyPtr perc) ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (d.toNat + 368 ≤ 2 ^ 64 → CrankOut s' d st mkt live) := by
  unfold EwmaOracle.handleCrank at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_2, hreq_3, hreq_4, rfl, hreq_5,
    by simpa using hreq_6, rfl, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, fun hD => ?_⟩
  obtain ⟨⟨curSlot, curTs⟩, sClk, -, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxAllowed, sMd, hMd, h⟩ := step_bind h
  have quot (h8 : 8 ≤ sClk.stackSp.toNat) := (mulDiv64_ok_spec _ _ _ _ _ _ h8 hMd).2.1
  svm_symexec +split h
  · obtain ⟨_, sC, -, h⟩ := step_bind h
    obtain ⟨r, hst⟩ := storesT hD h
    exact ⟨_, _, _, _, sC, _, _, _, _, sClk, sMd, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, hst, rfl,
      settleStep .., rfl, hMd, quot, Or.inl (by simpa using hc)⟩
  · obtain ⟨⟨rawP, rawC⟩, sF, hF, h⟩ := step_bind h
    rw [md_eq] at h
    svm_symexec +split h using [md_step]
    all_goals
      obtain ⟨_, sC, -, h⟩ := step_bind h
      obtain ⟨r, hst⟩ := stores hD h
      refine ⟨_, _, _, _, sC, _, _, _, _, sClk, sMd, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, Or.inl hst, rfl,
        ?_, rfl, hMd, quot, Or.inr ⟨_, _, _, _, _, _, _, _, hF⟩⟩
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
  exact ⟨_, _, _, _, _, _, _, s1, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, rfl, hV, hreq_10,
    hreq_11, hreq_12, hreq_13, hreq_14, by simpa using hreq_15⟩

theorem ewmaOracle_terminal_monotonic (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (d : UInt64) (st : UInt8),
      (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧
      (d.toNat + 368 ≤ 2 ^ 64 → ∃ (sC : SvmState),
        s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
        (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
          s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)) := by
  obtain ⟨_, _, _, _, _, _, d, st, _, _, _, _, _, _, _, _, _, hG, hSt, _, _, _, _, _, hD⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon input s s' h
  refine ⟨d, st, hG, hSt, fun hw => ?_⟩
  obtain ⟨_, _, _, _, sC, _, _, _, _, _, _, _, _, hSet, _, _, hByte, _⟩ := hD hw
  exact ⟨sC, hSet, hByte⟩

theorem limitMatcher_oco_fill_cancels_sibling
    (d oPtr : UInt64) (qOff slot cur : UInt64) (s s' : SvmState) (b : Bool)
    (hAct : s.readU8 (orderPtrAt d slot + OrdOff.active) = 0)
    (h : tryFillOrderSlot d oPtr qOff slot cur s = .ok b s') :
    b = false ∧ s' = s := by
  unfold tryFillOrderSlot at h
  svm_symexec h
  exact ⟨hret, hpost⟩

end Percolator.Verify.TypedEwmaAndOcoSpecs
