import Percolator.Verify.TypedEwmaAndOcoSpecs
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.SymExec
import Percolator.Verify.TypedCompanionSuite

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher

open LeanSVM.Math LeanSVM.Verify.DoStep
namespace Percolator.Verify.TypedCompanionStrengthened

def AmmUtilization (post mark feed equity util count : UInt64) (capState : SvmState) : Prop :=
  if util > 0 then
    ∃ postNot maxNot midState endState,
      mulDiv64Ceil post (if mark > feed then mark else feed) POS_SCALE capState = .ok postNot midState ∧
      mulDiv64 equity util BPS_DEN midState = .ok maxNot endState ∧
      postNot ≤ maxNot / count
  else util = 0

def AmmRiskCaps (d slot portfolio : Ptr) (feed : AccountView) (mid maxQty mark count : UInt64)
    (mode takerLong ramp : UInt8) (s : SvmState) : Prop :=
  ∃ invSlot equity beforeClock now ts beforeFeed afterFeed feedP feedC maxC afterConf,
    findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
    checkedAdd64 (s.readU64 (portfolio + PflOff.capital))
      (s.readU64 (portfolio + PflOff.totalLockedMm)) s = .ok equity beforeClock ∧
    getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeFeed.readU8 (slot + AmmSlotOff.feedType))
      ((beforeFeed.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeFeed.readU64 (slot + AmmSlotOff.maxFeedAge)) now ts beforeFeed =
        .ok (feedP, feedC) afterFeed ∧
    mulDiv64 feedP (beforeFeed.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterFeed =
      .ok maxC afterConf ∧ feedC ≤ maxC ∧
    let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
    let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
    let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
    let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
    let reducing := (buying && side == SIDE_LONG && inv > 0) ||
      (!buying && side == SIDE_SHORT && inv > 0)
    let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
      else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
    if reducing then
      (mode == 1 || (mode == 4 && (ramp &&& 2) == 0)) = true ∧
      0 < min raw.toNat inv.toNat ∧
      inv.toNat - min raw.toNat inv.toNat < inv.toNat
    else
      ∃ capState post,
        capState.readU8 (d + AmmOff.paused) = 0 ∧
        post.toNat = inv.toNat + raw.toNat ∧ post ≤ afterConf.readU64 (slot + AmmSlotOff.maxInvQty) ∧
        AmmUtilization post mark feedP equity (capState.readU64 (d + AmmOff.maxUtilBps)) count capState

end Percolator.Verify.TypedCompanionStrengthened

namespace Percolator.Verify.TypedOracleAmmSpecs
open TypedCompanionStrengthened

theorem minWord (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split <;> simp_all [UInt64.lt_iff_toNat_lt, Nat.min_def]
  all_goals omega

/-! ### Pure readers and the fill cap -/

theorem pure_findAmmMarketSlotLoop (d mid idx count : UInt64) : PureM (findAmmMarketSlotLoop d mid idx count) := by
  induction idx using findAmmMarketSlotLoop.induct count with
  | case1 idx hi ih =>
    rw [findAmmMarketSlotLoop, dite_eq_left hi]
    letI : SvmPeel.PureOp (findAmmMarketSlotLoop d mid (idx + 1) count) := ⟨ih⟩
    exact SvmPeel.PureOp.pureM
  | case2 idx hi =>
    rw [findAmmMarketSlotLoop, dite_eq_right hi]
    exact SvmPeel.PureOp.pureM

theorem pure_findPflLegSlotLoop (fData mid idx : UInt64) : PureM (findPflLegSlotLoop fData mid idx) := by
  exact SvmPeel.PureOp.pureM

/-- `fillQty` is `min(maxQty, maxFill)` and, on a reducing clip, `min` with `ammInv`. -/
theorem quotedFill_le_maxQty (maxQty maxFill ammInv : UInt64) (isReducing : Bool) :
    (let rawFill := if maxQty < maxFill then maxQty else maxFill
     if isReducing && rawFill > ammInv then ammInv else rawFill) ≤ maxQty := by
  dsimp only
  split <;> split
  all_goals simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals omega

/-- The first two checks of `parseOracleFeed` pin the live feed key and owner. -/
theorem parseOracleFeed_pins_feed (feed : AccountView) (kPtr oPtr fPtr : Ptr) (ft : UInt8) (pin stale : Bool)
    (maxAge curSlot curTs price conf : UInt64) {s s' : SvmState}
    (h : parseOracleFeed feed kPtr oPtr fPtr ft pin stale maxAge curSlot curTs s = .ok (price, conf) s') :
    readPubkey s (AccountView.keyPtr feed) = readPubkey s kPtr ∧
    readPubkey s (AccountView.ownerPtr feed) = readPubkey s oPtr := by
  unfold parseOracleFeed at h
  svm_peel_body h
  exact ⟨by assumption, by assumption⟩

/-! ### Match: header writes and `fillQty ≤ maxQty` -/

private abbrev AmmHeader (d req maxQty : UInt64) (s : SvmState) : Prop :=
  s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s.readU32 (d + AmmOff.status) = 0 ∧
    s.readU64 (d + AmmOff.seq) = req ∧ s.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty

private theorem commit_header {d : Ptr} (hv : SpanValid d AmmOff.size) (execP fill req maxQty : UInt64)
    (hf : fill ≤ maxQty) {s t : SvmState}
    (h : (do
      storeU64 d AmmOff.quotesBase execP
      storeU64 d (AmmOff.quotesBase + 8) fill
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.seq req) s = .ok () t) : AmmHeader d req maxQty t := by
  svm_symexec h
  refine ⟨by svm_frame_close, by svm_frame_close, hs₅ ▸ SvmState.readU64_writeU64_same .., ?_⟩
  rw [show t.readU64 (d + AmmOff.quotesBase + 8) = fill by
    rw [u64_add_assoc]
    svm_frame_close]
  exact hf

private theorem joinUnit {α β : Type} (c : Prop) [Decidable c] (m : SolanaM α) (k : α → SolanaM β) (a : α) :
    (if c then m >>= k else k a) = (if c then m else pure a) >>= k := by
  split <;> rfl

private theorem readIf {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {x y : α}
    {f : α → SolanaM β} {s t : SvmState} {v : β} (ha : ∀ a' st, a s = .ok a' st → a' = x ∧ st = s)
    (hb : ∀ b' st, b s = .ok b' st → b' = y ∧ st = s)
    (h : (if c then a >>= f else b >>= f) s = .ok v t) : f (if c then x else y) s = .ok v t := by
  split at h <;> rename_i hc
  all_goals
    obtain ⟨_, _, hr, ht⟩ := step_bind h
    first | obtain ⟨rfl, rfl⟩ := ha _ _ hr | obtain ⟨rfl, rfl⟩ := hb _ _ hr
    simpa only [hc, ↓reduceIte] using ht

theorem quoteBody_risk_and_header {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s s' : SvmState} (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () s') :
    AmmRiskCaps d sPtr fData feedAcc mid maxQty markP nAllowed mode takerIsLong isRamping s ∧
    (SpanValid d AmmOff.size → AmmHeader d reqSeq maxQty s') := by
  unfold oracleAmmQuoteBody at h
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff (pure_findPflLegSlotLoop _ _ _) ..).mp h
  have h := readIf (fun _ _ hr => do_readU8_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  have h := readIf (fun _ _ hr => do_readU64_ok hr) (fun _ _ hr => (pure_ok_iff ..).mp hr) h
  svm_symexec h 2
  obtain ⟨equity, beforeClock, hEq, h⟩ := step_bind h
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := step_bind h
  svm_symexec h 4
  obtain ⟨⟨feedP, feedC⟩, afterFeed, hFeed, h⟩ := step_bind h
  obtain ⟨maxC, afterConf, hMax, h⟩ := step_bind h
  obtain ⟨hConf, h⟩ := step_require h
  svm_symexec h 4
  rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨_, _, _, h⟩ := step_bind h
  iterate 4 obtain ⟨_, _, _, h⟩ := step_bind h
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  obtain ⟨_, _, _, tail⟩ := step_bind h
  dsimp (config := { zeta := false }) only [next] at tail
  iterate 5 obtain ⟨_, _, _, tail⟩ := step_bind tail
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at tail
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at tail
  obtain ⟨_, _, _, tail⟩ := step_bind tail
  dsimp (config := { zeta := false }) only [flow] at tail
  extract_lets -underBinder +onlyGivenNames price at tail
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at tail
  obtain ⟨_, _, _, h⟩ := step_bind tail
  constructor
  · refine ⟨invSlot, equity, beforeClock, now, ts, beforeFeed, afterFeed, feedP, feedC, maxC, afterConf,
      hSlot, hEq, hClock, hFeed, hMax, of_decide_eq_true hConf, ?_⟩
    dsimp only [price, mag, buying, dt] at h
    dsimp only
    rcases (do_ite_ok_iff ..).mp h with ⟨red, h⟩ | ⟨red, h⟩
    · rw [ite_eq_left red]
      obtain ⟨hMode, h⟩ := step_require h
      obtain ⟨hQty, h⟩ := step_require h
      have hp := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQty)
      simp only [red, Bool.true_and, decide_eq_true_eq] at hp
      rw [minWord, Nat.min_comm] at hp
      exact ⟨hMode, hp, Nat.sub_lt (Nat.lt_of_lt_of_le hp (Nat.min_le_right ..)) hp⟩
    · rw [ite_eq_right red]
      obtain ⟨_, _, _, h⟩ := step_bind h
      replace h := step_loadU8 h
      obtain ⟨paused, h⟩ := step_require h
      obtain ⟨post, capState, hPost, h⟩ := step_bind h
      obtain ⟨hInv, h⟩ := step_require h
      have he := (checkedAdd64_ok_iff ..).mp hPost
      have hEq := he.2.2.1
      simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hEq
      refine ⟨_, post, beq_iff_eq.mp paused, hEq, of_decide_eq_true hInv, ?_⟩
      unfold AmmUtilization
      rw [he.2.2.2] at h
      replace h := step_loadU64 h
      split <;> rename_i on
      · rw [ite_eq_left on] at h
        obtain ⟨postNot, midState, hNot, h⟩ := step_bind h
        obtain ⟨maxNot, endState, hTotal, h⟩ := step_bind h
        obtain ⟨hUtil, h⟩ := step_require h
        exact ⟨postNot, maxNot, midState, endState, hNot, hTotal, of_decide_eq_true hUtil⟩
      · exact UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun p => on (UInt64.lt_iff_toNat_lt.mpr p)))
  · intro hv
    dsimp (config := { zeta := false }) only [price] at h
    extract_lets -underBinder +onlyGivenNames rawFill fillQty commit at h
    simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
    obtain ⟨p, st, _, tail⟩ := step_bind h
    dsimp (config := { zeta := false }) only [commit] at tail
    iterate 3 obtain ⟨_, _, _, tail⟩ := step_bind tail
    extract_lets -underBinder +onlyGivenNames writeHeader at tail
    simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana, joinUnit] at tail
    obtain ⟨_, _, _, writes⟩ := step_bind tail
    exact commit_header hv p fillQty reqSeq maxQty (quotedFill_le_maxQty ..) writes

/-! ### Init, Quote, and Dispatch Specs -/

private theorem pure_ammPubkeyIsZero (p : Ptr) : PureM (ammPubkeyIsZero p) := by
  unfold ammPubkeyIsZero
  exact SvmPeel.PureOp.pureM

private theorem pure_ammOptIxU64 (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (ammOptIxU64 ix minLen off) := by
  unfold ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

private theorem adapter_pda_pins_magic (adp : AccountView) (mData : Ptr) {s s' : SvmState}
    (h : verifyOracleAdapterPda adp mData s = .ok () s') :
    s.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold verifyOracleAdapterPda at h
  svm_peel_fast h
  assumption

private theorem first_market_adapter_magic (d ixPtr percKey : Ptr) (cur : AccountView) (nMkts : UInt64)
    {s s' : SvmState} (hlt : (0 : UInt64) < nMkts)
    (h : initAmmMarketsLoop d ixPtr percKey cur 0 nMkts s = .ok () s') :
    ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
      verifyOracleAdapterPda adp mData sA = .ok () sB ∧
      sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold initAmmMarketsLoop at h
  simp only [hlt, ↓reduceDIte, beq_self_eq_true, ↓reduceIte] at h
  svm_symexec h
  obtain ⟨_, _, hadp, _⟩ := (bind_ok_iff ..).mp h
  exact ⟨_, _, _, _, hadp, adapter_pda_pins_magic _ _ hadp⟩

/-- Init requires the context signer (the authority), rejects a zero LP key (issue #30),
    requires an executable foreign `percProg`, accepts only the checked risk bounds, writes
    `MAGIC_MRET`, copies the LP and program keys, and checks the first market adapter. -/
theorem oracleAmm_init_pins_lpPfl_and_authorities {input : Ptr} {s s' : SvmState}
    (h : handleInitOracleAmm input s = .ok () s') :
    ∃ (ctx lpPflAcc percProg : AccountView) (progId : Ptr) (paused nMkts8 : UInt8)
      (baseSpread reduceSpread maxSkew impact confMult maxUtil : UInt64) (cross tox bas quad vol : UInt16),
      AccountView.isSigner ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s ∧
      (∃ b, pubkeyEq (AccountView.keyPtr percProg) progId s = .ok b s ∧ b = false) ∧
      (decide (paused ≤ 1) && decide (nMkts8.toUInt64 ≥ 1) && decide (nMkts8.toUInt64 ≤ MAX_LEGS)) = true ∧
      (decide (baseSpread ≥ 1) && decide (reduceSpread ≤ baseSpread) && decide (baseSpread ≤ BPS_DEN) &&
        decide (cross.toUInt64 ≤ baseSpread) && decide (maxSkew ≤ BPS_DEN) &&
        decide (maxSkew + cross.toUInt64 ≤ baseSpread + reduceSpread) && decide (impact ≤ BPS_DEN) &&
        decide (quad.toUInt64 ≤ BPS_DEN) && decide (tox.toUInt64 ≤ BPS_DEN) && decide (bas.toUInt64 ≤ 50000) &&
        decide (vol.toUInt64 ≤ 50000) && decide (confMult ≥ 10000) && decide (confMult ≤ 50000) &&
        decide (maxUtil ≥ 1) && decide (maxUtil ≤ 20000)) = true ∧
      ∃ (d : Ptr), d = AccountView.dataPtr ctx ∧
        (∃ (sMag : SvmState), sMag.readU32 (d + AmmOff.magic) = MAGIC_MRET) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.lpPfl) (AccountView.keyPtr lpPflAcc) s1 = .ok () s2) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg) s1 = .ok () s2) ∧
        ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
          verifyOracleAdapterPda adp mData sA = .ok () sB ∧
          sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold handleInitOracleAmm at h
  svm_symexec h
  obtain ⟨nz, sNz, hNz, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_ammPubkeyIsZero _) _ _ _ hNz).symm
  svm_symexec h
  obtain ⟨_, sOpt, hOpt, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_ammOptIxU64 _ _ _) _ _ _ hOpt).symm
  iterate 3 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, sMag, hMagic, h⟩ := (bind_ok_iff ..).mp h
  iterate 5 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, _, hCopyLp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hCopyPerc, h⟩ := (bind_ok_iff ..).mp h
  iterate 14 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  have hlt : (0 : UInt64) < (s.readU8 (ix.ptr + 2)).toUInt64 :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp hreq_10.1.2))
  refine ⟨ctx, lpPflAcc, percProg, progId, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by simp [AccountView.isSigner, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_2],
    ⟨nz, hNz, by simpa using hreq_7⟩,
    by simp [AccountView.isExecutable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_8],
    ⟨false, (pubkeyEq_ok_iff ..).mpr ⟨by simp [hreq_9], rfl⟩, rfl⟩,
    by simpa [Bool.and_eq_true] using hreq_10, by simpa [Bool.and_eq_true] using hreq_12,
    AccountView.dataPtr ctx, rfl, ⟨sMag, (storeU32_ok_iff ..).mp hMagic ▸ readU32_writeU32_same ..⟩,
    ⟨_, _, hCopyLp⟩, ⟨_, _, hCopyPerc⟩, first_market_adapter_magic _ _ _ _ _ hlt h⟩

/-- Quote checks context magic and the pinned LP key, then writes a matcher header whose
    `fillQty` is at most `maxQty`. The live feed key and owner are the quote-time adapter pin. -/
theorem oracleAmm_match_bounds_and_return_header {input : Ptr} {s s' : SvmState}
    (h : handleOracleAmmQuote input s = .ok () s') :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
      d = AccountView.dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧
      maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
      (SpanValid d AmmOff.size →
        s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧
        s'.readU64 (d + AmmOff.seq) = reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
        ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64) (ft : UInt8) (pin : Bool)
          (maxAge curSlot curTs price conf : UInt64),
          nAllowed = (s.readU8 (d + AmmOff.allowedCount)).toUInt64 ∧
          1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
          parseOracleFeed feedAcc (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedId) ft pin false maxAge curSlot
            curTs s0 = .ok (price, conf) s1 ∧
          readPubkey s0 (AccountView.keyPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
          readPubkey s0 (AccountView.ownerPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨mSlot, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_findAmmMarketSlotLoop _ _ _ _) _ _ _ hLoop).symm
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, AccountView.dataPtr ctx,
    s.readU64 (ix.ptr + 24), s.readU64 (ix.ptr + 32 + 16), hparse, rfl, rfl, rfl, hreq_4, hreq_14, fun hv => ?_⟩
  obtain ⟨risk, header⟩ := quoteBody_risk_and_header h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hFP, _⟩ := risk
  obtain ⟨hm, hst, hq, hf⟩ := header hv
  have pins := parseOracleFeed_pins_feed (h := hFP)
  exact ⟨hm, hst, hq, hf, _, _, mSlot, _, _, _, _, _, _, _, _, rfl, UInt64.le_iff_toNat_le.mp hreq_7.1,
    hreq_7.2, hreq_8, hFP, pins⟩

/-- `dispatch` succeeds only for init (`op = 0`), quote (`op = 2`), and the LP-owner exit ops
    `RequestAmmExit` / `CancelAmmExit` (`op = 3 / 4`). -/
theorem oracleAmm_config_requires_authority {input : Ptr} {s s' : SvmState}
    (h : OracleAmmMatcher.dispatch input s = .ok () s') :
    ∃ (op : UInt8), (op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 4) ∧
      (op = 0 → ∃ (ctx lpPflAcc : AccountView), AccountView.isSigner ctx s = .ok true s ∧
        ∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      (op = 2 → ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
        Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
        s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size → s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          s'.readU32 (d + AmmOff.status) = 0 ∧ s'.readU64 (d + AmmOff.seq) = reqSeq ∧
          s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec +split h
  · obtain ⟨ctx, lpPflAcc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSig, hNz, _, _, _, _, _⟩ :=
      oracleAmm_init_pins_lpPfl_and_authorities h
    exact ⟨0, Or.inl rfl, fun _ => ⟨ctx, lpPflAcc, hSig, hNz⟩, fun h2 => absurd h2 (by decide)⟩
  · obtain ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty, hP, _, hS, hM, hPre, hPin, hPost⟩ :=
      oracleAmm_match_bounds_and_return_header h
    exact ⟨2, Or.inr (Or.inl rfl), fun h0 => absurd h0 (by decide), fun _ =>
      ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty, hP, hS, hM, hPre, hPin, fun hv =>
        let ⟨hm, hst, hq, hf, _⟩ := hPost hv
        ⟨hm, hst, hq, hf⟩⟩⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · cases h

end Percolator.Verify.TypedOracleAmmSpecs
