import Percolator.Layout
import LeanSVM.Verify
import Percolator.Core.TradeAndLiqOps
import Percolator.Verify.TypedKernelSpecs
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Verify.TypedProgram
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.HandlerAuto
/-! Successful executions of the typed trading handlers, at the states where handlers read/write. -/
namespace Percolator.Verify.TypedTradeAndLiqSpecs
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open WireAuto.CpiBufAuto
open Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
local macro "peel " h:ident " with " v:rcasesPat st:ident run:ident : tactic =>
  `(tactic| obtain ⟨$v, $st, $run, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff _ _ _ _ _).mp $h)
local macro "readByte " h:ident : tactic => `(tactic| have $h := LeanSVM.Verify.bind_loadU8_ok $h)
local macro "readWord " h:ident : tactic => `(tactic| have $h := LeanSVM.Verify.bind_loadU64_ok $h)
local macro "passCheck " h:ident " with " hc:ident : tactic =>
  `(tactic| obtain ⟨$hc, $h⟩ := LeanSVM.Verify.bind_require_ok $h)
local macro "skipSteps " h:ident n:num : tactic => `(tactic| iterate $n skipStep $h)
local macro "readWords " h:ident n:num : tactic => `(tactic| iterate $n readWord $h)
local macro "readBytes " h:ident n:num : tactic => `(tactic| iterate $n readByte $h)
set_option hygiene false in
local macro "pureAuto" : tactic => `(tactic| repeat first
      | (with_reducible refine PureM.bind ?_ (fun _ => ?_))
      | (with_reducible apply PureM.ite <;> intro _)
      | (with_reducible exact PureM.loadU8 _ _) | (with_reducible exact PureM.loadU16 _ _)
      | (with_reducible exact PureM.loadU32 _ _) | (with_reducible exact PureM.loadU64 _ _)
      | (with_reducible exact PureM.rawLoadU8 _) | (with_reducible exact PureM.rawLoadU32 _)
      | (with_reducible exact PureM.rawLoadU64 _)
      | (with_reducible exact PureM.require _ _) | (with_reducible exact PureM.requireKeyEq _ _ _)
      | (with_reducible exact PureM.requireKeyNe _ _ _)
      | (with_reducible exact PureM.requireNonDup _ _) | (with_reducible exact PureM.requireWritable _ _)
      | (with_reducible exact PureM.requireSigner _ _)
      | (with_reducible exact PureM.pubkeyEq _ _) | (with_reducible exact PureM.dataLen _)
      | (with_reducible exact PureM.readDataU32 _ _)
      | (with_reducible exact PureM.checkedAdd64 _ _) | (with_reducible exact PureM.checkTokenProg _)
      | (with_reducible exact PureM.nextCursor _)
      | (with_reducible exact PureM.fail _) | (with_reducible exact PureM.pure _)
      | exact PureM.loadU8 _ _ | exact PureM.loadU16 _ _ | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _
      | exact PureM.requireNonDup _ _ | exact PureM.requireSigner _ _ | exact PureM.requireWritable _ _)
theorem ifRun {α : Type} {p : Prop} [Decidable p] {a b : SolanaM α}
    {s t : SvmState} {v : α} (h : (if p then a else b) s = .ok v t) : (p ∧ a s = .ok v t) ∨ (¬ p ∧ b s = .ok v t) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [ite_eq_left hp] using h⟩
  · exact Or.inr ⟨hp, by simpa only [ite_eq_right hp] using h⟩
/-- A typed view of the portfolio slot at the runtime address. -/
abbrev legAt (s : SvmState) (portfolio i : Ptr) : Leg := portfolioLayout.readSlot s portfolio i
theorem nextIndex {i : UInt64} (hi : i.toNat < 8) : (i + 1).toNat = i.toNat + 1 :=
  Percolator.Core.Kernels.Specs.succ_toNat hi
/-- The quote header in any successful validation has the requested sequence. -/
theorem matcherHeader_valid {p seq : UInt64} {s t : SvmState} (h : validateMatcherHeader p seq s = .ok () t) :
    let hdr := MatcherRetHeader.read s p
    hdr.magic = MAGIC_MRET ∧ hdr.status = 0 ∧ hdr.seq = seq ∧ t = s := by
  unfold validateMatcherHeader at h
  svm_symexec h
  exact ⟨hreq.1.1, hreq.1.2, hreq.2, hpost⟩
/-- Exact bounds, including the economic buy/sell limit, on a returned quote. -/
theorem matcherLeg_valid {p maxQty limitPrice : UInt64} {buy : UInt8} {price qty : UInt64} {s t : SvmState}
    (h : validateMatcherLeg p maxQty limitPrice buy s = .ok (price, qty) t) :
    price = s.readU64 (p + 0) ∧ qty = s.readU64 (p + 8) ∧ 0 < price ∧ price ≤ MAX_PRICE ∧ 0 < qty ∧
    qty ≤ maxQty ∧ (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) ∧
    (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) ∧ t = s := by
  unfold validateMatcherLeg at h
  svm_symexec +split h
  all_goals
    simp only [Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    refine ⟨rfl, rfl, hreq.1.1.1, hreq.1.1.2, hreq.1.2, hreq.2, ?_, ?_, hpost⟩ <;> intro hl hb <;>
      first | exact hreq_1 | exact absurd hl hc | exact absurd hb hc_1
/-! These local frame proofs follow the checks in the typed freshness kernels. -/
private theorem verifyLegFreshAgainstMkt_spec (pflData lp mkt progId curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s (if requireLocked then 40 else 24))
    (hok : verifyLegFreshAgainstMkt pflData lp mkt progId curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' (if requireLocked then 40 else 24) := by
  have hSp24 : StackRoom s 24 := hSp.mono (by split <;> omega)
  unfold verifyLegFreshAgainstMkt at hok
  svm_peel_ext_all hok
  split at hok
  · svm_peel_ext_all hok
    peel hok with _ s1 hEff
    obtain ⟨_, eff⟩ := Percolator.Core.Kernels.Specs.effQtyCeil_spec (hSp24.mono (by omega)) hEff
    peel hok with _ s2 hMm
    obtain ⟨_, margin⟩ := Percolator.Core.Kernels.Specs.computeMarginWithAdlFloor_spec
      (eff.1.room_after (need := 16) hSp24) hMm
    replace hok := bind_loadU64_ok hok
    replace hok := (bind_require_ok hok).2
    split at hok
    · rename_i hrl
      peel hok with _ s3 hIm
      obtain ⟨_, margin2⟩ := Percolator.Core.Kernels.Specs.computeMarginWithAdlFloor_spec
        ((eff.1.trans margin.1).room_after (need := 16) (by simpa [hrl] using hSp)) hIm
      replace hok := bind_loadU64_ok hok
      obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hok
      simp only [hrl, ↓reduceIte]
      exact ⟨fun x hx => stackOnly_preserves_accMem
          (stackOnly_trans (stackOnly_trans eff.2.1 margin.2.1) margin2.2.1) (x := x) (Nat.le_of_not_lt hx),
        (eff.1.trans margin.1).trans margin2.1⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hok
      exact ⟨fun x hx => stackOnly_preserves_accMem (stackOnly_trans eff.2.1 margin.2.1) (x := x)
          (Nat.le_of_not_lt hx), (eff.1.trans margin.1).mono (by split <;> omega)⟩
  · svm_peel_ext_all hok
    peel hok with _ s1 hCeil
    obtain ⟨_, loss⟩ := Percolator.Core.Kernels.Specs.mulDiv64CeilSat_spec
      (d := POS_SCALE * K_SCALE) (by decide) (hSp24.mono (by omega)) hCeil
    svm_peel_ext_all hok
    obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hok
    exact ⟨fun x hx => stackOnly_preserves_accMem loss.2.1 (x := x) (Nat.le_of_not_lt hx),
      loss.1.mono (by split <;> decide)⟩
private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := by
  intro s r t h
  unfold findMktInArrLoop at h
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at h
    readWord h
    replace h := SvmPeel.bind_pubkeyEq_ok h
    split at h
    · exact ((pure_ok_iff ..).mp h).2
    · exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r t h
  · exact ((pure_ok_iff ..).mp (by simpa only [hlt, ↓reduceDIte] using h)).2
termination_by count.toNat - i.toNat
decreasing_by
  have hi := UInt64.lt_iff_toNat_lt.mp hlt
  have one : (1 : UInt64).toNat = 1 := rfl
  have cap := count.toNat_lt
  rw [u64_add_toNat_noWrap (by omega), one]
  omega
/-- Trailing market lookup reads memory and identifies a matching canonical slot on a hit. -/
theorem findMktInTrailLoop_readback {cur key count m : Ptr} {s t : SvmState}
    (h : findMktInTrailLoop cur key count s = .ok m t) :
    t = s ∧ (m ≠ 0 → accKey s m = readPubkey s key ∧ s.mem m = ABI.nonDupMarker) := by
  unfold findMktInTrailLoop at h
  by_cases hpos : count > 0
  · simp only [hpos, ↓reduceDIte] at h
    replace h := SvmPeel.bind_rawLoadU8_ok h
    split at h
    · rename_i marker
      replace h := SvmPeel.bind_pubkeyEq_ok h
      split at h
      · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
        exact ⟨rfl, fun _ => ⟨of_decide_eq_true (by assumption), beq_iff_eq.mp marker⟩⟩
      · obtain ⟨_, _, h⟩ := bind_pureM_ok (PureM.nextCursor _) h
        exact findMktInTrailLoop_readback h
    · obtain ⟨_, _, h⟩ := bind_pureM_ok (PureM.nextCursor _) h
      exact findMktInTrailLoop_readback h
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun hn => (hn rfl).elim⟩
termination_by count.toNat
decreasing_by
  all_goals
    have hn := UInt64.lt_iff_toNat_lt.mp hpos
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [u64_sub_toNat_noWrap (by omega), one]
    omega
private theorem findMktInTrailLoop_pure (cur key count : Ptr) : PureM (findMktInTrailLoop cur key count) :=
  fun _ _ _ h => (findMktInTrailLoop_readback h).1
theorem verifyLegMktFresh_spec (pflData lp freshCtx curSlot : UInt64)
    (requireLocked : Bool) (s s' : SvmState) (hSp : StackRoom s (if requireLocked then 40 else 24))
    (hok : verifyLegMktFresh pflData lp freshCtx curSlot requireLocked s = .ok () s') :
    KernelSpecs.AccMemUnchanged s s' ∧ StackStep s s' (if requireLocked then 40 else 24) := by
  unfold verifyLegMktFresh at hok
  iterate 5 readWord hok
  obtain ⟨m1, s1, hM1, hok⟩ := KernelSpecs.do_if_val_jp_ok hok
  have hs1 := PureM.eq_state
    (PureM.ite _ (fun _ => findMktInArrLoop_pure _ _ _ _) (fun _ => PureM.pure _)) hM1
  subst s1
  dsimp only at hok
  have hTail : ∃ mFound, (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot requireLocked) s = .ok () s' := by
    split at hok
    · exact ⟨m1, bind_pure_ok hok⟩
    · obtain ⟨mFound, st, hFind, rest⟩ := KernelSpecs.do_if_val_jp_ok hok
      have hs := PureM.eq_state
        (PureM.ite _ (fun _ => findMktInTrailLoop_pure _ _ _) (fun _ => PureM.pure _)) hFind
      subst st
      exact ⟨mFound, rest⟩
  obtain ⟨mFound, _, rest⟩ := hTail.imp fun _ => bind_require_ok
  exact verifyLegFreshAgainstMkt_spec pflData lp mFound _ curSlot requireLocked s s' hSp rest
/-- A successful check certifies each open slot at its own visit. The callback
for a live market is kept explicit so the statement also applies to arbitrary
SVM states before deriving a common account-memory snapshot. -/
private def FreshVisits (portfolio slot : Ptr) (locked : Bool) (first : Nat) (s : SvmState) : Prop :=
  portfolioLayout.frame portfolio → StackRoom s ((8 - first) * if locked then 40 else 24) →
    ∀ j : UInt64, first ≤ j.toNat → j.toNat < 8 →
      (legAt s portfolio j).active ≠ 0 → (legAt s portfolio j).side ≠ SIDE_FLAT →
      (legAt s portfolio j).lastRefreshSlot = slot
private theorem freshVisits {portfolio context slot i : Ptr} {locked : Bool} {s t : SvmState}
    (h : checkAllLegsFreshLoop portfolio context slot i locked s = .ok () t) :
    FreshVisits portfolio slot locked i.toNat s := by
  intro hp hRoom j hij hj
  have hi : i.toNat < 8 := by omega
  have hin : ¬ i ≥ MAX_LEGS := fun hh => Nat.not_le_of_lt hi (UInt64.le_iff_toNat_le.mp hh)
  rw [checkAllLegsFreshLoop, dite_eq_right hin] at h
  readByte h
  have next := nextIndex hi
  have visitRest (mid : SvmState)
      (hNext : checkAllLegsFreshLoop portfolio context slot (i + 1) locked mid = .ok () t)
      (hne : j ≠ i)
      (hFrame : StackRoom s ((8 - i.toNat) * if locked then 40 else 24) →
        KernelSpecs.AccMemUnchanged s mid ∧ StackRoom mid ((8 - (i + 1).toNat) * if locked then 40 else 24)) :
      (legAt s portfolio j).active ≠ 0 → (legAt s portfolio j).side ≠ SIDE_FLAT →
      (legAt s portfolio j).lastRefreshSlot = slot := by
    have hn : i.toNat ≠ j.toNat := fun hh => hne (UInt64.toNat_inj.mp hh.symm)
    obtain ⟨hMem, hNextRoom⟩ := hFrame hRoom
    have hSpan := portfolioLayout.slot_spanValid hp hj
    have hSame : legAt s portfolio j = legAt mid portfolio j := Leg.read_eq_of_mem_agree hSpan
        (fun x hx => hMem x (Nat.not_lt_of_ge (Nat.le_trans hSpan.1 hx.1)))
    rw [hSame]
    exact freshVisits hNext hp hNextRoom j (by omega) hj
  have hNoWrite : StackRoom s ((8 - i.toNat) * if locked then 40 else 24) →
      KernelSpecs.AccMemUnchanged s s ∧ StackRoom s ((8 - (i + 1).toNat) * if locked then 40 else 24) := by
    intro hr
    exact ⟨KernelSpecs.AccMemUnchanged.refl s, hr.mono (Nat.mul_le_mul_right _ (by omega))⟩
  have hLiveFrame {mid : SvmState}
      (hLive : verifyLegMktFresh portfolio (legPtrAt portfolio i) context slot locked s = .ok () mid)
      (hr : StackRoom s ((8 - i.toNat) * if locked then 40 else 24)) :
      KernelSpecs.AccMemUnchanged s mid ∧ StackRoom mid ((8 - (i + 1).toNat) * if locked then 40 else 24) := by
    have ⟨hMem, hStack⟩ := verifyLegMktFresh_spec _ _ _ _ _ _ _
      (hr.mono (by split <;> omega)) hLive
    exact ⟨hMem, hStack.room_after (hr.mono (by split <;> omega))⟩
  rcases ifRun h with ⟨ha, h⟩ | ⟨ha, h⟩
  · readByte h
    rcases ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
    · readWord h
      passCheck h with hSlot
      by_cases he : j = i
      · subst j
        exact fun _ _ => beq_iff_eq.mp hSlot
      · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        all_goals
          try
            readByte h
            readWords h 2
            passCheck h with hLock
          rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
          · peel h with _ after hVerify
            exact visitRest after h he (hLiveFrame hVerify)
          · exact visitRest s h he hNoWrite
    · by_cases he : j = i
      · subst j
        exact fun _ hn => False.elim (hs (bne_iff_ne.mpr hn))
      · exact visitRest s h he hNoWrite
  · by_cases he : j = i
    · subst j
      exact fun hn => False.elim (ha (bne_iff_ne.mpr hn))
    · exact visitRest s h he hNoWrite
termination_by 8 - i.toNat
decreasing_by omega
/-- On a portfolio account, the per-index observations refer to a single
snapshot whenever the freshness loop has its stack budget. -/
theorem checkAllLegsFreshLoop_snapshot {portfolio context slot : Ptr} {locked : Bool}
    {s post : SvmState} (hp : portfolioLayout.frame portfolio) (room : StackRoom s (if locked then 320 else 192))
    (h : checkAllLegsFreshLoop portfolio context slot 0 locked s = .ok () post) :
    ∀ j : UInt64, j.toNat < 8 → (legAt s portfolio j).active ≠ 0 →
    (legAt s portfolio j).side ≠ SIDE_FLAT → (legAt s portfolio j).lastRefreshSlot = slot :=
  fun j hj => freshVisits h hp (room.mono (by split <;> decide)) j (Nat.zero_le _) hj
/-- Successful IM checking yields the exact capital inequality on the header
read after the freshness walk. -/
theorem requirePortfolioIm_header {portfolio context slot : Ptr} {s post : SvmState}
    (h : requirePortfolioIm portfolio context slot s = .ok () post) :
    checkAllLegsFreshLoop portfolio context slot 0 true s = .ok () post ∧
    (PortfolioHeader.read post portfolio).totalIm.toNat ≤ (PortfolioHeader.read post portfolio).capital.toNat +
    (PortfolioHeader.read post portfolio).totalLockedMm.toNat := by
  unfold requirePortfolioIm at h
  peel h with fresh checked hFresh
  svm_symexec h
  subst hpost
  refine ⟨?_, ?_⟩
  · cases fresh
    exact hFresh
  · have hLe := UInt64.le_iff_toNat_le.mp hreq
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hadd] at hLe
    exact hLe
/-- An opening execution of the bilateral core runs both IM checks after
crediting both legs. This applies to a mode-zero matcher settlement. -/
theorem tradeCore_openImChecks {dex market long short args : Ptr} {s post : SvmState}
    (mode : s.readU8 (args + TradeArgs.modeOff) = 0) (h : tradeCore dex market long short args s = .ok () post) :
    ∃ (context slot : UInt64) (beforeLong beforeShort : SvmState),
    requirePortfolioIm long context slot beforeLong = .ok () beforeShort ∧
    requirePortfolioIm short context slot beforeShort = .ok () post := by
  unfold tradeCore at h
  readWord h
  readBytes h 2
  readWords h 3
  passCheck h with hQuantity
  readByte h
  peel h with slot clockState hClock
  readWord h
  simp only [mode, beq_self_eq_true, ↓reduceIte] at h
  passCheck h with hActive
  skipSteps h 3 -- oracle freshness; long slot; short slot
  readBytes h 2
  passCheck h with hLongSide
  passCheck h with hShortSide
  skipSteps h 3 -- long settlement; short settlement; execution spread
  readWords h 5 -- long OI; short OI; long raw basis; short raw basis; maximum OI
  skipSteps h 2
  passCheck h with hOi
  readWord h -- mark price
  skipStep h -- opening notional
  passCheck h with hNotional
  skipSteps h 4 -- long raw addition … new short raw basis
  passCheck h with hRaw
  skipSteps h 2
  readWord h
  skipStep h -- new long leg basis
  readWord h
  skipSteps h 3 -- new short leg basis … short effective quantity
  passCheck h with hEffective
  readWord h -- fee rate
  skipStep h -- fee calculation
  rcases ifRun h with ⟨hFee, h⟩ | ⟨_, h⟩ <;>
    (first
     | have hPositive := hFee
       readWords h 2
       passCheck h with hFunds
       skipSteps h 4
     | skip)
  all_goals
    skipSteps h 8 -- six market writes; credit the long leg; credit the short leg
    peel h with ⟨⟩ beforeShort hLong
    exact ⟨_, slot, _, beforeShort, hLong, h⟩
/-- The bilateral trail starts after the raw slot 5 cursor. Advancing from
the canonical short-owner pointer would be wrong in the self-owner case. -/
theorem tradeTrailingCursor {s pre : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {ixLen : UInt64} {W : Ptr → Prop} (hv : ValidSerializedInput pre input specs ixLen)
    (hf : MemStackOr pre s W) (h4 : 4 < specs.length) (h5 : 5 < specs.length)
    (hFrame4 : ∀ x, inSpan (nthCursorAt input specs 4) (accHeaderSize (specs[4]'h4)) x → ¬ W x)
    (hFrame5 : ∀ x, inSpan (nthCursorAt input specs 5) (accHeaderSize (specs[5]'h5)) x → ¬ W x) : (do
        let ownerRaw ← AccountView.nextCursor (nthCursorAt input specs 4)
        AccountView.nextCursor ownerRaw) s = .ok (nthCursorAt input specs 6) s := by
  have hNext4 := (hf.validInput_cursor_readback hv h4 hFrame4).1
  have hNext5 := (hf.validInput_cursor_readback hv h5 hFrame5).1
  exact (bind_ok_iff _ _ _ _ _).mpr ⟨_, s, hNext4, hNext5⟩
/-- The signer and alias checks are consequences of the handler's own successful
prefix. The short owner is stated at the logical slot, including a slot-3 stub. -/
theorem handleTrade_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {post : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (h : handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ b : TradePrefixAccs.Bundle c metas signers ix progId, b.ownerLKey ∈ signers ∧ b.ownerSKey ∈ signers ∧
    (b.ownerSCanon.val = 5 ∨ b.ownerSCanon.val = 3) ∧ b.pflLKey ≠ b.pflSKey := by
  unfold handleTrade at h
  peel h with accounts pre hParse
  rcases accounts with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradePrefixAccs.unpack_sound bounds hParse
  dsimp only at h
  svm_symexec h
  refine ⟨b, ?_, ?_, b.ownerS_canon_cases, ?_⟩
  · exact (b.tx.lift_checkSigner (err := Err.missingRequiredSignature) b.ownerL_nonDup
      ((requireSigner_ok_iff ..).mpr ⟨by assumption, rfl⟩)).1
  · have hS := (b.tx.lift_checkSigner (err := Err.missingRequiredSignature) b.ownerS_canon_nonDup
      ((requireSigner_ok_iff ..).mpr ⟨by assumption, rfl⟩)).1
    simpa only [TradePrefixAccs.Bundle.ownerSKey, ← b.ownerS_canon_key] using hS
  · have hNe : readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 2)) ≠
        readPubkey b.tx.sPre (AccountView.keyPtr (b.tx.slotPtr 4)) := hkeyNe
    rw [b.tx.lift_read_keyPtr b.pflL_nonDup, b.tx.lift_read_keyPtr b.pflS_nonDup] at hNe
    exact hNe
/-- Amount selected by the fee cap, using the checked sum read after settlement. -/
def liquidationFee (maxFee freeCap legLock : Nat) : Nat := min maxFee (freeCap + legLock)
/-- A zero fee skips the transfer. A positive fee is the exact requested SPL amount. -/
def LiquidationFeeTransfer (dex liqTok mint vault tokProg : AccountView)
    (fee : UInt64) : Prop :=
  fee = 0 ∨ ∃ (decimals bump : UInt8) (pre post : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee decimals
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump pre = .ok () post
private theorem feeFromCheckedAdd {freeCap legLock avail maxFee : UInt64} {s t : SvmState}
    (h : checkedAdd64 freeCap legLock s = .ok avail t) : (if maxFee < avail then maxFee else avail).toNat =
    liquidationFee maxFee.toNat freeCap.toNat legLock.toNat := by
  have hSum := ((checkedAdd64_ok_iff _ _ _ _ _).mp h).2.2.1
  by_cases hlt : maxFee < avail
  · rw [ite_eq_left hlt, liquidationFee, ← hSum, Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))]
  · have hle := Nat.le_of_not_gt (fun hh => hlt (UInt64.lt_iff_toNat_lt.mpr hh))
    rw [ite_eq_right hlt, liquidationFee, ← hSum, Nat.min_eq_right hle]
/-- The shared tail of `handleLiquidate`: the partial-close health check, the fee charge and its
vault-signed SPL transfer, then the mode-specific `tail`. -/
private def liqFeeTail (dex mkt victim liqTok mint vault tokProg : AccountView)
    (leg avail posPnl remRaw mark fee freeCap legLock : UInt64) (side : UInt8)
    (tail : SolanaM Unit) : SolanaM Unit := do
  if remRaw > 0 then
    let minMm ← Market.get_minMm (AccountView.dataPtr mkt)
    let mmBps ← Market.get_mmBps (AccountView.dataPtr mkt)
    let isLong := side == SIDE_LONG
    let oiSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.oiLongOff else Market.oiShortOff)
    let rawSide ← loadU64 (AccountView.dataPtr mkt) (if isLong then Market.rawBasisLongOff else Market.rawBasisShortOff)
    let remEff ← effQtyCeil remRaw oiSide rawSide
    let remCap ← legCloseCap remRaw oiSide rawSide
    let remMm ← computeMarginWithAdlFloor remEff oiSide rawSide mark mmBps minMm
    let postEq ← checkedAdd64 (avail - fee) posPnl
    SolanaM.require (remCap > 0 && remEff > 0 && avail - fee > 0 && postEq ≥ remMm && remMm ≥ minMm) PErr.invalidParams
  if fee > 0 then
    let feeFree := if fee < freeCap then fee else freeCap
    let feeLock := fee - feeFree
    if feeFree > 0 then
      PortfolioHeader.set_capital (AccountView.dataPtr victim) (freeCap - feeFree)
    if feeLock > 0 then
      Leg.set_lockedMm leg (legLock - feeLock)
      let _ ← PortfolioHeader.sub_totalLockedMm (AccountView.dataPtr victim) feeLock
    let _ ← Dex.sub_totalCapital (AccountView.dataPtr dex) fee
    let _ ← Dex.sub_vaultBalance (AccountView.dataPtr dex) fee
    let dec ← Dex.get_decimals (AccountView.dataPtr dex)
    let bump ← Dex.get_vaultBump (AccountView.dataPtr dex)
    LeanSVM.CPI.tokenTransferCheckedSigned tokProg vault mint liqTok vault fee dec
      TAG_DEX_VAULT (AccountView.keyPtr dex) bump
  tail
private theorem feeTransfer_of_success {dex mkt victim liqTok mint vault tokProg : AccountView}
    {leg avail posPnl remRaw mark fee freeCap legLock : UInt64} {side : UInt8} {tail : SolanaM Unit} {s post : SvmState}
    (h : liqFeeTail dex mkt victim liqTok mint vault tokProg leg avail posPnl remRaw mark fee
    freeCap legLock side tail s = .ok () post) : LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  unfold liqFeeTail at h
  rcases ifRun h with ⟨hPartial, h⟩ | ⟨_, h⟩ <;>
    (first
     | have hRem := hPartial
       readWords h 2
       skipSteps h 6
       passCheck h with hPostFee
     | skip)
  all_goals
    rcases ifRun h with ⟨hPos, h⟩ | ⟨hZero, h⟩
    · right
      rcases ifRun h with ⟨hFree, h⟩ | ⟨_, h⟩ <;>
        (first
         | have hFreePos := hFree
           skipStep h
         | skip)
      all_goals
        rcases ifRun h with ⟨hLocked, h⟩ | ⟨_, h⟩ <;>
          (first
           | have hLockedPos := hLocked
             skipSteps h 2
           | skip)
      all_goals
        skipSteps h 2
        peel h with decimals dState hDec
        peel h with bump bState hBump
        peel h with transferred transferPost hTransfer
        exact ⟨decimals, bump, _, transferPost, hTransfer⟩
    · left
      exact UInt64.toNat_inj.mp
        (Nat.eq_zero_of_not_pos (fun hn => hZero (UInt64.lt_iff_toNat_lt.mpr hn)))
private theorem liquidation_after_fresh {dex mkt victim liqTok mint vault tokProg : AccountView}
    {leg posPnl rawClose remRaw freeCap legLock legMm shortfall : UInt64} {mode side : UInt8}
    {tail : SolanaM Unit} {s post : SvmState} (h : (do
      let avail ← checkedAdd64 freeCap legLock
      let eq ← checkedAdd64 avail posPnl
      SolanaM.require (shortfall > 0 || eq < legMm) PErr.positionHealthy
      SolanaM.require (mode == 1 || shortfall > 0) PErr.invalidParams
      let mark ← Market.get_markPrice (AccountView.dataPtr mkt)
      let closeEff ← sideEffQty (AccountView.dataPtr mkt) side rawClose
      let notional ← mulDiv64Ceil closeEff mark POS_SCALE
      let maxFee ← mulDiv64 notional (← Market.get_liqFeeBps (AccountView.dataPtr mkt)) BPS_DEN
      let fee := if maxFee < avail then maxFee else avail
      liqFeeTail dex mkt victim liqTok mint vault tokProg leg avail posPnl remRaw mark fee
        freeCap legLock side tail) s = .ok () post) :
    ∃ maxFee fee : UInt64, fee.toNat = liquidationFee maxFee.toNat freeCap.toNat legLock.toNat ∧
    LiquidationFeeTransfer dex liqTok mint vault tokProg fee := by
  peel h with avail afterAvail hAvail
  skipStep h
  passCheck h with hUnhealthy
  passCheck h with hModeRule
  readWord h
  skipSteps h 2
  readWord h
  peel h with maxFee beforePartial hMax
  exact ⟨maxFee, _, feeFromCheckedAdd hAvail, feeTransfer_of_success h⟩
private theorem pureTokenCheckHere (a : AccountView) :
    PureM (Percolator.Core.Kernels.checkTokenProg a) := by
  unfold Percolator.Core.Kernels.checkTokenProg
  exact PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
private theorem findLeg_readOnly {f mid i found : UInt64} {s t : SvmState}
    (h : findLegLoop f mid i s = .ok found t) : t = s := by
  rw [findLegLoop] at h
  by_cases hi : i ≥ MAX_LEGS
  · rw [dite_eq_left hi] at h
    exact ((pure_ok_iff _ _ _ _).mp h).2
  · rw [dite_eq_right hi] at h
    have hi8 : i.toNat < 8 := Nat.lt_of_not_ge fun hh => hi (UInt64.le_iff_toNat_le.mpr hh)
    readByte h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · readWord h
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · exact ((pure_ok_iff _ _ _ _).mp h).2
      · exact findLeg_readOnly h
    · exact findLeg_readOnly h
termination_by 8 - i.toNat
decreasing_by
  all_goals
    rw [nextIndex hi8]
    omega
/-- The liquidation reaches the unconditional freshness check in both modes.
Each active non-flat leg is checked before either fee charging or position
takeover. Flat claim slots are outside the loop's freshness requirement. -/
theorem handleLiquidate_spec {input : Ptr} {s post : SvmState} (h : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
    (pid : Ptr) (parsed : SvmState) (slot context : UInt64) (beforeFresh afterFresh : SvmState),
    LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed ∧
    checkAllLegsFreshLoop (AccountView.dataPtr victim) context slot 0 false beforeFresh = .ok () afterFresh ∧
    (portfolioLayout.frame (AccountView.dataPtr victim) → StackRoom beforeFresh 192 → ∀ j : UInt64, j.toNat < 8 →
    (legAt beforeFresh (AccountView.dataPtr victim) j).active ≠ 0 →
    (legAt beforeFresh (AccountView.dataPtr victim) j).side ≠ SIDE_FLAT →
    (legAt beforeFresh (AccountView.dataPtr victim) j).lastRefreshSlot = slot) ∧
    ∃ (i : UInt64) (settled : SvmState) (maxFee fee : UInt64), fee.toNat = liquidationFee maxFee.toNat
    (PortfolioHeader.read settled (AccountView.dataPtr victim)).capital.toNat
    (legAt settled (AccountView.dataPtr victim) i).lockedMm.toNat ∧
    LiquidationFeeTransfer dex liqTok mint vault tokProg fee ∧
    ∃ (mode : UInt8) (shortfall : UInt64) (clockPost : SvmState),
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) i slot (mode == 0) clockPost = .ok shortfall settled := by
  unfold handleLiquidate at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid⟩
  dsimp only at h
  peel h with n nSt hN
  have hnEq : nSt = parsed := PureM.eq_state (PureM.numAccounts _) hN
  subst nSt
  peel h with mode mSt hModeLoad
  have hmEq : mSt = parsed := by
    refine PureM.eq_state ?_ hModeLoad
    unfold Percolator.Core.Kernels.loadOptU8
    pureAuto
  subst mSt
  passCheck h with hMode
  peel h with reqQty qSt hQ
  have hqEq : qSt = parsed := by
    refine PureM.eq_state ?_ hQ
    unfold Percolator.Core.Kernels.loadOptU64
    pureAuto
  subst qSt
  peel h with ⟨⟩ cSt hC
  have hcEq : cSt = parsed := by
    refine PureM.eq_state ?_ hC
    show PureM (do
      AccountView.requireWritable dex
      AccountView.requireWritable mkt
      AccountView.requireWritable victim
      checkOwnedMagic dex pid Dex.size MAGIC_DEX PErr.invalidMagic
      checkOwnedMagic mkt pid Market.size MAGIC_MARKET PErr.invalidMagic
      checkOwnedMagic victim pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic)
    exact PureM.bind (PureM.requireWritable _ _) fun _ =>
      PureM.bind (PureM.requireWritable _ _) fun _ =>
      PureM.bind (PureM.requireWritable _ _) fun _ =>
      PureM.bind (PeelFrameAuto.pureM_checkOwnedMagic _ _ _ _ _) fun _ =>
      PureM.bind (PeelFrameAuto.pureM_checkOwnedMagic _ _ _ _ _) fun _ =>
        PeelFrameAuto.pureM_checkOwnedMagic _ _ _ _ _
  subst cSt
  peel h with ⟨⟩ rSt hR1
  have hr1 := ((Market.require_dex_ok_iff _ _ _ _ _).mp hR1).2
  subst rSt
  peel h with ⟨⟩ rSt2 hR2
  have hr2 := ((PortfolioHeader.require_dex_ok_iff _ _ _ _ _).mp hR2).2
  subst rSt2
  peel h with ⟨⟩ vSt hV
  have hvEq : vSt = parsed := by
    refine PureM.eq_state ?_ hV
    show PureM (do
      AccountView.requireNonDup tokProg PErr.aliasedAccounts
      AccountView.requireNonDup mint PErr.aliasedAccounts
      AccountView.requireNonDup vault PErr.aliasedAccounts
      Percolator.Core.Kernels.checkTokenProg tokProg
      requireKeyEq (AccountView.keyPtr mint) (Dex.ptr_quoteMint dex.dataPtr) PErr.mintMismatch
      requireKeyEq (AccountView.keyPtr vault) (Dex.ptr_vaultPda dex.dataPtr) PErr.vaultMismatch)
    exact PureM.bind (PureM.requireNonDup _ _) fun _ =>
      PureM.bind (PureM.requireNonDup _ _) fun _ =>
      PureM.bind (PureM.requireNonDup _ _) fun _ =>
      PureM.bind (pureTokenCheckHere _) fun _ =>
      PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
        PureM.requireKeyEq _ _ _
  subst vSt
  peel h with ⟨⟩ knSt hKn
  have hknEq : knSt = parsed := PureM.eq_state (PureM.requireKeyNe _ _ _) hKn
  subst knSt
  peel h with status sSt hStatus
  obtain ⟨_, hstEq⟩ := (Market.get_status_ok_iff _ _ _ _).mp hStatus
  subst sSt
  passCheck h with hActive
  peel h with slot afterClock hClock
  peel h with ⟨⟩ orSt hOr
  have hOrEq : orSt = afterClock := by
    refine PureM.eq_state ?_ hOr
    unfold checkOracleFresh
    exact PureM.bind (PureM.loadU64 _ _) fun _ =>
      PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
  subst orSt
  readWord h -- market id
  peel h with i located hLocate -- find victim's leg
  have hLocEq : located = afterClock := findLeg_readOnly hLocate
  subst located
  passCheck h with hIndex
  peel h with ⟨⟩ mkSt hMk
  have hm := ((Leg.require_market_ok_iff _ _ _ _ _).mp hMk).2
  subst mkSt
  readByte h
  readWord h
  passCheck h with hOpen
  readWord h -- victim side open interest
  passCheck h with hLive
  peel h with shortfall settled hSettle -- settle victim
  readWords h 4
  skipSteps h 2
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
    (first
     | passCheck h with hCount
       skipSteps h 2
     | skip) <;>
    (rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;> try skipStep h)
  all_goals
    peel h with trail trailState hTrail
    rcases trail with ⟨trailStart, trailCount⟩
    dsimp only at h
    peel h with context stContext hContext
    skipSteps h 5
    peel h with fresh beforeFee hFresh
    refine ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, parsed, slot, context,
      _, beforeFee, hParse, hFresh, ?_, ?_⟩
    · intro layout room
      exact checkAllLegsFreshLoop_snapshot (locked := false) layout room hFresh
    · obtain ⟨maxFee, fee, hFee, hTransfer⟩ := liquidation_after_fresh h
      exact ⟨i, settled, maxFee, fee, hFee, hTransfer, mode, shortfall, afterClock, hClock, hSettle⟩
def resolvedPayout (market : Market) (leg : Leg) : Nat :=
  leg.posPnl.toNat * market.resolvedNum.toNat / market.resolvedDen.toNat
private theorem claimStores_of_success {dex mkt pfl i : Ptr} {pay posPnl : UInt64} {s post : SvmState} (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool mkt pay
        let _ ← Dex.sub_totalResidual dex pay
        let _ ← PortfolioHeader.add_capital pfl pay
        let _ ← Dex.add_totalCapital dex pay
      if posPnl > 0 then
        let _ ← Market.sub_totalPosPnl mkt posPnl
      Leg.set_posPnl (legPtrAt pfl i) 0
      freeLegIfEmpty pfl i
      sweepResolvedDust dex mkt) s = .ok () post) :
    pay.toNat ≤ (Market.read s mkt).realizedPool.toNat ∧ ∃ beforeZero afterZero afterFree : SvmState,
    Leg.set_posPnl (legPtrAt pfl i) 0 beforeZero = .ok () afterZero ∧
    freeLegIfEmpty pfl i afterZero = .ok () afterFree ∧ sweepResolvedDust dex mkt afterFree = .ok () post := by
  have recoverTail (mid : SvmState)
      (h : (do
        if posPnl > 0 then
          let _ ← Market.sub_totalPosPnl mkt posPnl
        Leg.set_posPnl (legPtrAt pfl i) 0
        freeLegIfEmpty pfl i
        sweepResolvedDust dex mkt) mid = .ok () post) :
      ∃ beforeZero afterZero afterFree : SvmState, Leg.set_posPnl (legPtrAt pfl i) 0 beforeZero = .ok () afterZero ∧
        freeLegIfEmpty pfl i afterZero = .ok () afterFree ∧ sweepResolvedDust dex mkt afterFree = .ok () post := by
    rcases ifRun h with ⟨hPos, h⟩ | ⟨_, h⟩ <;>
      (first
       | have hPositive := hPos
         skipStep h
       | skip)
    all_goals
      peel h with zeroed afterZero hZero
      peel h with freed afterFree hFree
      exact ⟨_, afterZero, afterFree, hZero, hFree, h⟩
  rcases ifRun h with ⟨hPay, h⟩ | ⟨hNoPay, h⟩
  · peel h with residual afterDebit hDebit
    have hLe := ((subU64At_ok_iff _ _ _ _ _ _ _).mp hDebit).1
    skipSteps h 2
    peel h with capital mid hCredit
    exact ⟨hLe, recoverTail mid h⟩
  · have hZero : pay.toNat = 0 := Nat.eq_zero_of_not_pos fun hz => hNoPay (UInt64.lt_iff_toNat_lt.mpr hz)
    exact ⟨hZero ▸ Nat.zero_le _, recoverTail s h⟩
/-- A successful claim observes a resolved market and a flat target leg. -/
theorem handleClaimResolved_spec {input : Ptr} {s post : SvmState} (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed checked : SvmState) (i : UInt64),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧ i.toNat < 8 ∧
    (Market.read checked (AccountView.dataPtr mkt)).status = STATUS_RESOLVED ∧
    (legAt checked (AccountView.dataPtr pfl) i).side = SIDE_FLAT ∧
    (legAt checked (AccountView.dataPtr pfl) i).rawBasis = 0 ∧
    ∃ (pay : UInt64) (beforePay beforeZero afterZero afterFree : SvmState), (8 ≤ checked.stackSp.toNat → pay.toNat =
    resolvedPayout (Market.read checked (AccountView.dataPtr mkt)) (legAt checked (AccountView.dataPtr pfl) i)) ∧
    pay.toNat ≤ (Market.read beforePay (AccountView.dataPtr mkt)).realizedPool.toNat ∧
    Leg.set_posPnl (legPtrAt (AccountView.dataPtr pfl) i) 0 beforeZero = .ok () afterZero ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i afterZero = .ok () afterFree ∧
    sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt) afterFree = .ok () post ∧
    (if (Market.read checked (AccountView.dataPtr mkt)).resolvedDen == 0 ||
        (legAt checked (AccountView.dataPtr pfl) i).posPnl == 0 then pure 0
      else mulDiv64 (legAt checked (AccountView.dataPtr pfl) i).posPnl
        (Market.read checked (AccountView.dataPtr mkt)).resolvedNum
        (Market.read checked (AccountView.dataPtr mkt)).resolvedDen) checked = .ok pay beforePay := by
  unfold handleClaimResolved at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipSteps h 3 -- DEX, market and portfolio account checks … portfolio's DEX key
  readByte h
  passCheck h with hResolved
  readWord h
  peel h with i checked hFind
  passCheck h with hIndex
  peel h with matched matchState hMarket
  have hm := ((Leg.require_market_ok_iff _ _ _ _ _).mp hMarket).2
  subst matchState
  readByte h
  readWord h
  passCheck h with hFlat
  simp only [Bool.and_eq_true, beq_iff_eq] at hFlat
  have hFindEq := findLeg_readOnly hFind
  subst checked
  refine ⟨dex, mkt, pfl, slice, pid, parsed, _, i, hParse, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex),
    beq_iff_eq.mp hResolved, hFlat.1, hFlat.2, ?_⟩
  readWords h 3
  obtain ⟨pay, beforePay, hPay, h⟩ := KernelSpecs.do_if_val_jp_ok h
  obtain ⟨hLe, beforeZero, afterZero, afterFree, hSet, hFree, hDust⟩ := claimStores_of_success h
  refine ⟨pay, beforePay, beforeZero, afterZero, afterFree, ?_, hLe, hSet, hFree, hDust, hPay⟩
  intro room
  split at hPay
  · rename_i hZero
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPay
    rcases (Bool.or_eq_true ..).mp hZero with hDen | hPnl
    · change ((Market.read _ _).resolvedDen == 0) = true at hDen
      simp [resolvedPayout, beq_iff_eq.mp hDen, show (0 : UInt64).toNat = 0 from rfl]
    · change ((legAt _ _ _).posPnl == 0) = true at hPnl
      simp [resolvedPayout, beq_iff_eq.mp hPnl, show (0 : UInt64).toNat = 0 from rfl]
  · exact (MathAuto.mulDiv64_lift room hPay).2.1
/-- The selected slot and the clock sample are shared by both successful
refresh branches. A normal refresh may subsequently free the slot. -/
theorem handleRefreshLeg_spec {input : Ptr} {s post : SvmState} (h : handleRefreshLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed clockPre clockPost afterFind : SvmState) (slot i : UInt64) (flag : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    Percolator.Core.Kernels.getClockSlot clockPre = .ok slot clockPost ∧ i.toNat < 8 ∧
    flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ ((flag = 2 ∧ ∃ probePre marked : SvmState,
    Leg.set_bankruptMark (legPtrAt (AccountView.dataPtr pfl) i) 1 probePre = .ok () marked ∧
    Leg.set_lastRefreshSlot (legPtrAt (AccountView.dataPtr pfl) i) slot marked = .ok () post) ∨
    (flag = 0 ∧ ∃ shortfall : UInt64, ∃ settled : SvmState,
    settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr pfl) i slot false afterFind = .ok shortfall settled ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i settled = .ok () post)) := by
  unfold handleRefreshLeg at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipSteps h 3
  readByte h
  passCheck h with hStatus
  peel h with slot clockPost hClock
  readWord h
  peel h with i afterFind hFind
  passCheck h with hIndex
  peel h with matched matchState hMarket
  have hMarketEq := ((Leg.require_market_ok_iff _ _ _ _ _).mp hMarket).2
  subst matchState
  have hi := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex)
  obtain ⟨flag, flagState, hFlag, h⟩ := KernelSpecs.do_if_val_jp_ok h
  have flagRead : flag = (if slice.len ≥ 2 then afterFind.readU8 (slice.ptr + 1) else 0) ∧ flagState = afterFind := by
    split at hFlag <;> rename_i hc
    · simpa only [ite_eq_left hc, loadU8_ok_iff] using hFlag
    · simpa only [ite_eq_right hc, pure_ok_iff] using hFlag
  obtain ⟨flagRead, sameState⟩ := flagRead
  subst flagState
  refine ⟨dex, mkt, pfl, slice, pid, parsed, _, clockPost, afterFind, slot, i, flag, hParse, hClock, hi, flagRead, ?_⟩
  rcases ifRun h with ⟨probe, h⟩ | ⟨_, h⟩
  · refine Or.inl ⟨beq_iff_eq.mp probe, ?_⟩
    skipSteps h 3
    obtain ⟨_, _, _, h⟩ := KernelSpecs.do_if_val_jp_ok h
    skipSteps h 9
    peel h with _ marked hMark
    exact ⟨_, marked, hMark, h⟩
  · passCheck h with zero
    peel h with shortfall settled hSet
    exact Or.inr ⟨beq_iff_eq.mp zero, shortfall, settled, hSet, h⟩
/-- Typed record readback and array frame for the two stores of a bankruptcy
probe. The frame hypotheses describe the account layout, independently of the
probe's arithmetic checks. -/
theorem bankruptProbe_readback {d f i slot : Ptr} {pre marked post : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hd : SpanValid d Dex.size)
    (hdf : spansDisjoint d Dex.size f portfolioLayout.totalSize) (hi : i.toNat < 8)
    (hMark : Leg.set_bankruptMark (legPtrAt f i) 1 pre = .ok () marked)
    (hStamp : Leg.set_lastRefreshSlot (legPtrAt f i) slot marked = .ok () post) :
    legAt post f i = { legAt pre f i with bankruptMark := 1, lastRefreshSlot := slot } ∧
    PortfolioHeader.read post f = PortfolioHeader.read pre f ∧ Dex.read post d = Dex.read pre d ∧
    ∀ j : UInt64, j.toNat < 8 → j ≠ i → legAt post f j = legAt pre f j := by
  have hArray := portfolioLayout.frame_of_spanValid hf
  have hv := portfolioLayout.slot_spanValid hArray hi
  have mark := Leg.set_bankruptMark_memStackOr_struct _ _ _ _ hv hMark
  have stamp := Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ hv hStamp
  have h1 := (Leg.read_after_set_bankruptMark _ _ _ _ hv hMark).1
  have h2 := (Leg.read_after_set_lastRefreshSlot _ _ _ _ hv hStamp).1
  rw [h1] at h2
  have hhs : spansDisjoint f PortfolioHeader.size (portfolioLayout.slotPtr f i) Leg.size :=
    portfolioLayout.hdr_disj_slot hArray hi
  refine ⟨h2, ?_, ?_, ?_⟩
  · svm_frame_close
  · have within : (legPtrAt f i).toNat = f.toNat + 144 + i.toNat * 104 := hArray.slotPtr_toNat hi
    have hd2 : spansDisjoint d Dex.size (portfolioLayout.slotPtr f i) Leg.size := by
      change d.toNat + 136 ≤ (legPtrAt f i).toNat ∨ (legPtrAt f i).toNat + 104 ≤ d.toNat
      change d.toNat + 136 ≤ f.toNat ∨ f.toNat + 976 ≤ d.toNat at hdf
      omega
    have hd3 : spansDisjoint d Dex.size f PortfolioHeader.size := by
      change d.toNat + 136 ≤ f.toNat ∨ f.toNat + 144 ≤ d.toNat
      change d.toNat + 136 ≤ f.toNat ∨ f.toNat + 976 ≤ d.toNat at hdf
      omega
    svm_frame_close
  · intro j hj hne
    have hjv := portfolioLayout.slot_spanValid hArray hj
    have hdisj : spansDisjoint (portfolioLayout.slotPtr f i) Leg.size
        (portfolioLayout.slotPtr f j) Leg.size :=
      portfolioLayout.slot_disj_other hArray hi hj (Ne.symm hne)
    show Leg.read post (portfolioLayout.slotPtr f j) = Leg.read pre (portfolioLayout.slotPtr f j)
    svm_frame_close
private theorem packedMask (size tag : UInt64) (ht : tag &&& 3 = tag) : (((size <<< 8) ||| tag) &&& 3) = tag := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ht' := congrArg (fun w : UInt64 => w.toBitVec.getLsbD i) ht
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and] at ht'
  rw [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h : i < 2
  · have h8 : ¬ 8 ≤ i := by omega
    have hz : (size <<< 8).toBitVec.getLsbD i = false := by simp [h8]
    rw [hz, Bool.false_or, ht']
  · have hz : (UInt64.toBitVec 3).getLsbD i = false := by
      change (2 ^ 2 - 1 : Nat).testBit i = false
      rw [Nat.testBit_two_pow_sub_one, decide_eq_false h]
    rw [hz, Bool.and_false]
    rwa [hz, Bool.and_false] at ht'
/-- The two account counts used by this handler have the same executable CPI
body as the TypedCpiExt wrapper. The wrapper's additional count guard reduces
to true in both cases. -/
theorem matcherCpi_single {prog ctx req : Ptr} {size : UInt64} : cpiCallMatcher prog ctx 0 0 req ((size <<< 8) ||| 1) =
    callExternalSigned1 prog ⟨req, ((size <<< 8) ||| 1) >>> 8⟩ ctx 1 := by
  unfold cpiCallMatcher callExternalSigned1 callExternalSigned
  simp only [packedMask size 1 (by decide), show ¬ (1 : UInt64) ≥ 2 by decide,
    show ((1 : UInt64) == 3) = false by decide, show ((1 : UInt64) == 2) = false by decide,
    show ((1 : UInt64) == 1) = true by decide, Bool.true_or, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]
theorem matcherCpi_three {prog ctx extra lp req : Ptr} {size : UInt64} :
    cpiCallMatcher prog ctx extra lp req ((size <<< 8) ||| 3) =
    callExternalSigned3 prog ⟨req, ((size <<< 8) ||| 3) >>> 8⟩ ctx 1 extra 0 lp 0 := by
  unfold cpiCallMatcher callExternalSigned3 callExternalSigned
  simp only [packedMask size 3 (by decide), show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide,
    show ((3 : UInt64) == 1) = false by decide, show ((3 : UInt64) == 2) = false by decide,
    Bool.false_or, ↓reduceIte, show SolanaM.require true Err.invalidInstructionData = pure () by rfl, pure_bind]
  simp only [bind_assoc]
section MatcherCpiFrame
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  (b : TxSlotBundle c metas signers ix progId n)
/-- Every canonical account other than the context keeps its account data
across the one-account matcher call. The frame applies to any CPI handler,
including one governed by `CpiPolicyAgave`. -/
theorem matcherCpi_single_preserves {ctx : Fin n} {callee request size : Ptr} {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty))
    (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) 0 0 request ((size <<< 8) ||| 1) pre = .ok () post) :
    ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  rw [matcherCpi_single] at h
  have frame := b.callExternalSigned1_bundle_preserves_other_slots hCtx hPre hHeader room.1 room.2 h
  intro j hNd hNe
  exact (frame.2.2.2.2.2.2 j hNd (by
    simp only [show ((1 : UInt8) != 0) = true by decide, ↓reduceIte, List.mem_singleton]
    exact fun he => hNe (Fin.ext he))).2
/-- The same isolation holds with the extra account and the LP portfolio passed
read-only. The quantified slots include the DEX, both portfolios and the markets. -/
theorem matcherCpi_three_preserves {ctx extra lp : Fin n} {callee request size : Ptr}
    {pre post : SvmState} {dirty : List Nat}
    (hCtx : b.nonDup ctx = true) (hExtra : b.nonDup extra = true) (hLp : b.nonDup lp = true)
    (hPre : MemStackOr b.sPre pre (b.inDirtySlots dirty)) (hHeader : AccMemUnchanged b.sPre pre (b.slotPtr ctx.val) 88)
    (hExtraHeader : AccMemUnchanged b.sPre pre (b.slotPtr extra.val) 88)
    (hLpHeader : AccMemUnchanged b.sPre pre (b.slotPtr lp.val) 88) (room : StackRoom pre 257)
    (h : cpiCallMatcher callee (b.slotPtr ctx.val) (b.slotPtr extra.val) (b.slotPtr lp.val)
    request ((size <<< 8) ||| 3) pre = .ok () post) : ∀ j : Fin n, b.nonDup j = true → j ≠ ctx →
    AccMemUnchanged pre post (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size) := by
  rw [matcherCpi_three] at h
  have frame := b.callExternalSigned3_bundle_preserves_other_slots hCtx hExtra hLp
    hPre hHeader hExtraHeader hLpHeader room.1 room.2 h
  intro j hNd hNe
  exact (frame.2.2.2.2.2.2 j hNd (by
    simp only [show ((1 : UInt8) != 0) = true by decide,
      show ((0 : UInt8) != 0) = false by decide, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.mem_singleton]
    exact fun he => hNe (Fin.ext he))).2
end MatcherCpiFrame
private theorem closeSide_run {m raw : Ptr} {side : UInt8} {wd : Bool} {s t : SvmState} (h : (if side == SIDE_LONG then
    closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff raw wd
    else closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff raw wd) s = .ok () t) :
    closeSingleLegSide m (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff) raw wd s = .ok () t := by
  by_cases he : side = SIDE_LONG <;> simpa only [beq_iff_eq, he, ↓reduceIte] using h
/-- Successful clearing flattens the target position and decreases the market's
active-position count by one at the checked subtraction. In an active market,
the close kernel additionally requires the selected side's OI to be zero. -/
theorem handleClearDeadLeg_spec {input : Ptr} {s post : SvmState} (h : handleClearDeadLeg input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
    (parsed beforeClose beforeFlat afterSide beforeCount afterCount : SvmState)
    (i slot raw count : UInt64) (status side : UInt8),
    DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
    i.toNat < 8 ∧ (status = STATUS_ACTIVE ∨ status = STATUS_WINDDOWN) ∧ side ≠ SIDE_FLAT ∧ 0 < raw ∧
    closeSingleLegSide (AccountView.dataPtr mkt) (if side = SIDE_LONG then Market.oiLongOff else Market.oiShortOff)
    (if side = SIDE_LONG then Market.rawBasisLongOff else Market.rawBasisShortOff)
    (if side = SIDE_LONG then Market.adlLongOff else Market.adlShortOff)
    raw (status == STATUS_WINDDOWN) beforeClose = .ok () beforeFlat ∧
    Leg.set_side (legPtrAt (AccountView.dataPtr pfl) i) SIDE_FLAT beforeFlat = .ok () afterSide ∧
    Leg.set_rawBasis (legPtrAt (AccountView.dataPtr pfl) i) 0 afterSide = .ok () beforeCount ∧
    (Market.sub_activeLegs (AccountView.dataPtr mkt) 1) beforeCount = .ok count afterCount ∧
    count.toNat + 1 = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat ∧ ∃ synced : SvmState,
    syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) i slot afterCount = .ok () synced ∧
    freeLegIfEmpty (AccountView.dataPtr pfl) i synced = .ok () post := by
  unfold handleClearDeadLeg at h
  peel h with accounts parsed hParse
  rcases accounts with ⟨dex, mkt, pfl, slice, pid⟩
  dsimp only at h
  skipSteps h 3
  readByte h
  passCheck h with hStatus
  simp only [Bool.or_eq_true, beq_iff_eq] at hStatus
  peel h with slot clockState hClock
  readWord h
  peel h with i legState hFind
  passCheck h with hIndex
  skipStep h -- target market key
  peel h with side sideState hSide
  peel h with raw rawState hRaw
  passCheck h with hOpen
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hOpen
  peel h with sf settled hSettle
  -- Both paths reconverge at the same side-dependent close and checked decrement.
  rcases ifRun h with ⟨hShortfall, h⟩ | ⟨hSolvent, h⟩ <;>
    (first
     | have hPositive := hShortfall
       skipSteps h 3 -- number of accounts; market array; market pointer
       rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩ <;>
         skipSteps h 8 -- cursor, context allocation and stores, and freshness walk
     | skip)
  all_goals
    obtain ⟨⟨⟩, beforeFlat, hClose, h⟩ := KernelSpecs.do_if_val_jp_ok h
    peel h with _ afterSide hSetSide
    peel h with _ beforeCount hSetRaw
    peel h with count afterCount hCount
    peel h with _ synced hSync
    obtain ⟨hEnough, _, hCountNat, _⟩ := (subU64At_ok_iff ..).mp hCount
    change 1 ≤ (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat at hEnough
    change count.toNat = (Market.read beforeCount (AccountView.dataPtr mkt)).activeLegs.toNat - 1 at hCountNat
    refine ⟨dex, mkt, pfl, slice, pid, parsed, _, beforeFlat, afterSide, beforeCount, afterCount,
      i, slot, raw, count, _, side, hParse, UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIndex),
      hStatus, hOpen.1, hOpen.2, closeSide_run hClose, hSetSide, hSetRaw, hCount, by omega, synced, hSync, h⟩
/-- Each actual iteration validates its quote before entering either trade core.
The trace retains both the quote state and the core entry and exit states. -/
inductive MatcherSettlement (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlement dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 → i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty → (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost)) →
      MatcherSettlement dex taker lp ctx (i + 1) corePost post → MatcherSettlement dex taker lp ctx i s post
theorem settleMatcherOffersLoop_spec {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : settleMatcherOffersLoop dex taker lp ctx i s = .ok () post) : MatcherSettlement dex taker lp ctx i s post := by
  rw [settleMatcherOffersLoop] at h
  by_cases hi : i < MAX_LEGS
  · rw [dite_eq_left hi] at h
    have hi8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    readWord h
    rcases ifRun h with ⟨hk, h⟩ | ⟨hk, h⟩
    · readWord h
      readWords h 4
      readBytes h 2
      readWords h 2
      peel h with quote quotePost hQuote
      rcases quote with ⟨price, qty⟩
      dsimp only at h
      have hv := matcherLeg_valid hQuote
      skipSteps h 5
      rcases ifRun h with ⟨hNet, h⟩ | ⟨hPlain, h⟩
      · peel h with ⟨⟩ corePost hTrade
        have hTail := settleMatcherOffersLoop_spec h
        exact MatcherSettlement.leg hi8 hk hQuote hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
          hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
          (Or.inl ⟨beq_iff_eq.mp hNet, hTrade⟩) hTail
      · peel h with ⟨⟩ corePost hTrade
        have hTail := settleMatcherOffersLoop_spec h
        exact MatcherSettlement.leg hi8 hk hQuote hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
          hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
          (Or.inr ⟨fun he => hPlain (beq_iff_eq.mpr he), hTrade⟩) hTail
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      exact MatcherSettlement.done (Or.inr (UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_not_gt fun hn => hk (UInt64.lt_iff_toNat_lt.mpr hn))))
  · rw [dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact MatcherSettlement.done (Or.inl (Nat.le_of_not_gt fun hn => hi (UInt64.lt_iff_toNat_lt.mpr hn)))
termination_by 8 - i.toNat
decreasing_by
  all_goals
    rw [nextIndex hi8]
    omega
/-- Successful matching gives a CPI result at which the returned header is
valid and from which the actual settlement loop is reached. -/
theorem handleTradeWithMatcher_spec {input : Ptr} {s post : SvmState}
    (h : handleTradeWithMatcher input s = .ok () post) : ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
    (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
    ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
    (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨ cpiCallMatcher prog ctx 0 0 request
    (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
    MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
    (AccountView.dataPtr lp) args 0 settlePre post := by
  unfold handleTradeWithMatcher at h
  peel h with source parsePre hParse
  rcases source with ⟨n, first, slice, pid⟩
  dsimp only at h
  passCheck h with hMin
  peel h with k8 stateK hK8
  passCheck h with hK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  passCheck h with hCount
  passCheck h with hLength
  peel h with accounts parsed hAccounts
  rcases accounts with ⟨dex, taker, owner, lp, prog, ctx, otherIx, otherProg⟩
  dsimp only at h
  skipSteps h 14 -- first market cursor … zero matcher context probe
  passCheck h with hBound
  skipSteps h 2
  passCheck h with hExec
  skipSteps h 3 -- external program; context owner; context size
  passCheck h with hSize
  readWord h -- previous sequence
  skipSteps h 2
  peel h with request reqState hReq
  peel h with context contextState hContext -- context buffer
  skipSteps h 2
  readWord h -- LP capital
  skipSteps h 10 -- request capital … context slot
  peel h with extra afterMarkets hOffers
  rcases ifRun h with ⟨hExtraPresent, h⟩ | ⟨hExtraMissing, h⟩ <;>
    (first
     | have hPresent := hExtraPresent
       skipStep h -- distinct extra account marker
       passCheck h with hExtra
     | skip) <;>
    peel h with called afterCpi hCpi
  all_goals
    peel h with validated headerState hHeader
    have hHeaderFields := matcherHeader_valid hHeader
    skipSteps h 12 -- freshness buffer … settlement context count
    peel h with stored settlePre hStore
    first
    | exact ⟨dex, taker, lp, prog, ctx, k8.toUInt64, _, request, context, _, afterCpi, settlePre,
        hK.1, hK.2, Or.inl ⟨extra, hCpi⟩, hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1,
        settleMatcherOffersLoop_spec h⟩
    | exact ⟨dex, taker, lp, prog, ctx, k8.toUInt64, _, request, context, _, afterCpi, settlePre,
        hK.1, hK.2, Or.inr hCpi, hHeaderFields.1, hHeaderFields.2.1, hHeaderFields.2.2.1,
        settleMatcherOffersLoop_spec h⟩
#print axioms handleRefreshLeg_spec
#print axioms handleTrade_spec
#print axioms handleLiquidate_spec
#print axioms handleClearDeadLeg_spec
#print axioms handleClaimResolved_spec
private theorem tradePkzRule {β : Type} {p : Ptr} {f : Bool → SolanaM β} {s s' : SvmState} {r : β}
    (h : (Percolator.Core.Kernels.pubkeyIsZero p >>= f) s = .ok r s') :
    f (decide (readPubkey s p = Pubkey.zero)) s = .ok r s' :=
  PeelFrameAuto.bind_pubkeyIsZero_ok h
private theorem tradeExecFlag {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k) {i : Fin k}
    (hnd : b.nonDup i = true) (h : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) ≠ 0) :
    (b.acct i).executable = true := by
  have hBnd := b.validInput.slotsValid i.val
    (by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.lt_of_lt_of_le i.isLt b.hLen)
  unfold ValidAccSlot at hBnd
  have hnd' := b.hNonDup i hnd
  have hIsDup : (b.specs[i.val]'(by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false := hnd'
  rw [hIsDup] at hBnd
  simp only [Bool.false_eq_true, ↓reduceIte] at hBnd
  have hFlds := txAccSpecs_nonDup_fields c metas signers (Nat.lt_of_lt_of_le i.isLt b.hLen) hnd'
  have hEx : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) =
      if (b.acct i).executable then 1 else 0 := hBnd.2.2.2.1.trans hFlds.2.2.2.2.2.1
  rw [hEx] at h
  cases hex : (b.acct i).executable
  · simp [hex] at h
  · rfl

private theorem pfl_key_field {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler)
    {iP iD : Fin k} (hndP : b.nonDup iP = true) (hndD : b.nonDup iD = true) {pA : ChainAcct}
    (hpSome : c.accts (b.key iP) = some pA) (hpSz : PflOff.size.toNat ≤ pA.data.size)
    {fld : PortfolioHeader → Pubkey} {off : UInt64}
    (hfld : ∀ (s : SvmState) (p : Ptr), fld (PortfolioHeader.read s p) = readPubkey s (p + off))
    (hReq : readPubkey (b.sPreCpi hCpi) (AccountView.dataPtr (b.slotPtr iP.val) + off) =
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr iD.val))) :
    fld (PortfolioHeader.readBytes pA.data) = b.key iD := by
  have hAc : b.acct iP = pA := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, hpSome]
  have hPre := PortfolioHeader.readBytes_eq_read_pre b hndP (hAc ▸ Nat.le_trans (by decide) hpSz)
  rw [hAc] at hPre
  rw [hPre, hfld]
  exact (b.sPreCpi_readPubkey hCpi _).symm.trans (hReq.trans
    ((b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr hndD)))
private theorem pfl_ctx_ne_zero {a : ChainAcct} {s s' : SvmState} {p : Ptr}
    (hR : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p) (hs : ∀ q, readPubkey s' q = readPubkey s q)
    (hne : ¬ readPubkey s' (PortfolioHeader.ptr_matcherCtx p) = Pubkey.zero) :
    (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero := by
  rw [hR]
  exact fun hz => hne ((hs _).trans hz)
private theorem acct_some_of_size {c : Chain} {key : Pubkey} (h : 0 < (c.acctOrEmpty key).data.size) :
    ∃ a, c.accts key = some a ∧ c.acctOrEmpty key = a := by
  unfold Chain.acctOrEmpty at *
  cases hc : c.accts key with
  | none => simp [hc] at h
  | some a => exact ⟨a, rfl, by simp⟩
private theorem acct_some_of_exec {c : Chain} {key : Pubkey} (h : (c.acctOrEmpty key).executable = true) :
    ∃ a, c.accts key = some a ∧ a.executable = true := by
  unfold Chain.acctOrEmpty at h
  cases hc : c.accts key with
  | none => simp [hc] at h
  | some a => exact ⟨a, rfl, by simpa [hc] using h⟩
private theorem ge16_pos {K v : UInt64} (hK : K ≤ MAX_LEGS) (h : v ≥ 16 + K * 16) : 0 < v.toNat := by
  have h1 := UInt64.le_iff_toNat_le.mp h
  have h2 := UInt64.le_iff_toNat_le.mp hK
  have h8 : MAX_LEGS.toNat = 8 := by decide
  rw [UInt64.toNat_add, UInt64.toNat_mul] at h1
  simp only [h8] at h2
  have h16 : (16 : UInt64).toNat = 16 := rfl
  rw [h16] at h1
  rw [Nat.mod_eq_of_lt (by omega : K.toNat * 16 < 2 ^ 64)] at h1
  rw [Nat.mod_eq_of_lt (by omega : 16 + K.toNat * 16 < 2 ^ 64)] at h1
  omega
/-- **Op 23 (`TradeWithMatcher`) serialized-transaction authorization.** A successful compiled
`handleTradeWithMatcher` on the serialized transaction (`ValidSerializedInput`) forces five facts.
The taker authority slot is a transaction signer. The taker portfolio is program-owned with `owner` equal to
that slot's key. The LP portfolio is program-owned with a non-zero `matcherCtx` equal to the context slot's key.
The matcher program slot is an executable account distinct from this program, and the context account is owned
by it. The CPI targets exactly those serialized slots. -/
theorem handleTradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey}
    (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler) {post : SvmState}
    (h : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat txIx.size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = txProg ∧
        (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, c.accts (b.key 3) = some a ∧ a.owner = txProg ∧
        (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, c.accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, c.accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi =
          .ok () afterCpi) := by
  unfold handleTradeWithMatcher at h
  svm_symexec h
  obtain ⟨⟨dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, ixS, pidS⟩, s1, hUnp, h⟩ :=
    (bind_ok_iff _ _ _ _ _).mp h
  unfold TradeWithMatcherPrefixAccs.unpack LeanSVM.Verify.unpack6 at hUnp
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, ixP, pidP⟩, s2, hk, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hUnp
  obtain ⟨⟨⟩, rfl⟩ := (pure_ok_iff _ _ _ _).mp h2
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers txIx txProg hCpi hB
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5⟩ := hv.parseStrict6_ok hk
  dsimp only at h
  svm_symexec h using [tradePkzRule]
  have hLm : 6 ≤ metas.length := txAccSpecs_length .. ▸ hL
  let b : TxSlotBundle c metas signers txIx txProg 6 := mkStrictBundle hB hLm fun i => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  peel h with curSlot sClk hClk
  skipStep h
  peel h with request reqState hReq
  peel h with context contextState hContext
  skipSteps h 2
  readWord h
  skipSteps h 10
  peel h with extra afterMarkets hOffers
  have hPI := hv.parseIxOnly_valid
  rw [hPI] at hparse
  cases hparse
  have hSlot : ∀ i : Nat, b.slotPtr i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i := fun _ => rfl
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = txProg :=
    (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have hAcctOf : ∀ (i : Fin 6) {a : ChainAcct}, c.accts (b.key i) = some a → b.acct i = a := fun i a ha => by
    rw [TxSlotBundle.acct, Chain.acctOrEmpty, ha]
  have hSg : b.sPre.readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 := hrequireSigner
  have hPflOwned : ∀ i : Fin 6, accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) =
      readPubkey (b.sPreCpi hCpi) b.progIdPtr → (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) =
      PflOff.size → (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = MAGIC_PORTFOLIO →
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = txProg ∧ a.data.size = PflOff.size.toNat ∧
        PortfolioHeader.readBytes a.data = PortfolioHeader.read b.sPre (b.dataPtr i.val) := by
    intro i hO hLn hMg
    obtain ⟨a, ha, hao, has, -, -⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i)
      (by decide) (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
    refine ⟨a, ha, hao, has, ?_⟩
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd i)
      (hAcctOf i ha ▸ Nat.le_trans (by decide) (Nat.le_of_eq has.symm))
    rwa [hAcctOf i ha] at hPre
  obtain ⟨tA, htA, htO, htS, htR⟩ := hPflOwned 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨lA, hlA, hlO, hlS, hlR⟩ := hPflOwned 3 howned_4 howned_1_2 howned_2_2
  have hOwnerF := pfl_key_field b hCpi (iP := 1) (iD := 2) (nd 1) (nd 2) htA (Nat.le_of_eq htS.symm)
    (fld := PortfolioHeader.owner) (off := PortfolioHeader.ownerOff) (fun _ _ => rfl) hkey_2
  have hCtxF := pfl_key_field b hCpi (iP := 3) (iD := 5) (nd 3) (nd 5) hlA (Nat.le_of_eq hlS.symm)
    (fld := PortfolioHeader.matcherCtx) (off := PortfolioHeader.matcherCtxOff) (fun _ _ => rfl) hkey_3
  have hCtxNz := pfl_ctx_ne_zero hlR (b.sPreCpi_readPubkey hCpi) hreq_4
  have hExec := tradeExecFlag b (nd 4) hreq_5
  have hk4 : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr (4 : Fin 6).val)) = b.key 4 :=
    (b.sPreCpi_readPubkey hCpi _).trans (b.lift_read_keyPtr (nd 4))
  have hProgNe : b.key 4 ≠ txProg := fun hEq => hkeyNe_1 (hk4.trans (hEq.trans hOwnP.symm))
  have hI5 := b.slot_info (nd 5)
  have hCtxOwn : (b.acct 5).owner = b.key 4 :=
    hI5.2.2.2.2.1.symm.trans (((b.sPreCpi_readPubkey hCpi _).symm.trans hkey_4).trans hk4)
  have hSz5 : 0 < (c.acctOrEmpty (b.key 5)).data.size := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hLn : (serializeTxWithCpi c metas signers txIx txProg hCpi).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset) = 0 :=
      (b.sPreCpi_readU64 hCpi _).trans (hI5.2.2.2.2.2.2.1.trans (by
        change UInt64.ofNat (c.acctOrEmpty (b.key 5)).data.size = 0
        rw [h0]
        rfl))
    have := ge16_pos hreq_1.2 hreq_6
    rw [hLn] at this
    exact absurd this (by decide)
  obtain ⟨cA, hcA, hcAe⟩ := acct_some_of_size hSz5
  obtain ⟨mA, hmA, hmAx⟩ := acct_some_of_exec hExec
  have hK := hreq_1
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · skipStep h
    obtain ⟨_, h⟩ := LeanSVM.Verify.bind_require_ok h
    peel h with called afterCpi hCall
    exact ⟨b, nd, hv, hSg, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hSg, ⟨tA, htA, htO, hOwnerF⟩,
      ⟨lA, hlA, hlO, hCtxF, hCtxNz⟩, acct_some_of_exec hExec, hProgNe, ⟨cA, hcA, hcAe ▸ hCtxOwn⟩,
      _, request, _, afterCpi, hK.1, hK.2, Or.inl ⟨extra, hCall⟩⟩
  · peel h with called afterCpi hCall
    exact ⟨b, nd, hv, hSg, (b.slot_info (nd 2)).2.2.2.2.2.2.2.1.mp hSg, ⟨tA, htA, htO, hOwnerF⟩,
      ⟨lA, hlA, hlO, hCtxF, hCtxNz⟩, acct_some_of_exec hExec, hProgNe, ⟨cA, hcA, hcAe ▸ hCtxOwn⟩,
      _, request, _, afterCpi, hK.1, hK.2, Or.inr hCall⟩
/-- **`Core.dispatch` at `op = 23`.** The same authorization facts hold for the serialized-transaction run of
`Core.dispatch` whose instruction-data opcode byte is `IxOp.tradeWithMatcher`. -/
theorem dispatch_tradeWithMatcher_auth_spec {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {txIx : ByteArray} {txProg : Pubkey} (hB : AgaveTxBounds c metas signers txIx) (hCpi : VerifyCpiHandler)
    {post : SvmState} {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (hParse : parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) =
      .ok (n, first, ix, pid) (serializeTxWithCpi c metas signers txIx txProg hCpi))
    (hOp : (serializeTxWithCpi c metas signers txIx txProg hCpi).readU8 ix.ptr = IxOp.tradeWithMatcher)
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers txIx txProg hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers txIx txProg 6, (∀ i, b.nonDup i = true) ∧
      ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat txIx.size) ∧
      (b.sPreCpi hCpi).readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 ∧ b.key 2 ∈ signers ∧
      (∃ a, c.accts (b.key 1) = some a ∧ a.owner = txProg ∧
        (PortfolioHeader.readBytes a.data).owner = b.key 2) ∧
      (∃ a, c.accts (b.key 3) = some a ∧ a.owner = txProg ∧
        (PortfolioHeader.readBytes a.data).matcherCtx = b.key 5 ∧
        (PortfolioHeader.readBytes a.data).matcherCtx ≠ Pubkey.zero) ∧
      (∃ a, c.accts (b.key 4) = some a ∧ a.executable = true) ∧ b.key 4 ≠ txProg ∧
      (∃ a, c.accts (b.key 5) = some a ∧ a.owner = b.key 4) ∧
      ∃ (k : UInt64) (request : Ptr) (beforeCpi afterCpi : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧
        ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi =
          .ok () afterCpi) := by
  apply handleTradeWithMatcher_auth_spec hB hCpi (post := post)
  unfold Percolator.Core.dispatch at h
  obtain ⟨⟨n', f', ix', p'⟩, s1, hP, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  rw [hParse] at hP
  obtain ⟨⟨⟩, rfl⟩ := hP
  dsimp only at h
  obtain ⟨_, s2, hReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq
  obtain ⟨op, s3, hLd, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff _ _ _ _ _).mp hLd
  rw [u64_add_0, hOp] at h
  simp (config := { decide := true }) only [↓reduceIte] at h
  exact h
#print axioms handleTradeWithMatcher_spec
#print axioms handleTradeWithMatcher_auth_spec
#print axioms dispatch_tradeWithMatcher_auth_spec
end Percolator.Verify.TypedTradeAndLiqSpecs
