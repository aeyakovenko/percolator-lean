import Percolator.Verify.TypedReduceOnlyAdmission
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedReduceOnlyForwardPrefix

open LeanSVM.Verify.ExecAuto
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter
open Percolator.Verify.TypedCompanionSuite Percolator.Verify.TypedReduceOnlyAdmission

theorem findPflLegSlotLoop_exists (fData mid i : UInt64) (s : SvmState) :
    ∃ r, findPflLegSlotLoop fData mid i s = .ok r s := by
  rw [findPflLegSlotLoop]
  by_cases hi : i < MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    have hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hadd : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨r, hr⟩ := findPflLegSlotLoop_exists fData mid (i + 1) s
    by_cases hm : ((s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true)
    · exact ⟨i, by svm_fwd⟩
    · exact ⟨r, by svm_fwd using [hr]⟩
  · simp only [hi, ↓reduceDIte]
    exact ⟨MAX_LEGS, rfl⟩
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  have _hlt : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hi
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have _hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega



private theorem lookup_from (fData mid k i : UInt64) (s : SvmState)
    (hk : k < MAX_LEGS) (hi : i.toNat ≤ k.toNat)
    (hit : (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.active) != 0 &&
      s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.marketId) == mid) = true)
    (first : ∀ j : UInt64, j.toNat < k.toNat →
      (s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.marketId) == mid) = false) :
    findPflLegSlotLoop fData mid i s = .ok k s := by
  have hkn := UInt64.lt_iff_toNat_lt.mp hk
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hil : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rw [findPflLegSlotLoop]
  simp only [hil, ↓reduceDIte]
  by_cases he : i = k
  · subst i
    svm_fwd
  · have hn : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (i.toNat + 1) % 2 ^ 64 = i.toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hne : i.toNat ≠ k.toNat := fun h => he (UInt64.toNat_inj.mp h)
    have hlt : i.toNat < k.toNat := by omega
    have hm := first i hlt
    have hno : ¬ (s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true := by
      rw [hm]
      decide
    have next := lookup_from fData mid k (i + 1) s hk (by omega) hit first
    simpa only [loadU8, loadU64, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
      hm, Bool.false_eq_true, ↓reduceIte] using next
termination_by k.toNat - i.toNat
decreasing_by omega

theorem findPflLegSlotLoop_returns_slot (fData mid k : UInt64) (s : SvmState)
    (hk : k < MAX_LEGS)
    (active : s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.active) ≠ 0)
    (market : s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.marketId) = mid)
    (first : ∀ j : UInt64, j < k →
      (s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.marketId) == mid) = false) :
    findPflLegSlotLoop fData mid 0 s = .ok k s := by
  apply lookup_from fData mid k 0 s hk (Nat.zero_le _)
  · exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr active, beq_iff_eq.mpr market⟩
  · exact fun j hj => first j (UInt64.lt_iff_toNat_lt.mpr hj)

theorem checkedAdd64_exists (a b : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := checkedAdd64_succeeds a b s h

theorem checkedSub64_exists (a b err : UInt64) (s : SvmState) (h : b.toNat ≤ a.toNat) :
    checkedSub64 a b err s = .ok (a - b) s := checkedSub64_succeeds a b err s h

open LeanSVM.Math in
theorem mulDiv64_exists (a b d : UInt64) (s : SvmState) (hd : d ≠ 0)
    (bound : a.toNat * b.toNat / d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    ∃ q t, mulDiv64 a b d s = .ok q t ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧
      StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨q, t, run, eq, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s hd bound room
  exact ⟨q, t, run, eq, step, fun x hx => frame x (fun h => hx (Or.inl h))⟩

theorem getClockSlotAndTs_exists (s : SvmState) (room : StackRoom s 41)
    (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) t ∧ StackStep s t 40 ∧
      MemStackOr s t (fun _ => False) := by
  have hlo : 40 ≤ s.stackSp.toNat := by
    have := room.1
    omega
  have hn : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    exact UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr hlo)
  have nz : s.stackSp - 40 ≠ 0 := by
    intro h
    have hz := congrArg UInt64.toNat h
    change (s.stackSp - 40).toNat = 0 at hz
    rw [hn] at hz
    have := room.1
    omega
  have ha : (s.stackSp - 40).toNat % 8 = 0 := by omega
  have hb : (s.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    have := room.2
    omega
  have run : TxExecution (fun _ => False) getClockSlotAndTs s
      (fun r t => r = (s.slot, s.unixTimestamp) ∧ t.stackSp = s.stackSp - 40) := by
    unfold getClockSlotAndTs
    svm_fwd
    simp_all only [UInt64.add_zero,
      show (40 + 7 &&& 18446744073709551608 : UInt64) = 40 from rfl]
    exact ⟨trivial, trivial⟩
  obtain ⟨r, t, cert, rfl, sp⟩ := run
  refine ⟨t, cert.run, ?_, cert.mem⟩
  unfold StackStep
  rw [sp, hn]
  exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩

/-- Concrete custom-feed layout, including key and owner pinning. -/
theorem parseOracleFeed_exists (feed : AccountView) (key owner fid : Ptr)
    (pin stale : Bool) (age slot ts : UInt64) (s : SvmState)
    (hk : readPubkey s (AccountView.keyPtr feed) = readPubkey s key)
    (ho : readPubkey s (AccountView.ownerPtr feed) = readPubkey s owner)
    (len : s.readU64 (feed + ABI.accDataLenOffset) ≥ FeedOff.size)
    (magic : s.readU32 (AccountView.dataPtr feed + FeedOff.magic) = MAGIC_FEED)
    (fresh : (slot ≥ s.readU64 (AccountView.dataPtr feed + FeedOff.publishSlot) &&
      slot - s.readU64 (AccountView.dataPtr feed + FeedOff.publishSlot) ≤ age) = true)
    (price : (s.readU64 (AccountView.dataPtr feed + FeedOff.price) > 0 &&
      s.readU64 (AccountView.dataPtr feed + FeedOff.price) ≤ MAX_PRICE) = true) :
    ∃ r, parseOracleFeed feed key owner fid FEED_CUSTOM pin stale age slot ts s = .ok r s := by
  change ∃ r, (do
    SolanaM.require (← pubkeyEq (AccountView.keyPtr feed) key) OErr.feedMismatch
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) owner) Err.illegalOwner
    let dLen ← AccountView.dataLen feed
    let fData := AccountView.dataPtr feed
    SolanaM.require (dLen ≥ FeedOff.size) Err.accountDataTooSmall
    SolanaM.require ((← loadU32 fData FeedOff.magic) == MAGIC_FEED) PErr.invalidMagic
    let p ← loadU64 fData FeedOff.price
    let c ← loadU64 fData FeedOff.conf
    let pub ← loadU64 fData FeedOff.publishSlot
    let fresh := slot ≥ pub && slot - pub ≤ age
    if !fresh then
      if stale then return (0, 0)
      else SolanaM.fail OErr.feedStale
    SolanaM.require (p > 0 && p ≤ MAX_PRICE) PErr.invalidParams
    return (p, c)) s = .ok r s
  have hkey := (pubkeyEq_ok_iff (AccountView.keyPtr feed) key true s s).mpr
    ⟨by simp only [hk, decide_true], rfl⟩
  have howner := (pubkeyEq_ok_iff (AccountView.ownerPtr feed) owner true s s).mpr
    ⟨by simp only [ho, decide_true], rfl⟩
  refine ⟨(s.readU64 (AccountView.dataPtr feed + FeedOff.price),
    s.readU64 (AccountView.dataPtr feed + FeedOff.conf)), ?_⟩
  simp only [Bind.bind, SolanaM.bind, hkey, howner, SolanaM.require, AccountView.dataLen,
    loadU32, loadU64, rawLoadU32, rawLoadU64, len, magic, beq_self_eq_true,
    fresh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, price, Pure.pure, SolanaM.pure]

private def rewardMin (d : Ptr) (equity : UInt64) : SolanaM Unit := do
  if equity > 0 then
    let old ← loadU64 d AmmOff.minEquity
    if old == 0 || equity < old then storeU64 d AmmOff.minEquity equity

private def rewardAccrue (d : Ptr) (auth price slot : UInt64) : SolanaM Unit := do
  if auth > 0 then
    if (← loadU64 d AmmOff.exitRequestSlot) == 0 then
      let fills ← loadU64 d AmmOff.totalFillCount
      let vol ← loadU64 d AmmOff.totalVolumeQty
      let notional ← loadU64 d AmmOff.totalVolumeNotional
      let active ← loadU64 d AmmOff.cumActiveSlots
      let last ← loadU64 d AmmOff.lastRewardSlot
      let n ← LeanSVM.Math.mulDiv64 auth price POS_SCALE
      let dt := if slot > last then slot - last else 0
      storeU64 d AmmOff.totalFillCount (ammSatAdd64 fills 1)
      storeU64 d AmmOff.totalVolumeQty (ammSatAdd64 vol auth)
      storeU64 d AmmOff.totalVolumeNotional (ammSatAdd64 notional n)
      storeU64 d AmmOff.cumActiveSlots (ammSatAdd64 active dt)
      storeU64 d AmmOff.lastRewardSlot slot

private theorem rewardMin_exists (d : Ptr) (equity : UInt64) (s : SvmState)
    (hv : SpanValid d AmmOff.size) :
    ExecOk (rewardMin d equity) s
      (fun _ t => t.stackSp = s.stackSp) := by
  have hm := hv.field_noWrap (off := AmmOff.minEquity) (w := 8) (by decide)
  unfold rewardMin
  by_cases he : equity > 0
  · by_cases hmin : (s.readU64 (d + AmmOff.minEquity) == 0 ||
        decide (equity < s.readU64 (d + AmmOff.minEquity))) = true
    all_goals svm_fwd
    rfl
  · svm_fwd

private theorem rewardAccrue_exists (d : Ptr) (auth price slot : UInt64) (s : SvmState)
    (hv : SpanValid d AmmOff.size) (room : StackRoom s 8)
    (bound : auth.toNat * price.toNat / POS_SCALE.toNat < 2 ^ 64) :
    ExecOk (rewardAccrue d auth price slot) s
      (fun _ t => StackStep s t 8) := by
  have hf := hv.field_noWrap (off := AmmOff.totalFillCount) (w := 8) (by decide)
  have hq := hv.field_noWrap (off := AmmOff.totalVolumeQty) (w := 8) (by decide)
  have hn := hv.field_noWrap (off := AmmOff.totalVolumeNotional) (w := 8) (by decide)
  have ha := hv.field_noWrap (off := AmmOff.cumActiveSlots) (w := 8) (by decide)
  have hr := hv.field_noWrap (off := AmmOff.lastRewardSlot) (w := 8) (by decide)
  unfold rewardAccrue
  by_cases hau : auth > 0
  · by_cases hex : (s.readU64 (d + AmmOff.exitRequestSlot) == 0) = true
    all_goals svm_fwd
    all_goals unfold StackStep
    all_goals try simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    all_goals first
      | omega
      | (rcases ‹_ ∨ _› with hsp | hsp
         all_goals rw [hsp]
         all_goals first
           | omega
           | (rw [UInt64.toNat_sub_of_le s.stackSp 8
                (UInt64.le_iff_toNat_le.mpr room.1)]
              change s.stackSp.toNat - 8 ≤ s.stackSp.toNat - 8 ∧
                s.stackSp.toNat - 8 ≤ s.stackSp.toNat
              omega))
  · svm_fwd
    exact StackStep.refl s 8

/-- Saturating counters need a non-overflow bound only for the notional division. -/
theorem updateAmmRewardCounters_exists (d : Ptr) (authMag feedP equity slot : UInt64)
    (s : SvmState) (hv : SpanValid d AmmOff.size) (room : StackRoom s 8)
    (bound : authMag.toNat * feedP.toNat / POS_SCALE.toNat < 2 ^ 64) :
    ∃ t, updateAmmRewardCounters d authMag feedP equity slot s = .ok () t ∧
      MemStackOr s t (inSpan d AmmOff.size) ∧ StackStep s t 8 := by
  obtain ⟨u, t, pre, sp⟩ := rewardMin_exists d equity s hv
  have room' : StackRoom t 8 := by simpa only [StackRoom, sp] using room
  obtain ⟨v, z, post, step⟩ := rewardAccrue_exists d authMag feedP slot t hv room' bound
  cases u
  cases v
  have run : updateAmmRewardCounters d authMag feedP equity slot s = .ok () z := by
    have eq : updateAmmRewardCounters d authMag feedP equity slot =
        (rewardMin d equity >>= fun _ => rewardAccrue d authMag feedP slot) := by
      unfold updateAmmRewardCounters rewardMin rewardAccrue
      funext w
      by_cases he : equity > 0
      · simp only [he, ↓reduceIte, Bind.bind, SolanaM.bind, loadU64, rawLoadU64]
        split
        · rfl
        · rfl
      · simp only [he, ↓reduceIte]
        rfl
    rw [eq]
    exact (bind_ok_iff ..).mpr ⟨(), t, pre, post⟩
  refine ⟨z, run, ?_, ?_⟩
  · unfold updateAmmRewardCounters at run
    svm_symexec +split run
    all_goals first
      | (subst z
         exact MemStackOr.refl s _)
      | skip
    all_goals intro x hx
    all_goals apply hframe.mem x
    all_goals intro hw
    all_goals apply hx
    all_goals rcases hw with low | writes
    all_goals first
      | exact Or.inl (Nat.lt_of_lt_of_le low room.2)
      | (right
         change d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 1856
         simp only [SymExec.WSpan, UInt64.toNat_add, AmmOff.totalFillCount,
           AmmOff.totalVolumeQty, AmmOff.totalVolumeNotional, AmmOff.cumActiveSlots,
           AmmOff.lastRewardSlot, AmmOff.minEquity, UInt64.toNat_ofNat,
           Nat.reducePow, Nat.reduceMod] at writes
         have hvalid := hv.2
         change d.toNat + 1856 < 2 ^ 64 at hvalid
         have := x.toNat_lt
         omega)
  · simpa only [StackStep, sp] using step

theorem persistAmmInvLegacy_exists (ctx sPtr : Ptr) (decay auth inv : UInt64) (side : UInt8)
    (s : SvmState) (_hv : SpanValid ctx AmmOff.size)
    (hs : SpanValid sPtr AmmOff.slotStride)
    (inside : ∀ x, inSpan sPtr AmmOff.slotStride x → inSpan ctx AmmOff.size x) :
    ∃ t, persistAmmInvLegacy sPtr decay auth inv side s = .ok () t ∧
      MemStackOr s t (inSpan ctx AmmOff.size) ∧ t.stackSp = s.stackSp ∧
      (decay = 0 → auth > 0 →
        t.readU64 (sPtr + AmmSlotOff.lastAmmInv) = inv ∧
        t.readU8 (sPtr + AmmSlotOff.lastAmmSide) = side) := by
  have hi := hs.field_noWrap (off := AmmSlotOff.lastAmmInv) (w := 8) (by decide)
  have hb := hs.field_noWrap (off := AmmSlotOff.lastAmmSide) (w := 1) (by decide)
  have total : ∃ t, persistAmmInvLegacy sPtr decay auth inv side s = .ok () t := by
    unfold persistAmmInvLegacy
    split
    all_goals svm_fwd
  obtain ⟨t, run⟩ := total
  refine ⟨t, run, ?_⟩
  unfold persistAmmInvLegacy at run
  svm_symexec +split run
  · refine ⟨?_, ?_, fun _ _ => ⟨by svm_frame_close, by svm_frame_close⟩⟩
    · have f1 : MemStackOr s s₁ (inSpan ctx AmmOff.size) := by
        rw [hs₁]
        apply MemStackOr.of_acc_writesWithin
          (WritesWithin.weaken (fun x hx => inside x (hs.inSpan_sub
            (off := AmmSlotOff.lastAmmInv) (by decide) hx))
            (WritesWithin.rawStoreU64 (sPtr + AmmSlotOff.lastAmmInv) inv hi.2.1))
        rfl
      have f2 : MemStackOr s₁ t (inSpan ctx AmmOff.size) := by
        rw [hs₂]
        apply MemStackOr.of_acc_writesWithin
          (WritesWithin.weaken (fun x hx => inside x (hs.inSpan_sub
            (off := AmmSlotOff.lastAmmSide) (by decide) hx))
            (WritesWithin.rawStoreU8 (sPtr + AmmSlotOff.lastAmmSide) side))
        rfl
      exact f1.trans_same f2
    · apply UInt64.toNat_inj.mp
      unfold StackStep at hstack
      omega
  · rw [hpost]
    exact ⟨MemStackOr.refl _ _, rfl, fun hz hp => False.elim (hc ⟨hz, hp⟩)⟩

/-- Compose a clock result and a read-only parser result with the confidence gate. -/
theorem AmmFeedAcceptedFrom_exists (s before : SvmState) (slot : Ptr) (feed : AccountView)
    (cs ct price conf : UInt64) (room : StackRoom before 8)
    (clock : getClockSlotAndTs s = .ok (cs, ct) before)
    (parsed : parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (before.readU8 (slot + AmmSlotOff.feedType))
      ((before.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (before.readU64 (slot + AmmSlotOff.maxFeedAge)) cs ct before = .ok (price, conf) before)
    (bound : price.toNat * (before.readU64 (slot + AmmSlotOff.maxConfBps)).toNat /
      BPS_DEN.toNat < 2 ^ 64)
    (confidence : conf.toNat ≤ price.toNat * (before.readU64 (slot + AmmSlotOff.maxConfBps)).toNat /
      BPS_DEN.toNat) :
    ∃ t, AmmFeedAcceptedFrom s slot feed t ∧
      MemStackOr before t (fun _ => False) ∧ StackStep before t 8 := by
  obtain ⟨q, t, run, hq, step, frame⟩ := mulDiv64_exists price
    (before.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN before (by decide) bound room
  refine ⟨t, ⟨before, before, cs, ct, price, conf, q, clock, parsed, run, ?_⟩, frame, step⟩
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- The accepted-feed predicate covers all four layouts. Its parser step is read-only. -/
theorem parseOracleFeed_of_accepted {s after : SvmState} {slot : Ptr} {feed : AccountView}
    (accepted : AmmFeedAcceptedFrom s slot feed after) :
    ∃ before cs ct r, getClockSlotAndTs s = .ok (cs, ct) before ∧
      parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
        (slot + AmmSlotOff.feedId) (before.readU8 (slot + AmmSlotOff.feedType))
        ((before.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
        (before.readU64 (slot + AmmSlotOff.maxFeedAge)) cs ct before = .ok r before := by
  obtain ⟨before, parsed, cs, ct, p, c, _, clock, run, _, _⟩ := accepted
  have he := parse_pure run
  rw [he] at run
  exact ⟨before, cs, ct, (p, c), clock, run⟩

/-- Natural-number specification of the saturating subtraction used by the quote's flow branch. -/
theorem saturatingSub64 (a b : UInt64) :
    (if a ≥ b then a - b else 0).toNat = a.toNat - b.toNat := by
  split
  · exact UInt64.toNat_sub_of_le a b ‹b ≤ a›
  · simp only [UInt64.le_iff_toNat_le] at *
    change 0 = a.toNat - b.toNat
    omega

/-- Positive reducing inventory and positive caps give a positive, inventory-bounded fill. -/
theorem reducing_clamp (requested cap inv : UInt64) (hr : 0 < requested.toNat)
    (hc : 0 < cap.toNat) (hi : 0 < inv.toNat) :
    let raw := if requested < cap then requested else cap
    let fill := if raw > inv then inv else raw
    0 < fill.toNat ∧ fill.toNat = min (min requested.toNat cap.toNat) inv.toNat ∧ fill ≤ inv := by
  dsimp only
  split
  all_goals split
  all_goals simp only [UInt64.le_iff_toNat_le]
  all_goals simp only [UInt64.lt_iff_toNat_lt] at *
  all_goals omega

/-- Every allocated AMM slot, including its legacy inventory fields, lies in the context. -/
theorem ammSlot_in_context (ctx i : UInt64) (hv : SpanValid ctx AmmOff.size) (hi : i < MAX_LEGS) :
    let p := ctx + AmmOff.slotsBase + i * AmmOff.slotStride
    SpanValid p AmmOff.slotStride ∧
      ∀ x, inSpan p AmmOff.slotStride x → inSpan ctx AmmOff.size x := by
  have hin := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 8 at hin
  have hc := hv.2
  change ctx.toNat + 1856 < 2 ^ 64 at hc
  have hp : (ctx + AmmOff.slotsBase + i * AmmOff.slotStride).toNat =
      ctx.toNat + 384 + i.toNat * 184 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotsBase, AmmOff.slotStride,
      UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hp]
    have := hv.1
    omega
  · change (ctx + AmmOff.slotsBase + i * AmmOff.slotStride).toNat + 184 < 2 ^ 64
    rw [hp]
    omega
  · intro x hx
    change _ ≤ x.toNat ∧ x.toNat < _ + 184 at hx
    change ctx.toNat ≤ x.toNat ∧ x.toNat < ctx.toNat + 1856
    rw [hp] at hx
    omega

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedReduceOnlyForwardPrefix."

end Percolator.Verify.TypedReduceOnlyForwardPrefix

