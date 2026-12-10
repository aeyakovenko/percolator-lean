import Percolator.Verify.TypedKernelSpecs
import Percolator.Layout
import LeanSVM.Verify
import Percolator.Matcher
import Percolator.OracleAdapter
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.EwmaOracle
import LeanSVM.Verify.Token2022Specs
import Percolator.LimitMatcher
import LeanSVM.Verify.DoStep

namespace Percolator.Verify.TypedCompanionFixes

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator.OracleAdapter

/-! ### Notional-weighted discount -/

/-- The matched portion of either side gets half the base spread. Integer rounding
    can only reduce the discount, including when the side total is zero. -/
theorem matcher_notional_weighted_discount_bound (B S h : Nat) (isBuy : Bool) :
    let sideTotal := if isBuy then B else S
    let discount := Matcher.notionalDiscountNat h (min B S) sideTotal
    discount ≤ h / 2 ∧
    (B = S → 0 < B → discount = h / 2) ∧
    discount * sideTotal ≤ (h / 2) * min B S := by
  dsimp only [Matcher.notionalDiscountNat]
  have hT : B = S → (if isBuy then B else S) = B := fun h => by cases isBuy <;> simp [h]
  have hM : min B S ≤ if isBuy then B else S := by
    cases isBuy <;> simp [Nat.min_le_left, Nat.min_le_right]
  generalize (if isBuy then B else S) = total at hT hM ⊢
  refine ⟨?_, fun hEq hPos => ?_, Nat.div_mul_le_self _ _⟩
  · rcases Nat.eq_zero_or_pos total with rfl | hp
    · simp
    · exact (Nat.div_le_iff_le_mul hp).2 (by
        have := Nat.mul_le_mul_left (h / 2) hM
        omega)
  · subst hEq
    rw [hT rfl, Nat.min_self, Nat.mul_div_cancel _ hPos]

theorem matcher_one_atom_opposite (h : Nat) (hBps : h ≤ 10_000) :
    Matcher.notionalDiscountNat h (min 1_000_000 1) 1_000_000 = 0 := by
  change ((h / 2) * 1) / 1_000_000 = 0
  apply Nat.div_eq_of_lt
  omega

/-! #### Arithmetic used by the executable quote path -/

private def notionalValue (n : Matcher.Notional) : Nat :=
  n.hi.toNat * 2 ^ 64 + n.lo.toNat

private theorem mulHiNat (a b : UInt64) :
    (Core.Kernels.mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 :=
  Core.Kernels.Specs.mulHi64_spec a b

private theorem notional_compare (a b : Matcher.Notional) :
    a.le b = true ↔ notionalValue a ≤ notionalValue b := by
  unfold Matcher.Notional.le notionalValue
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  have := a.lo.toNat_lt
  have := b.lo.toNat_lt
  omega

private theorem notional_scale (a : Matcher.Notional) (factor : UInt64)
    (fits : notionalValue a * factor.toNat < 2 ^ 128) :
    notionalValue (a.scale factor) = notionalValue a * factor.toNat := by
  unfold Matcher.Notional.scale notionalValue at *
  have h1 := a.hi.toNat_lt
  have h2 := Nat.div_add_mod (a.lo.toNat * factor.toNat) (2 ^ 64)
  rw [Nat.add_mul, Nat.mul_right_comm] at fits ⊢
  have h3 : a.hi.toNat * factor.toNat < 2 ^ 64 := by omega
  have hh : (a.hi * factor).toNat = a.hi.toNat * factor.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h3]
  rw [u64_add_toNat_noWrap, hh, mulHiNat, UInt64.toNat_mul]
  · omega
  · rw [hh, mulHiNat]
    omega

private theorem notional_add_product (a : Matcher.Notional) (qty mark : UInt64)
    (fits : notionalValue a + qty.toNat * mark.toNat < 2 ^ 128) :
    notionalValue (a.addProduct qty mark) = notionalValue a + qty.toNat * mark.toNat := by
  unfold Matcher.Notional.addProduct notionalValue at *
  have h1 := a.lo.toNat_lt
  have h2 := Nat.div_add_mod (qty.toNat * mark.toNat) (2 ^ 64)
  have hc : (if a.lo + qty * mark < a.lo then (1 : UInt64) else 0).toNat =
      (a.lo.toNat + qty.toNat * mark.toNat % 2 ^ 64) / 2 ^ 64 := by
    split <;> rename_i h <;>
      simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_mul] at h ⊢ <;> simp <;> omega
  have hh : (a.hi + Core.Kernels.mulHi64 qty mark).toNat =
      a.hi.toNat + qty.toNat * mark.toNat / 2 ^ 64 := by
    rw [u64_add_toNat_noWrap, mulHiNat]
    rw [mulHiNat]
    omega
  rw [u64_add_toNat_noWrap, hh, hc]
  · simp only [UInt64.toNat_add, UInt64.toNat_mul]
    omega
  · rw [hh, hc]
    omega

private theorem searchDiscount_correct
    (side numerator : Matcher.Notional) (limit : UInt64) (q : Nat)
    (limitBound : limit.toNat ≤ 5000) (qBound : q ≤ limit.toNat)
    (accept : ∀ candidate : UInt64, candidate.toNat ≤ limit.toNat →
      ((side.scale candidate).le numerator = true ↔ candidate.toNat ≤ q)) :
    ∀ (n : Nat) (discount bit : UInt64), bit.toNat = 2 ^ n → bit.toNat ≤ 4096 →
      discount.toNat ≤ q → q < discount.toNat + 2 * bit.toNat →
      (Matcher.searchDiscount side numerator limit discount bit).toNat = q := by
  have step (discount bit : UInt64) (pos : 0 < bit.toNat) (bound : bit.toNat ≤ 4096)
      (lower : discount.toNat ≤ q) (upper : q < discount.toNat + 2 * bit.toNat) :
      ∃ next : UInt64, Matcher.searchDiscount side numerator limit discount bit =
        Matcher.searchDiscount side numerator limit next (bit / 2) ∧
        next.toNat ≤ q ∧ q < next.toNat + bit.toNat := by
    have hBit : bit > 0 := UInt64.lt_iff_toNat_lt.mpr pos
    have hNext : (discount + bit).toNat = discount.toNat + bit.toNat :=
      u64_add_toNat_noWrap (by omega)
    rw [Matcher.searchDiscount]
    simp only [hBit, ↓reduceDIte]
    by_cases fit : (discount + bit).toNat ≤ q
    · have hLimit := Nat.le_trans fit qBound
      refine ⟨_, ?_, by omega, by omega⟩
      simp only [UInt64.le_iff_toNat_le, hLimit, decide_true, (accept _ hLimit).2 fit, Bool.true_and,
        ↓reduceIte]
    · refine ⟨discount, ?_, lower, by omega⟩
      have reject : ¬ ((discount + bit) ≤ limit && (side.scale (discount + bit)).le numerator) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
        exact fun ⟨hLimit, hAccept⟩ => fit ((accept _ hLimit).1 hAccept)
      simp only [reject, Bool.false_eq_true, ↓reduceIte]
  intro n
  induction n with
  | zero =>
    intro discount bit bitValue bound lower upper
    obtain ⟨next, hStep, hLower, hUpper⟩ := step discount bit (by omega) bound lower upper
    have hHalf : ¬ bit / 2 > 0 := fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.toNat_div] at this
      change 0 < bit.toNat / 2 at this
      omega
    rw [hStep, Matcher.searchDiscount]
    simp only [hHalf, ↓reduceDIte]
    omega
  | succ n ih =>
    intro discount bit bitValue bound lower upper
    obtain ⟨next, hStep, hLower, hUpper⟩ := step discount bit (by omega) bound lower upper
    have halfValue : (bit / 2).toNat = 2 ^ n := by
      rw [UInt64.toNat_div, bitValue, Nat.pow_succ, show (2 : UInt64).toNat = 2 by rfl,
        Nat.mul_div_cancel _ (by decide)]
    rw [hStep]
    exact ih _ _ halfValue (by omega) hLower (by omega)

/-- The executable bps search computes the same floor as the natural-number
    specification. The operands here are the original two-word notionals. -/
theorem matcher_searchDiscount_exact (side matched : Matcher.Notional) (halfSp : UInt64)
    (sidePositive : 0 < notionalValue side)
    (matchedBound : notionalValue matched ≤ notionalValue side)
    (spreadBound : halfSp.toNat ≤ 10_000)
    (wideBound : notionalValue side * 5000 < 2 ^ 128) :
    (Matcher.searchDiscount side (matched.scale (halfSp / 2)) (halfSp / 2) 0 4096).toNat =
      Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue side) := by
  let half := halfSp / 2
  let q := Matcher.notionalDiscountNat halfSp.toNat (notionalValue matched) (notionalValue side)
  have hHalf : half.toNat = halfSp.toNat / 2 := rfl
  have hHalfBound : half.toNat ≤ 5000 := by omega
  have hNumerator : notionalValue (matched.scale half) = half.toNat * notionalValue matched := by
    rw [notional_scale, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul matchedBound hHalfBound) wideBound
  have hQ : q ≤ half.toNat := by
    unfold q Matcher.notionalDiscountNat
    rw [← hHalf]
    apply (Nat.div_le_iff_le_mul sidePositive).2
    have hMul := Nat.mul_le_mul_left half.toNat matchedBound
    omega
  have hAccept (candidate : UInt64) (bounded : candidate.toNat ≤ half.toNat) :
      (side.scale candidate).le (matched.scale half) = true ↔ candidate.toNat ≤ q := by
    rw [notional_compare, notional_scale side candidate, hNumerator]
    · unfold q Matcher.notionalDiscountNat
      rw [← hHalf, Nat.le_div_iff_mul_le sidePositive, Nat.mul_comm (notionalValue side)]
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_trans bounded hHalfBound)) wideBound
  exact searchDiscount_correct side (matched.scale half) half q hHalfBound hQ hAccept
    12 0 4096 rfl (by decide) (Nat.zero_le q) (Nat.lt_of_le_of_lt (Nat.le_trans hQ hHalfBound) (by decide))

/-! ### Hybrid carry gate -/

theorem basePublicationId_pure (feed : AccountView) (feedType : UInt8) :
    PureM (basePublicationId feed feedType) := by
  unfold basePublicationId
  repeat first
    | apply PureM.ite <;> intro _
    | apply PureM.loadU64
    | apply PureM.bind (PureM.loadU32 _ _) <;> intro _
    | apply PureM.pure

theorem prepareHybridBase_pure (adp mkt feed percProg : AccountView) (adpLen curSlot : UInt64)
    (feedType : UInt8) (baseValid : Bool) :
    PureM (prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid) := by
  unfold prepareHybridBase requireHybridFallback
  repeat first
    | apply PureM.ite <;> intro _
    | apply PureM.bind (PureM.require _ _) <;> intro _
    | apply PureM.bind (PureM.loadU64 _ _) <;> intro _
    | apply PureM.bind (PureM.pubkeyEq _ _) <;> intro _
    | apply PureM.bind (PureM.dataLen _) <;> intro _
    | apply PureM.bind (basePublicationId_pure _ _) <;> intro _
    | apply PureM.pure

/-- The executed fallback guard rejects an expired carry before any continuation
    can run, regardless of the continuation's CPI handler or its writes. -/
private theorem hybrid_fallback_guard_expired {α : Type}
    (curSlot lastValidBaseSlot horizon : UInt64) (s : SvmState)
    (continueCrank : Unit → SolanaM α)
    (expired : curSlot.toNat - lastValidBaseSlot.toNat > horizon.toNat) :
    (requireHybridFallback curSlot lastValidBaseSlot horizon >>= continueCrank) s =
      .err OErr.feedStale s := by
  have hOrder : lastValidBaseSlot ≤ curSlot :=
    UInt64.le_iff_toNat_le.mpr (by omega)
  have hAge : ¬ curSlot - lastValidBaseSlot ≤ horizon := fun hLe => by
    have hNat := UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_sub_of_le _ _ hOrder] at hNat
    omega
  simp [requireHybridFallback, hAge, SolanaM.require, Bind.bind, SolanaM.bind, SolanaM.fail]

/-- The carry branch reads the validated market's horizon and the adapter's
    persisted base clock. The caller supplies the rest of the crank as the
    continuation, so rejection leaves the CPI trace and market bytes intact. -/
theorem oracleAdapter_hybrid_ah_horizon_bounded {α : Type}
    (adp mkt feed percProg : AccountView) (curSlot : UInt64) (feedType : UInt8)
    (baseValid : Bool) (s : SvmState) (continueCrank : UInt64 → SolanaM α)
    (ownerOk : pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg) s = .ok true s)
    (sizeOk : AccountView.dataLen mkt s = .ok MktOff.size s)
    (noNewBase : baseValid = false ∨ ∃ id,
      basePublicationId feed feedType s = .ok id s ∧
      id ≠ 0xffffffffffffffff ∧
      id + 1 ≤ s.readU64 (AccountView.dataPtr adp + AdpOff.lastBaseId))
    (expired : curSlot.toNat -
        (s.readU64 (AccountView.dataPtr adp + AdpOff.lastValidBaseSlot)).toNat >
        (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)).toNat) :
    (prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot feedType baseValid >>=
        continueCrank) s = .err OErr.feedStale s := by
  have hAge := hybrid_fallback_guard_expired curSlot
    (s.readU64 (AccountView.dataPtr adp + AdpOff.lastValidBaseSlot))
    (s.readU64 (AccountView.dataPtr mkt + MktOff.maxStaleness)) s (fun _ => pure (0 : UInt64)) expired
  unfold prepareHybridBase
  rcases noNewBase with rfl | ⟨id, hRead, hId, hOld⟩ <;>
    by_cases hZ : s.readU64 (AccountView.dataPtr adp + AdpOff.lastBaseId) = 0 <;>
    (try cases baseValid) <;>
    simp_all [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure, loadU64, rawLoadU64,
      gt_iff_lt, ← UInt64.not_le]

/-- Carries and quote-only changes yield the zero sentinel. The post-CPI commit
    leaves all adapter state unchanged for that sentinel. -/
theorem oracleAdapter_carry_preserves_base_clock (aData : Ptr) (curSlot : UInt64) (s : SvmState) :
    commitBasePublication aData 0 curSlot s = .ok () s := by
  simp [commitBasePublication, Pure.pure, SolanaM.pure]

/-- Only the appended hybrid state may be written by the post-CPI commit. -/
theorem commitBasePublication_preserves_config
    {aData : Ptr} {newId curSlot off : UInt64} {s s' : SvmState}
    (committed : commitBasePublication aData newId curSlot s = .ok () s')
    (fits : aData.toNat + AdpOff.hybridSize.toNat < 2 ^ 64)
    (config : off.toNat < AdpOff.size.toNat) :
    s'.mem (aData + off) = s.mem (aData + off) := by
  by_cases hId : newId = 0
  · subst newId
    rw [oracleAdapter_carry_preserves_base_clock] at committed
    cases committed
    rfl
  · unfold commitBasePublication at committed
    simp only [bne_iff_ne, ite_eq_left hId] at committed
    obtain ⟨u, mid, hSlot, hIdWrite⟩ := (do_bind_ok_iff ..).mp committed
    cases u
    have hMid := (storeU64_ok_iff ..).mp hSlot
    have hEnd := (storeU64_ok_iff ..).mp hIdWrite
    obtain ⟨hLegacy, hHybrid, hSlotOff, hIdOff⟩ : AdpOff.size.toNat = 312 ∧
        AdpOff.hybridSize.toNat = 328 ∧ AdpOff.lastValidBaseSlot.toNat = 312 ∧
        AdpOff.lastBaseId.toNat = 320 := ⟨rfl, rfl, rfl, rfl⟩
    have hOff := u64_add_toNat_noWrap (a := aData) (b := off) (by omega)
    have hSlotAddr := u64_add_toNat_noWrap (a := aData) (b := AdpOff.lastValidBaseSlot) (by omega)
    have hIdAddr := u64_add_toNat_noWrap (a := aData) (b := AdpOff.lastBaseId) (by omega)
    rw [hEnd, hMid, mem_writeU64_outside_span _ _ _ _ (by omega),
      mem_writeU64_outside_span _ _ _ _ (by omega)]
    all_goals
      unfold inSpan
      omega

/-! ### Fresh vault receipt authorization -/

private theorem vaultNonDup_pure (acc : AccountView) :
    PureM (PercolatorVault.requireNonDup acc) :=
  PureM.bind (PureM.rawLoadU8 _) fun _ => PureM.require _ _

private theorem vaultAccountCheck_pure (vault : AccountView) (progId : Ptr) :
    PureM (PercolatorVault.checkPvVault vault progId) := by
  unfold PercolatorVault.checkPvVault
  repeat first
    | refine PureM.bind (PureM.pubkeyEq _ _) fun _ => ?_
    | refine PureM.seqRight (PureM.require _ _) ?_
    | refine PureM.bind (PureM.dataLen _) fun _ => ?_
    | refine PureM.bind (PureM.loadU32 _ _) fun _ => ?_
  exact PureM.require _ _

private theorem vaultTokenProgramCheck_pure (tokProg : AccountView) :
    PureM (PercolatorVault.checkSplTokenProg tokProg) := by
  unfold PercolatorVault.checkSplTokenProg
  repeat refine PureM.bind (PureM.loadU64 _ _) fun _ => ?_
  exact PureM.require _ _

/-- Successful fresh initialization of the actual deposit handler implies that
    its second account signed in the incoming state. Both account identity and
    fresh magic are tied to the handler's own parser and receipt cursor. -/
theorem percolatorVault_fresh_receipt_requires_signer
    {input : Ptr} {s s' : SvmState}
    {n : UInt64} {vault receipt : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (parsed : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (cursor : AccountView.nextCursor vault s = .ok receipt s)
    (fresh : s.readU32 (AccountView.dataPtr receipt + PercolatorVault.PvRecOff.magic) = 0)
    (success : PercolatorVault.handleDepositVault input s = .ok () s') :
    AccountView.isSigner receipt s = .ok true s := by
  unfold PercolatorVault.handleDepositVault at success
  obtain ⟨⟨n', vault', ix', progId'⟩, hParse, run⟩ :=
    (do_bind_pure_ok_iff (PureM.parseIxOnly input) ..).mp success
  rw [parsed] at hParse
  cases hParse
  obtain ⟨_, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨receipt', hCursor, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  rw [cursor] at hCursor
  cases hCursor
  obtain ⟨depositor, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  iterate 7 obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.nextCursor _) ..).mp run
  repeat first
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultNonDup_pure _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.isSigner depositor) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.isWritable _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultAccountCheck_pure _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.pubkeyEq _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (vaultTokenProgramCheck_pure _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.loadU64 _ _) ..).mp run
    | obtain ⟨_, _, run⟩ := (do_bind_pure_ok_iff (PureM.dataLen _) ..).mp run
    | obtain ⟨_, run⟩ := (do_require_bind_ok ..).mp run
  obtain ⟨rMagic, hRead, run⟩ := (do_bind_pure_ok_iff (PureM.loadU32 _ _) ..).mp run
  have hZero : rMagic = 0 := (do_readU32_ok hRead).1.trans fresh
  simp only [hZero, beq_self_eq_true, ↓reduceIte] at run
  obtain ⟨signer, hSigner, run⟩ := (do_bind_pure_ok_iff (PureM.isSigner _) ..).mp run
  have hTrue := ((do_require_bind_ok ..).mp run).1
  rwa [hTrue] at hSigner

/-! ### Grok F3/F6/F7/F8 companion guards -/

/-- **F7:** `computeVirtBidsU64` never saturates: success ⇒ the exact `ceil(Q·r/10^6)` is `≤ MAX_VIRT_BIDS`
    (over-cap inputs are rejected with `PErr.invalidParams` instead of inflating `quotePaid`). -/
theorem rewardModule_virtBids_rejects_overcap (p r v : UInt64) (s s' : SvmState)
    (h : RewardModule.computeVirtBidsU64 p r s = .ok v s') : v ≤ RewardModule.MAX_VIRT_BIDS := by
  unfold RewardModule.computeVirtBidsU64 at h
  split at h
  all_goals
    try dsimp only at h
    try svm_peel_all h
    rw [bind_ok_iff] at h
    obtain ⟨w, s1, _, h⟩ := h
    svm_peel_all h
    cases h
    exact hg

/-- **Issue #50 #2 / R18 M3:** `maxEpochPotU64 10^12 = ⌊MAX_VIRT_BIDS·10^6/10^12⌋ = 4_611_686_018_427`. -/
theorem rewardModule_maxEpochPot_at_maxRate (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok 4_611_686_018_427 s1 ∧
      (s1.stackSp = s.stackSp ∨ s1.stackSp = s.stackSp - 8) := by
  obtain ⟨q, s1, hq, hqv, hsp1, -⟩ := LeanSVM.Math.mulDiv64_succeeds
    (RewardModule.MAX_VIRT_BIDS % 1_000_000_000_000) POS_SCALE 1_000_000_000_000 s
    (by decide) (by decide) hsp
  obtain rfl : q = 18427 := UInt64.toNat_inj.mp (hqv.trans (by decide))
  refine ⟨s1, ?_, hsp1⟩
  unfold RewardModule.maxEpochPotU64
  have h1 : ((1_000_000_000_000 : UInt64) == 0) = false := by decide
  have h2' : ¬ (RewardModule.MAX_VIRT_BIDS / 1_000_000_000_000 >
      0xFFFFFFFFFFFFFFFF / POS_SCALE) := by decide
  simp only [h1, h2', Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_iff]
  refine ⟨18427, s1, hq, ?_⟩
  have h3 : (RewardModule.MAX_VIRT_BIDS / 1_000_000_000_000 * POS_SCALE ≤
      RewardModule.MAX_VIRT_BIDS / 1_000_000_000_000 * POS_SCALE + 18427) := by decide
  simp [checkedAdd64, SolanaM.require, bind, pure, h3]
  rfl

/-- **Issue #50 #2 / R18 M3 (`StartEpoch` excess rollover):** on `totalPot = 5·10^12`,
    `resRate = 10^12` the pot is capped (`epochPot + excessRoll = totalPot`, excess `> 0`) and
    `computeVirtBidsU64 epochPot resRate` SUCCEEDS with `virtBids ≤ MAX_VIRT_BIDS`. -/
theorem rewardModule_startEpoch_excess_rollover_conserved (s : SvmState)
    (hsp : 16 ≤ s.stackSp.toNat) :
    let totalPot : UInt64 := 5_000_000_000_000
    let maxPot : UInt64 := 4_611_686_018_427
    let epochPot : UInt64 := if totalPot ≤ maxPot then totalPot else maxPot
    let excessRoll : UInt64 := totalPot - epochPot
    (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok maxPot s1) ∧
    epochPot.toNat + excessRoll.toNat = totalPot.toNat ∧ 0 < excessRoll.toNat ∧
    (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok maxPot s1 ∧
      ∃ v s2, RewardModule.computeVirtBidsU64 epochPot 1_000_000_000_000 s1 = .ok v s2 ∧
        1 ≤ v.toNat ∧ v ≤ RewardModule.MAX_VIRT_BIDS) := by
  intro totalPot maxPot epochPot excessRoll
  obtain ⟨s1, h1, hsp1⟩ := rewardModule_maxEpochPot_at_maxRate s (by omega)
  have hc : epochPot = maxPot := by decide
  refine ⟨⟨s1, h1⟩, by decide, by decide, s1, h1, ?_⟩
  have hsp1' : 8 ≤ s1.stackSp.toNat := by
    rcases hsp1 with h | h <;> rw [h]
    · omega
    · rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
  rw [hc]
  obtain ⟨v0, s0, hv0, hv0v, hsp0, -⟩ := LeanSVM.Math.mulDiv64Ceil_succeeds maxPot
    1_000_000_000_000 POS_SCALE s1 (by decide) (by decide) hsp1'
  have hcc : v0 ≤ RewardModule.MAX_VIRT_BIDS :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq hv0v) (by decide))
  have hvb : v0.toNat = 4_611_686_018_427_000_000 := hv0v.trans (by decide)
  refine ⟨v0, s0, ?_, by omega, hcc⟩
  unfold RewardModule.computeVirtBidsU64
  have ha : (1_000_000_000_000 : UInt64) > POS_SCALE := by decide
  have hb : maxPot / POS_SCALE ≤ RewardModule.MAX_VIRT_BIDS / 1_000_000_000_000 := by decide
  simp [ha, SolanaM.require, bind, pure, hb, SolanaM.bind, SolanaM.pure, hv0, hcc]

theorem oracleAdapter_maxOracleStaleness_rejects_extremes :
    OracleAdapter.MAX_ORACLE_STALENESS = MAX_STALENESS ∧
    ¬ (200_000 ≤ OracleAdapter.MAX_ORACLE_STALENESS) ∧
    ¬ (0xFFFFFFFFFFFFFFFF ≤ OracleAdapter.MAX_ORACLE_STALENESS) := by decide

/-- **F6:** a successful `CrankTrailing` read `status == STATUS_ACTIVE` from the pinned market
    (resolved / wind-down markets are rejected with `PErr.invalidStatus`). -/
theorem limitMatcher_crankTrailing_requires_active (input : Ptr) (s s' : SvmState)
    (h : LimitMatcher.handleCrankTrailing input s = .ok () s') :
    ∃ (ctx mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s1 : SvmState),
      parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, mkt, ix, progId) s1 ∧
      s1.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
  unfold LimitMatcher.handleCrankTrailing at h
  rw [bind_ok_iff] at h
  obtain ⟨⟨ctx, mkt, ix, progId⟩, s1, hParse, h⟩ := h
  dsimp only at h
  svm_peel_all h
  exact ⟨ctx, mkt, ix, progId, s1, hParse, by assumption⟩

/-- **F8:** a successful `checkAmmNoCustomFeedLoop` at slot `i` implies `1 ≤ maxFeedAge ≤ 300`
    (the canonical `OracleAmmMatcher` `InitOracleAmm` range). -/
theorem percolatorVault_ammSlot_feedAge_bounded (mcData : Ptr) (i mcCount : UInt64) (s s' : SvmState)
    (h : PercolatorVault.checkAmmNoCustomFeedLoop mcData i mcCount s = .ok () s') (hi : i < mcCount) :
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    1 ≤ s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ∧
    s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ≤ 300 := by
  rw [PercolatorVault.checkAmmNoCustomFeedLoop] at h
  simp only [hi, dite_true] at h
  svm_peel_all h
  exact ⟨hg.1.2, hg.2⟩

private theorem getClockSlotAndTs_ok {slot ts : UInt64} {s s' : SvmState}
    (h : getClockSlotAndTs s = .ok (slot, ts) s') :
    slot = s.slot ∧ ts = s.unixTimestamp := by
  unfold getClockSlotAndTs at h
  obtain ⟨buf, sAlloc, hAlloc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAlloc
  obtain ⟨rc, sClock, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hRc, h⟩ := bind_require_ok h
  obtain rfl : rc = 0 := beq_iff_eq.mp hRc
  have hBuf : buf ≠ 0 := fun hNull => by
    rw [hNull, (sysGetClock_spec 0 _).1 rfl] at hClock
    cases hClock
  have hValid : buf.toNat < ACC_MEM_LO.toNat ∧ buf.toNat % 8 = 0 := by
    refine Classical.byContradiction fun hBad => ?_
    rw [sysGetClock_abort buf _ (by omega)] at hClock
    cases hClock
  obtain ⟨sWritten, hWritten, hSlot, _, _, _, hTs⟩ :=
    (sysGetClock_spec buf { s with stackSp := buf }).2 hBuf hValid.1 hValid.2
  rw [hWritten] at hClock
  injection hClock with _ hState
  rw [← hState] at h
  svm_peel_all h
  rw [UInt64.add_zero, hSlot, hTs] at h
  obtain ⟨hPair, -⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private theorem parseOracleFeed_pyth_fresh (feed : AccountView) (ek eo ef : Ptr) (pinFid : Bool)
    (maxAge curSlot curTs : UInt64) (quote : UInt64 × UInt64) (s s' : SvmState)
    (h : parseOracleFeed feed ek eo ef FEED_PYTH_V2 pinFid false maxAge curSlot curTs s = .ok quote s') :
    let pubTime := s.readU64 (AccountView.dataPtr feed + PythOff.publishTime)
    (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
    ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨
      (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
    s.readU64 (AccountView.dataPtr feed + PythOff.postedSlot) ≤ curSlot := by
  unfold parseOracleFeed at h
  simp only [show (FEED_PYTH_V2 == FEED_CUSTOM) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at h
  svm_peel_all h
  cases pinFid <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> svm_peel_all h
  all_goals
    have hFresh : ¬ _ := fun hStale => do_fail_ne_ok _ _ _ _ (hg hStale)
    simpa only [Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq, Bool.not_eq_false, and_assoc] using hFresh

open EwmaOracle in
/-- Successful settlement requires an active market (F2) and a strict parse at the configured age
    limit (F1: `settleMaxAge` across feed kinds, the smaller of both for same-kind feeds). For Pyth V2,
    the published timestamp must be fresh against the clock's Unix timestamp, including the parser's
    30-second tolerance for future timestamps. -/
theorem ewmaOracle_triggerSettle_requires_active_and_fresh_pyth (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleTriggerSettle input s = .ok () s') :
    ∃ (n : UInt64) (cfg mkt settleFeed : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (sClock sFeed : SvmState) (quote : UInt64 × UInt64),
      let d := AccountView.dataPtr cfg
      let feedKind := sClock.readU8 (d + EwoOff.settleFeedKind)
      let flags := sClock.readU8 (d + EwoOff.flags)
      let settleMaxAge := sClock.readU64 (d + EwoOff.settleMaxAge)
      let maxFeedAge := sClock.readU64 (d + EwoOff.maxFeedAge)
      let liveKind := sClock.readU8 (d + EwoOff.feedKind)
      let maxAge := if feedKind != liveKind then settleMaxAge else min settleMaxAge maxFeedAge
      let pubTime := sClock.readU64 (AccountView.dataPtr settleFeed + PythOff.publishTime)
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      AccountView.nextCursor cfg s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok settleFeed s ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) sClock ∧
      parseOracleFeed settleFeed (d + EwoOff.settleFeed) (d + EwoOff.settleFeedOwner)
        (d + EwoOff.settleFeedId) feedKind ((flags &&& FLAG_PIN_SETTLE_FID) != 0) false
        maxAge s.slot s.unixTimestamp sClock = .ok quote sFeed ∧
      (feedKind = FEED_PYTH_V2 →
        (pubTime >>> 63) = 0 ∧ (s.unixTimestamp >>> 63) = 0 ∧
        ((pubTime ≤ s.unixTimestamp ∧ s.unixTimestamp - pubTime ≤ maxAge) ∨
          (s.unixTimestamp < pubTime ∧ pubTime - s.unixTimestamp ≤ 30)) ∧
        sClock.readU64 (AccountView.dataPtr settleFeed + PythOff.postedSlot) ≤ s.slot) := by
  unfold EwmaOracle.handleTriggerSettle at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hParse, h⟩ := h
  dsimp only at h
  obtain ⟨_, h⟩ := bind_require_ok h
  rw [do_bind_pure_ok_iff (PureM.nextCursor cfg)] at h
  obtain ⟨mkt, hMkt, h⟩ := h
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at h
  obtain ⟨settleFeed, hFeed, h⟩ := h
  svm_peel_all h
  have hActive : s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := hg
  obtain ⟨⟨curSlot, curTs⟩, sClock, hClock, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := getClockSlotAndTs_ok hClock
  dsimp only at h
  svm_peel_all h
  obtain ⟨quote, sFeed, hOracle, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ageSel (c : Bool) (a b : UInt64) :
      (if (c || a < b) = true then a else b) = if c = true then a else min a b := by
    cases c
    · simp only [Bool.false_or, UInt64.min_def, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      by_cases hLt : a.toNat < b.toNat
      · simp [hLt, Nat.le_of_lt hLt]
      · by_cases hEq : a.toNat = b.toNat
        · obtain rfl := UInt64.toNat_inj.mp hEq
          simp
        · simp [hLt, show ¬ a.toNat ≤ b.toNat by omega]
    · simp
  rw [ageSel] at hOracle
  refine ⟨n, cfg, mkt, settleFeed, ix, progId, sClock, sFeed, quote,
    hParse, hMkt, hFeed, hActive, hClock, hOracle, ?_⟩
  intro hPyth
  rw [hPyth] at hOracle ⊢
  exact parseOracleFeed_pyth_fresh _ _ _ _ _ _ _ _ _ _ _ hOracle

private theorem rejectMintExt_ok {tm len : UInt64} {ty : UInt16} {s s' : SvmState}
    (h : RewardModule.rejectMintExt tm len ty s = .ok () s') :
    s' = s ∧ LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.rejectMintExt at h
  obtain ⟨off, s1, hf, hr⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain rfl := (LeanSVM.Verify.Token2022Specs.findExtensionOffset_ok_iff.mp hf).1
  obtain ⟨hc, hs⟩ := bind_require_ok (f := fun _ => (pure () : SolanaM Unit)) (by simpa using hr)
  obtain rfl : off = 0 := by simpa using hc
  simp [pure, SolanaM.pure] at hs
  exact ⟨by simp [hs], hf⟩

private theorem rejectMintExt_bind {tm len : UInt64} {ty : UInt16} {β : Type} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (RewardModule.rejectMintExt tm len ty >>= f) s = .ok r s') :
    LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s ∧ f () s = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  cases u
  obtain ⟨rfl, hf⟩ := rejectMintExt_ok h1
  exact ⟨hf, h2⟩

/-- **F3:** a successful `RewardModule.checkToken2022MintTlv` is state-preserving, rejects the
    multisig length `355`, and found none of the unsafe extension types (via the verified
    `LeanSVM.Token2022.findExtensionOffset` walk, which itself rejects unknown types `> 28` and bad
    tails). `TransferFeeConfig (1)` is intentionally absent from the list. -/
theorem rewardModule_token2022_rejects_unsafe_extensions (tm len : UInt64) (s s' : SvmState)
    (h : RewardModule.checkToken2022MintTlv tm len s = .ok () s') :
    s' = s ∧ len ≠ 355 ∧
    ∀ ty ∈ [3, 4, 6, 9, 10, 12, 14, 16, 24, 25, 26, 28],
      LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.checkToken2022MintTlv at h
  obtain ⟨hc, h⟩ := bind_require_ok h
  repeat obtain ⟨_, h⟩ := rejectMintExt_bind h
  obtain ⟨rfl, _⟩ := rejectMintExt_ok h
  refine ⟨rfl, by simpa using hc, ?_⟩
  intro ty hty
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Percolator.Verify.TypedCompanionFixes
