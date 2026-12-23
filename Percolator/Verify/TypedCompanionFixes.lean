import Percolator.Verify.PromiseLimitBook
import Percolator.Verify.AbstractKernelSpecs
import Percolator.OracleAdapter
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.EwmaOracle
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.SharePoolMath
import Percolator.Oracles.Proofs.EwmaSettle
import Percolator.Vault.Proofs.VaultDslEq
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
namespace Percolator.Verify.TypedCompanionFixes
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open Percolator.OracleAdapter
/-! ### Hybrid carry gate -/
theorem basePublicationId_pure (feed : AccountView) (feedType : UInt8) : PureM (basePublicationId feed feedType) := by
  unfold basePublicationId
  exact SvmPeel.PureOp.pureM
theorem prepareHybridBase_pure (adp mkt feed percProg : AccountView) (adpLen curSlot : UInt64) (feedType : UInt8)
    (baseValid : Bool) : PureM (prepareHybridBase adp mkt feed percProg adpLen curSlot feedType baseValid) := by
  letI : SvmPeel.PureOp (basePublicationId feed feedType) := ⟨basePublicationId_pure feed feedType⟩
  unfold prepareHybridBase requireHybridFallback
  intro state result tail execution
  split at execution
  all_goals svm_peel_all execution
  all_goals try split at execution
  all_goals try svm_peel_all execution
  all_goals simp_all
theorem oracleAdapter_hybrid_ah_horizon_bounded {α : Type} (adp mkt feed percProg : AccountView) (curSlot : UInt64)
    (feedType : UInt8) (baseValid : Bool) (s : SvmState) (continueCrank : UInt64 → SolanaM α) (ownerOk : pubkeyEq
    (ownerPtr mkt) (keyPtr percProg) s = .ok true s) (sizeOk : AccountView.dataLen mkt s = .ok MktOff.size s)
    (noNewBase : baseValid = false ∨ ∃ id, basePublicationId feed feedType s = .ok id s ∧ id ≠
    0xffffffffffffffff ∧ id + 1 ≤ s.readU64 (dataPtr adp + AdpOff.lastBaseId)) (expired : curSlot.toNat - (s.readU64
    (dataPtr adp + AdpOff.lastValidBaseSlot)).toNat > (s.readU64 (dataPtr mkt + MktOff.maxStaleness)).toNat) :
    (prepareHybridBase adp mkt feed percProg AdpOff.hybridSize curSlot feedType baseValid >>= continueCrank) s = .err
    OErr.feedStale s := by
  have hAge : ¬ curSlot - s.readU64 (dataPtr adp + AdpOff.lastValidBaseSlot) ≤
      s.readU64 (dataPtr mkt + MktOff.maxStaleness) := by
    rw [UInt64.le_iff_toNat_le, MathAuto.toNat_sub_eq (by omega)]
    omega
  unfold prepareHybridBase
  rcases noNewBase with rfl | ⟨id, hRead, hId, hOld⟩
  all_goals
    by_cases hZ : s.readU64 (dataPtr adp + AdpOff.lastBaseId) = 0
    all_goals try cases baseValid
  all_goals simp_all [requireHybridFallback, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail,
      SolanaM.pure, loadU64, rawLoadU64,
      gt_iff_lt, ← UInt64.not_le]
theorem oracleAdapter_carry_preserves_base_clock (aData : Ptr) (curSlot : UInt64) (s : SvmState) :
    commitBasePublication aData 0 curSlot s = .ok () s := by
  simp [commitBasePublication, Pure.pure, SolanaM.pure]
theorem commitBasePublication_preserves_config {aData : Ptr} {newId curSlot off : UInt64} {s s' : SvmState} (committed
    : commitBasePublication aData newId curSlot s = .ok () s') (fits : aData.toNat + AdpOff.hybridSize.toNat < 2 ^ 64)
    (config : off.toNat < AdpOff.size.toNat) : s'.mem (aData + off) = s.mem (aData + off) := by
  have _ := fits
  unfold commitBasePublication at committed
  svm_symexec +split committed
  all_goals svm_frame_close
theorem percolatorVault_fresh_receipt_requires_signer {input : Ptr} {s s' : SvmState} {n : UInt64} {vault receipt :
    AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} (parsed : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (cursor : nextCursor vault s = .ok receipt s) (fresh : s.readU32 (dataPtr receipt +
    PercolatorVault.PvRecOff.magic) = 0) (success : PercolatorVault.handleDepositVault input s = .ok () s') :
    AccountView.isSigner receipt s = .ok true s := by
  rw [PercolatorVault.handleDepositVault_eq] at success
  svm_symexec success using [PercolatorVault.checkPvVault, PercolatorVault.requireNonDup,
    PercolatorVault.checkSplTokenProg]
  cases hparse.symm.trans parsed
  cases hcursor.symm.trans cursor
  simp only [fresh, beq_self_eq_true, ↓reduceIte] at success
  obtain ⟨signed, hs, run⟩ := SvmPeel.bind_pureM_ok success
  simpa only [(SvmPeel.bind_require_ok run).1] using hs
theorem rewardModule_virtBids_rejects_overcap (p r v : UInt64) (s s' : SvmState)
    (h : RewardModule.computeVirtBidsU64 p r s = .ok v s') : v ≤ RewardModule.MAX_VIRT_BIDS := by
  unfold RewardModule.computeVirtBidsU64 at h
  split at h
  all_goals svm_peel_fast h
  all_goals
    obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
    svm_peel_branches h
    exact hret ▸ hreq
theorem rewardModule_maxEpochPot_at_maxRate (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat) : ∃ s1,
    RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok 4_611_686_018_427 s1 ∧ (s1.stackSp = s.stackSp ∨
    s1.stackSp = s.stackSp - 8) := by
  obtain ⟨q, s1, hq, hqv, hsp1, -⟩ := LeanSVM.Math.mulDiv64_succeeds
    (RewardModule.MAX_VIRT_BIDS % 1_000_000_000_000) POS_SCALE 1_000_000_000_000 s
    (by decide) (by decide) hsp
  obtain rfl : q = 18427 := UInt64.toNat_inj.mp (hqv.trans (by decide))
  exact ⟨s1, (bind_ok_iff ..).mpr ⟨18427, s1, hq, rfl⟩, hsp1⟩
theorem rewardModule_startEpoch_excess_rollover_conserved (s : SvmState) (hsp : 16 ≤ s.stackSp.toNat) :
    let totalPot : UInt64 := 5_000_000_000_000
    let maxPot : UInt64 := 4_611_686_018_427
    let epochPot : UInt64 := if totalPot ≤ maxPot then totalPot else maxPot
    let excessRoll : UInt64 := totalPot - epochPot
    (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok maxPot s1) ∧ epochPot.toNat + excessRoll.toNat =
        totalPot.toNat ∧ 0 < excessRoll.toNat ∧ (∃ s1, RewardModule.maxEpochPotU64 1_000_000_000_000 s = .ok
        maxPot s1 ∧ ∃ v s2, RewardModule.computeVirtBidsU64 epochPot 1_000_000_000_000 s1 = .ok v s2 ∧ 1 ≤
        v.toNat ∧ v ≤ RewardModule.MAX_VIRT_BIDS) := by
  intro totalPot maxPot epochPot excessRoll
  obtain ⟨s1, h1, hsp1⟩ := rewardModule_maxEpochPot_at_maxRate s (by omega)
  refine ⟨⟨s1, h1⟩, by decide, by decide, s1, h1, ?_⟩
  have room : 8 ≤ s1.stackSp.toNat := by
    rcases hsp1 with eq | eq
    all_goals
      rw [eq]
      svm_u64_arith
  obtain ⟨v, t, run, value, _, _⟩ := LeanSVM.Math.mulDiv64Ceil_succeeds epochPot
    1_000_000_000_000 POS_SCALE s1 (by decide) (by decide) room
  obtain rfl : v = 4_611_686_018_427_000_000 := UInt64.toNat_inj.mp (value.trans (by decide))
  refine ⟨4_611_686_018_427_000_000, t, ?_, by decide, by decide⟩
  apply (bind_ok_iff ..).mpr
  refine ⟨(), s1, (require_ok_iff ..).mpr ⟨by decide, rfl⟩, (bind_ok_iff ..).mpr ⟨_, t, run, ?_⟩⟩
  exact (bind_ok_iff ..).mpr ⟨(), t, (require_ok_iff ..).mpr ⟨by decide, rfl⟩, rfl⟩
/-- At `MAX_RATE_E6`, the init-time bound makes the full-pot `minBatch` check decisive:
    the capped pot remains positive and never falls below the configured batch. -/
theorem rewardModule_startEpoch_never_belowMinBatch_at_maxRate
    (s : SvmState) (hsp : 8 ≤ s.stackSp.toNat)
    (totalPot minBatch : UInt64) (hPos : 1 ≤ minBatch)
    (hInit : minBatch ≤ 4_611_686_018_427) (hTotal : minBatch ≤ totalPot) :
    ∃ s1 epochPot,
      RewardModule.maxEpochPotU64 RewardModule.MAX_RATE_E6 s =
        .ok 4_611_686_018_427 s1 ∧
      epochPot = (if totalPot ≤ 4_611_686_018_427 then totalPot else 4_611_686_018_427) ∧
      0 < epochPot ∧ minBatch ≤ epochPot := by
  obtain ⟨s1, hMax, _⟩ := rewardModule_maxEpochPot_at_maxRate s hsp
  refine ⟨s1, if totalPot ≤ 4_611_686_018_427 then totalPot else 4_611_686_018_427, hMax, rfl, ?_, ?_⟩
  all_goals split
  · exact UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 1) (UInt64.le_trans hPos hTotal)
  · decide
  · exact hTotal
  · exact hInit
theorem oracleAdapter_maxOracleStaleness_rejects_extremes : ¬
    (200_000 ≤ OracleAdapter.MAX_ORACLE_STALENESS) ∧ ¬ (0xFFFFFFFFFFFFFFFF ≤ OracleAdapter.MAX_ORACLE_STALENESS)
    := by decide
theorem percolatorVault_ammSlot_feedAge_bounded (mcData : Ptr) (i mcCount : UInt64) (s s' : SvmState) (h :
    PercolatorVault.checkAmmNoCustomFeedLoop mcData i mcCount s = .ok () s') (hi : i < mcCount) :
    let sPtr := mcData + OracleAmmMatcher.AmmOff.slotsBase + i * OracleAmmMatcher.AmmOff.slotStride
    1 ≤ s.readU64 (sPtr + OracleAmmMatcher.AmmSlotOff.maxFeedAge) ∧ s.readU64 (sPtr +
        OracleAmmMatcher.AmmSlotOff.maxFeedAge) ≤ 300 := by
  rw [PercolatorVault.checkAmmNoCustomFeedLoop, dite_eq_left hi] at h
  svm_peel_loop h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hreq
  exact ⟨hreq.1.2, hreq.2⟩
private theorem getClockSlotAndTs_ok {slot ts : UInt64} {s s' : SvmState}
    (h : getClockSlotAndTs s = .ok (slot, ts) s') : slot = s.slot ∧ ts = s.unixTimestamp := by
  unfold getClockSlotAndTs at h
  obtain ⟨buf, _, alloc, h⟩ := SymExec.step_bind h
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain ⟨_, _, _, fields, _, _, h⟩ := SymExec.step_sysGetClock h
  obtain ⟨ok, h⟩ := bind_require_ok h
  rcases fields with ⟨_, rfl, _⟩ | ⟨_, _, _, _, sl, _, _, _, time⟩
  · contradiction
  svm_peel_all h
  simp only [UInt64.add_zero, sl, time, pure_ok_iff] at h
  exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1⟩
/-- **A settlement from a Pyth feed** happens only on an active market past expiry, with a fresh
quote from after expiry (`EwmaSettle.Settled`, `PythQuoted`). -/
theorem ewmaOracle_triggerSettle_requires_active_and_fresh_pyth :
    Percolator.Oracles.Audit.EwmaSettle.SettleOfKind Percolator.OracleAdapter.FEED_PYTH_V2
      Percolator.Oracles.Audit.EwmaSettle.PythQuoted :=
  Percolator.Oracles.Proofs.EwmaSettle.pyth

@[local svm_step_spec] private theorem stepRejectMint {tm len : UInt64} {ty : UInt16} {α : Type} {f : Unit → SolanaM
    α} {s t : SvmState} {v : α} (run : (RewardModule.rejectMintExt tm len ty >>= f) s = .ok v t) :
    LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s ∧ f () s = .ok v t := by
  obtain ⟨⟨⟩, _, check, tail⟩ := SymExec.step_bind run
  unfold RewardModule.rejectMintExt at check
  obtain ⟨off, found, guard⟩ := SvmPeel.bind_pureM_ok check
  obtain ⟨eq, rfl⟩ := (require_ok_iff ..).mp guard
  exact ⟨beq_iff_eq.mp eq ▸ found, tail⟩
theorem rewardModule_token2022_rejects_unsafe_extensions (tm len : UInt64) (s s' : SvmState) (h :
    RewardModule.checkToken2022MintTlv tm len s = .ok () s') : s' = s ∧ len ≠ 355 ∧ ∀ ty ∈ [3, 4, 6, 9, 10,
    12, 14, 16, 24, 25, 26, 28], LeanSVM.Token2022.findExtensionOffset tm len ty s = .ok 0 s := by
  unfold RewardModule.checkToken2022MintTlv at h
  svm_peel_loop h
  refine ⟨hpost, hreq, fun ty mem => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption
/-- Issue #98 Item 3: `InitVault` enforces `depositCap = 0 ∨ minDeposit ≤ depositCap`. -/
theorem percolatorVault_initVault_enforces_minDeposit_le_depositCap {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleInitVault input s = .ok () s') :
    ∃ (vault payer dex vaultPfl vaultAuthPda vaultFeeTok percProg allowedMatcherProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId) s ∧
      (s.readU64 (ix.ptr + 12) = 0 ∨ s.readU64 (ix.ptr + 20) ≤ s.readU64 (ix.ptr + 12)) := by
  rw [PercolatorVault.handleInitVault_eq] at h
  svm_symexec +split h using [PercolatorVault.checkSplTokenOwnerPtr, OracleAmmMatcher.ammOptIxU64]
  all_goals
    refine ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg, ix, progId,
      hparse, ?_⟩
    rcases hreq_8.2 with hCap | hLe
    · exact Or.inl hCap
    · exact Or.inr hLe
/-- Issue #98 Item 5a: `DepositVault` requires `ix.len = 9 ∨ 17 ≤ ix.len.toNat`. -/
theorem percolatorVault_depositVault_enforces_ix_len {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleDepositVault input s = .ok () s') :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧ (ix.len = 9 ∨ 17 ≤ ix.len.toNat) := by
  rw [PercolatorVault.handleDepositVault_eq] at h
  svm_symexec h using [PercolatorVault.checkPvVault, PercolatorVault.requireNonDup,
    PercolatorVault.checkSplTokenProg]
  exact ⟨n, vault, ix, progId, hparse, hreq.2.elim Or.inl (fun h17 => Or.inr (UInt64.le_iff_toNat_le.mp h17))⟩
/-- Issue #98 Item 5a (rejection): `DepositVault` rejects truncated `10 ≤ ix.len < 17` payloads. -/
theorem percolatorVault_depositVault_rejects_truncated_minShares {input : Ptr} {s : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hTrunc : 10 ≤ ix.len.toNat ∧ ix.len.toNat < 17) :
    PercolatorVault.handleDepositVault input s = .err Err.invalidInstructionData s := by
  have hCond : (n >= 10 && (ix.len == 9 || ix.len >= 17)) = false := by
    simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    intro _
    refine ⟨fun h9 => ?_, fun h17 => ?_⟩
    · have : ix.len.toNat = 9 := congrArg UInt64.toNat h9
      omega
    · have hLe := UInt64.le_iff_toNat_le.mp h17
      have h17n : (17 : UInt64).toNat = 17 := rfl
      omega
  rw [PercolatorVault.handleDepositVault_eq]
  simp only [Bind.bind, SolanaM.bind]
  rw [hp]
  dsimp only
  simp only [SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
section Limit
open Percolator.LimitBook Percolator.LimitBook.Audit Percolator.Verify.PromiseLimitBook
open Percolator.LimitBook.Proofs (onlyIf effects)

/-- `CrankTrailing` moves a watermark only with the price of an active market. -/
theorem limitMatcher_crankTrailing_requires_active (d : Crank) (ok : d.ok) : d.mkt.status = STATUS_ACTIVE :=
  (onlyIf.2.2.2.2.2 d ok).2.2.2.2.2.2.2.1
end Limit

end Percolator.Verify.TypedCompanionFixes
