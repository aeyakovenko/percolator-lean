import Percolator.Core.Audit.Liquidate
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.RefineWindDown
import LeanSVM.Verify.ConstructivePdaTransferAuto

/-!
# Percolator.Core.Proofs.Liquidate

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch` Op 12
(`IxOp.liquidate`, `TradeAndLiqOps.handleLiquidate`) reusing the already-proved
`Percolator.Verify` kernel & liquidation specs:
- `liquidateRequiresUnderMarginAndFresh_proved` (Promise 11),
- `liquidateMode1AuthAndBoundary_proved` (Promise 12),
- `liquidateBooksAndCustody_proved` (Promise 13),
- `liquidateRejectsInvalid_proved` (Promise 14),
- `liquidateBankruptSolvencyAndAdlBound_proved` (Promise 15).
Concrete outer-existential non-vacuity witnesses (`*NV`) and `liquidate_complete` live in
`Percolator.Core.Proofs.LiquidateNV`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec LeanSVM.Verify.TxForward
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.SplTransferAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreWaveHandlersLiq
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit slotDirty)
open Percolator.Verify.PromiseCoreKernelFwd

open Lean in
local elab "liq_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))

/-! ### 1. Dispatch Routing & Clock Helpers -/

private theorem dispatch_op12_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleLiquidate ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

private theorem coreOk_eq_true_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    coreOk c pid ms sg ix = true ↔
      ∃ sPost, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  unfold coreOk Contract.succeeded
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => rfl⟩
  | err _ _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

private theorem runCore_eq_commitTx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    runCore c pid ms sg ix = commitTx c ms sg sPost := by
  unfold runCore executeChainTxn
  dsimp only
  rw [h]

private theorem runCore_fail_accts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (h : coreOk c pid ms sg ix = false) :
    (runCore c pid ms sg ix).accts = c.accts := by
  unfold coreOk Contract.succeeded at h
  unfold runCore executeChainTxn
  dsimp only
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ _ =>
    rw [hD] at h
    exact Bool.noConfusion h
  | err _ _ => rfl

private theorem getClockSlot_slot_eq {slot : UInt64} {s t : SvmState}
    (h : Percolator.Core.Kernels.getClockSlot s = .ok slot t) : slot = s.slot := by
  unfold Percolator.Core.Kernels.getClockSlot at h
  obtain ⟨buf, s1, hAlloc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hSys, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hReq, hLoad⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  unfold stackAlloc at hAlloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAlloc
  have h40c : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := rfl
  rw [h40c] at hSys hLoad
  unfold sysGetClock at hSys
  by_cases hB0 : ((s.stackSp - 40) == 0) = true
  · rw [ite_eq_left hB0] at hSys
    cases hSys
  · rw [ite_eq_right hB0] at hSys
    by_cases hBad : ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat ||
        (s.stackSp - 40).toNat % 8 != 0) = true
    · rw [ite_eq_left hBad] at hSys
      cases hSys
    · rw [ite_eq_right hBad] at hSys
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSys
      unfold loadU64 at hLoad
      obtain ⟨rfl, _⟩ := SvmStep.ok.inj hLoad
      let p0 := s.stackSp - 40
      have hAccLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hLt : p0.toNat < ACC_MEM_LO.toNat := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hBad
        exact Nat.lt_of_not_ge hBad.1
      have hDisj (off : UInt64) (h8 : 8 ≤ off.toNat) (h32 : off.toNat ≤ 32)
          (st0 : SvmState) (v : UInt64) :
          (st0.writeU64 (p0 + off) v).readU64 p0 = st0.readU64 p0 := by
        have hAdd : (p0 + off).toNat = p0.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        have h8v : (8 : UInt64).toNat = 8 := rfl
        exact readU64_writeU64_disjoint_span st0 (p0 + off) p0 v (by omega) (by omega) (Or.inr (by omega))
      rw [UInt64.add_zero]
      show (((((({ s with stackSp := p0 }.writeU64 p0 s.slot).writeU64 (p0 + 8) s.epochStartTimestamp).writeU64
          (p0 + 16) s.epoch).writeU64 (p0 + 24) s.leaderScheduleEpoch).writeU64
          (p0 + 32) s.unixTimestamp).readU64 p0) = s.slot
      rw [hDisj 32 (by decide) (by decide), hDisj 24 (by decide) (by decide),
        hDisj 16 (by decide) (by decide), hDisj 8 (by decide) (by decide),
        readU64_writeU64_same']

/-! ### 2. Unified World-Free Symbolic Execution of `handleLiquidate` (Op 12) -/

private theorem mode_byte_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix pid 7) :
    (if UInt64.ofNat ix.size > 1 then b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) else 0) =
      byteArrayRead ix 1 := by
  have sz : (UInt64.ofNat ix.size).toNat = ix.size :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (by omega) hB.2.2)
  by_cases long : UInt64.ofNat ix.size > 1
  · rw [ite_eq_left long]
    exact ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid hB 1
      (sz ▸ UInt64.lt_iff_toNat_lt.mp long)
  · have short : ¬ 1 < ix.size := fun fit =>
      long (UInt64.lt_iff_toNat_lt.mpr (show (1 : UInt64).toNat < (UInt64.ofNat ix.size).toNat from sz.symm ▸ fit))
    unfold byteArrayRead
    rw [ite_eq_right long, dite_eq_right short]

private theorem oracleFresh_le_of_req {curSlot lastSlot maxStale : UInt64}
    (h : (if curSlot ≥ lastSlot then curSlot - lastSlot else 0) ≤ maxStale) :
    curSlot.toNat ≤ lastSlot.toNat + maxStale.toNat := by
  have hLe := UInt64.le_iff_toNat_le.mp h
  split at hLe
  · rename_i hGe
    rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hGe)] at hLe
    omega
  · rename_i hLt
    have hLt' : ¬ lastSlot.toNat ≤ curSlot.toNat := mt UInt64.le_iff_toNat_le.mpr hLt
    omega

private abbrev oiAdlFields (M : Market) :=
  (M.oiLong, M.oiShort, M.rawBasisLong, M.rawBasisShort, M.adlLong, M.adlShort)

private def Mode0AdlPost (M0 M1 : Market) : Prop :=
  ((M0.adlLong ≤ ADL_ONE ∧ M0.adlShort ≤ ADL_ONE) →
    M1.adlLong ≤ ADL_ONE ∧ M1.adlShort ≤ ADL_ONE) ∧
  (M1.status = STATUS_ACTIVE →
    M1.oiLong ≤ M1.rawBasisLong ∧ M1.oiShort ≤ M1.rawBasisShort ∧
    M1.adlLong.toNat = adlIndexNat M1.oiLong.toNat M1.rawBasisLong.toNat ∧
    M1.adlShort.toNat = adlIndexNat M1.oiShort.toNat M1.rawBasisShort.toNat ∧
    M1.adlLong ≤ ADL_ONE ∧ M1.adlShort ≤ ADL_ONE ∧
    (0 < M1.oiLong ∧ 0 < M1.oiShort →
      (0 < M1.rawBasisLong →
        ADL_MIN ≤ M1.adlLong ∧ M1.rawBasisLong.toNat ≤ 1000 * M1.oiLong.toNat) ∧
      (0 < M1.rawBasisShort →
        ADL_MIN ≤ M1.adlShort ∧ M1.rawBasisShort.toNat ≤ 1000 * M1.oiShort.toNat)) ∧
    (M1.oiLong = 0 ∨ M1.oiShort = 0 → M1.rawBasisLong = 0 ∨ M1.rawBasisShort = 0) ∧
    M1.oiLong ≤ M0.oiLong ∧ M1.oiShort ≤ M0.oiShort ∧
    M0.oiLong - M1.oiLong = M0.oiShort - M1.oiShort)

private theorem adlIndexNat_mono_oi {oi1 oi2 raw : Nat} (hLe : oi1 ≤ oi2) :
    adlIndexNat oi1 raw ≤ adlIndexNat oi2 raw := by
  unfold adlIndexNat
  by_cases h1 : raw = 0 ∨ raw ≤ oi1
  · have h2 : raw = 0 ∨ raw ≤ oi2 := h1.imp_right fun h => Nat.le_trans h hLe
    simp only [h1, h2, ↓reduceIte, Nat.le_refl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : raw = 0 ∨ raw ≤ oi2
    · simp only [h2, ↓reduceIte]
      have hPos : 0 < raw := by omega
      exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right ADL_ONE.toNat (by omega))
    · simp only [h2, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left ADL_ONE.toNat hLe)

private theorem raw_le_thousand_oi_of_adl {oi raw : Nat} (hRaw : 0 < raw)
    (hAdl : ADL_MIN.toNat ≤ adlIndexNat oi raw) : raw ≤ 1000 * oi := by
  unfold adlIndexNat at hAdl
  by_cases h1 : raw = 0 ∨ raw ≤ oi
  · rcases h1 with rfl | hLe
    · omega
    · omega
  · simp only [h1, ↓reduceIte] at hAdl
    have hMul : ADL_MIN.toNat * raw ≤ ADL_ONE.toNat * oi := (Nat.le_div_iff_mul_le hRaw).mp hAdl
    have hMin : ADL_MIN.toNat = 1000000 := rfl
    have hOne : ADL_ONE.toNat = 1000000000 := rfl
    rw [hMin, hOne] at hMul
    omega

private theorem dexStep_bucketSum_eq {k : DexOp} {D D' : Dex} (hk : k ≠ .liqFee) (hs : DexStep k D D') :
    bucketSum D' = bucketSum D := by
  cases hs with
  | chargeFee f _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega
  | realizePnl fromR fromIns _ hR hI hNo =>
    have hRN := UInt64.le_iff_toNat_le.mp hR
    have hIN := UInt64.le_iff_toNat_le.mp hI
    unfold bucketSum
    dsimp only
    have hNo1 : fromR.toNat + fromIns.toNat < 2 ^ 64 := by omega
    have hNo2 : D.totalCapital.toNat + (fromR + fromIns).toNat < 2 ^ 64 := by
      rw [u64_add_toNat hNo1]
      omega
    rw [u64_sub_toNat hRN, u64_sub_toNat hIN, u64_add_toNat hNo2, u64_add_toNat hNo1]
    omega
  | settleLoser rep toR _ hLe hNoI hNoR =>
    unfold bucketSum
    dsimp only
    have hNo1 : rep.toNat + toR.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLe D.totalCapital.toNat_lt
    have hSub : (rep + toR).toNat ≤ D.totalCapital.toNat := by
      rw [u64_add_toNat hNo1]
      exact hLe
    rw [u64_sub_toNat hSub, u64_add_toNat hNo1, u64_add_toNat hNoI, u64_add_toNat hNoR]
    omega
  | badDebtCover rep toR _ hLe hNoI hNoR =>
    unfold bucketSum
    dsimp only
    have hNo1 : rep.toNat + toR.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hLe D.totalBuffer.toNat_lt
    have hSub : (rep + toR).toNat ≤ D.totalBuffer.toNat := by
      rw [u64_add_toNat hNo1]
      exact hLe
    rw [u64_sub_toNat hSub, u64_add_toNat hNo1, u64_add_toNat hNoI, u64_add_toNat hNoR]
    omega
  | liqFee => exact absurd rfl hk
  | sweepDustToIns a _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega
  | sweepDustToFee a _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega
  | sweepOrphanIns a _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega
  | sweepOrphanBufToFee a _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega
  | sweepOrphanBufToIns a _ hLe hNo =>
    have hLeN := UInt64.le_iff_toNat_le.mp hLe
    unfold bucketSum
    dsimp only
    rw [u64_sub_toNat hLeN, u64_add_toNat hNo]
    omega

private theorem dexTrace_bucketSum_eq {ok : DexOp → Prop} (hNoFee : ∀ k, ok k → k ≠ .liqFee)
    {D D' : Dex} (tr : DexTrace ok D D') : bucketSum D' = bucketSum D := by
  induction tr with
  | refl => rfl
  | snoc _ s ih =>
    obtain ⟨k, hk, hs⟩ := s
    exact (dexStep_bucketSum_eq (hNoFee k hk) hs).trans ih

private theorem dm_solvent {ok : DexOp → Prop} (hNoFee : ∀ k, ok k → k ≠ .liqFee) {bad buf : Bool}
    {D D' : Dex} {M M' : Market} (dm : DM ok bad buf D D' M M') (hSol : dexSolvent D) : dexSolvent D' := by
  have hVb : D'.vaultBalance = D.vaultBalance := by
    have hD := dm.dex
    simp only [Prod.mk.injEq] at hD
    exact hD.2.2.2
  have hSum : bucketSum D' = bucketSum D := dexTrace_bucketSum_eq hNoFee dm.dexStep
  unfold dexSolvent at hSol ⊢
  change bucketSum D' ≤ D'.vaultBalance.toNat
  rw [hSum, hVb]
  exact hSol

private theorem settleFirewallLoss_keeps_oiAdl {d m p lp posPnl loss : UInt64} {ab : Bool}
    (f : Frame d m p lp) {s s' : SvmState} {ret : UInt64 × UInt64}
    (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    oiAdlFields (Market.read s' m) = oiAdlFields (Market.read s m) := by
  have c : Ctx s s d m p lp (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s lp) := Ctx.init
  unfold settleFirewallLoss at h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl => ctx_peel_step h
  all_goals
    have hEq1 : oiAdlFields _ = oiAdlFields (Market.read s m) := rfl
    ctx_peel_step h
    rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    case' inl => ctx_peel_step h
    all_goals
      ctx_peel_step h
      rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      case' inl =>
        ctx_peel_step h
        ctx_peel_step h
      all_goals
        obtain ⟨sf, s2, hWo, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, _, D2, M2, c2, _, hM2, _, _, _, _, _⟩ := writeOff_unified f _ sf ab c hWo
        have hEq2 : oiAdlFields M2 = oiAdlFields (Market.read s m) :=
          (by rw [hM2] : oiAdlFields M2 = oiAdlFields _).trans hEq1
        rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
        · have c := c2
          ctx_peel_step h
          obtain ⟨_, s3, hCr, hRet⟩ := (bind_ok_iff ..).mp h
          obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRet
          obtain ⟨⟨D3, M3, c3, _, hM3, _, _⟩, _⟩ := creditMarketFromLoser_core f _ _ s' c.rd c.rm c.rh c.rl hCr
          exact ((congrArg oiAdlFields c3.rm).trans (by rw [hM3] : oiAdlFields M3 = oiAdlFields M2)).trans hEq2
        · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
          exact (congrArg oiAdlFields c2.rm).trans hEq2

private theorem settle_keeps_oiAdl {d m p i cur sf : UInt64} {ab : Bool} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s s' : SvmState} (hSp : StackRoom s 64)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf s') :
    oiAdlFields (Market.read s' m) = oiAdlFields (Market.read s m) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  have tail_oi : ∀ {s0 s1 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
      {pp r0 : UInt64}, Ctx s s0 d m p (legPtrAt p i) D M H L → StackRoom s0 48 →
      tailK d m p i cur pp r0 s0 = .ok sf s1 →
      oiAdlFields (Market.read s1 m) = oiAdlFields M := fun {s0 s1 D M H L pp r0} c0 sp0 ht => by
    unfold tailK at ht
    obtain ⟨pp', sA, hWin, ht⟩ := (bind_ok_iff ..).mp ht
    have hWinSp := realizeWinnerPnl_spec f pp pp' s0 sA c0.rd c0.rm c0.rh c0.rl (sp0.mono (by decide)) hWin
    have hSpA : StackRoom sA 40 := by
      have hStep := (realizeWinnerPnl_foot (sp0.mono (by decide)).1 hWin).2
      have ⟨_, _⟩ := sp0
      have ⟨_, _⟩ := hStep
      exact ⟨by omega, by omega⟩
    have afterWin : ∀ {D1 : Dex} {M1 : Market} {H1 : PortfolioHeader},
        Ctx s0 sA d m p (legPtrAt p i) D1 M1 H1 L → oiAdlFields M1 = oiAdlFields M →
        oiAdlFields (Market.read s1 m) = oiAdlFields M := fun {D1 M1 H1} cA hEqM => by
      obtain ⟨_, sB, hStP, ht⟩ := (bind_ok_iff ..).mp ht
      have ⟨hLSt, hWSt⟩ := Leg.read_after_set_posPnl (legPtrAt p i) pp' sA sB f.vl hStP
      have cB := (c0.trans cA).wL f (by decide) (by decide) (cA.rl ▸ hLSt) hWSt
      have spB := StackRoom.of_sp_eq hSpA (storeU64_sp hStP)
      obtain ⟨_, sC, hSync, ht⟩ := (bind_ok_iff ..).mp ht
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp ht
      obtain ⟨_, _, _, _, cSync, -⟩ := syncLegMargins_spec pf hi cur _ _ cB.rd cB.rm cB.rh cB.rl spB hSync
      exact (congrArg oiAdlFields cSync.rm).trans hEqM
    rcases hWinSp with ⟨_, cA⟩ | ⟨_, _, D1, M1, H1, cA, _, _, _, _, hCases⟩
    · exact afterWin cA rfl
    · rcases hCases with ⟨_, _, hM1, _⟩ | ⟨_, hM1, _, _⟩
      · exact afterWin cA (by rw [hM1])
      · exact afterWin cA (by rw [hM1])
  have fin_oi : ∀ {s0 s1 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
      {kS pp r0 : UInt64}, Ctx s s0 d m p (legPtrAt p i) D M H L → StackRoom s0 48 →
      finK d m p i cur kS pp r0 s0 = .ok sf s1 →
      oiAdlFields (Market.read s1 m) = oiAdlFields M := fun {s0 s1 D M H L kS pp r0} c0 sp0 hf => by
    unfold finK at hf
    obtain ⟨_, sA, hStK, hf⟩ := (bind_ok_iff ..).mp hf
    have ⟨hLSt, hWSt⟩ := Leg.read_after_set_entryK (legPtrAt p i) kS s0 sA f.vl hStK
    have cA := c0.wL f (by decide) (by decide) (c0.rl ▸ hLSt) hWSt
    exact tail_oi cA (StackRoom.of_sp_eq sp0 (storeU64_sp hStK)) hf
  unfold settleAndRefreshLeg at h
  iterate 3 ctx_peel_step h
  split at h
  · iterate 2 ctx_peel_step h
    generalize s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then Market.kLongOff
      else Market.kShortOff) = kS at h
    split at h
    · obtain ⟨rawGain, sA, hk1, h⟩ := (bind_ok_iff ..).mp h
      have hspA := (mulDiv64Sat_spec (by decide) (hSp.mono (by decide)) hk1).2
      have cA := c.stackOnly f hspA.2.1
      obtain ⟨pp', sB, hk2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, spEq, _, cB⟩ := creditSatGain_spec f _ rawGain pp' sA sB cA.rd cA.rm cA.rh cA.rl hk2
      have spB : StackRoom sB 48 := by
        have ⟨_, _⟩ := hSp
        have ⟨_, _⟩ := hspA.1
        have hEqSp := congrArg UInt64.toNat spEq
        exact ⟨by omega, by omega⟩
      exact (fin_oi (cA.trans cB) spB h).trans rfl
    · split at h
      · obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff ..).mp h
        have hspA := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by decide)) hk1).2
        have cA := c.stackOnly f hspA.2.1
        obtain ⟨⟨pp', sf'⟩, sB, hk2, h⟩ := (bind_ok_iff ..).mp h
        have hOiB : oiAdlFields (Market.read sB m) = oiAdlFields (Market.read s m) :=
          (settleFirewallLoss_keeps_oiAdl f hk2).trans (congrArg oiAdlFields cA.rm)
        obtain ⟨_, _, _, _, D1, M1, H1, L1, cB, -⟩ :=
          settleFirewallLoss_spec f _ loss ab _ sB (pp', sf') cA.rd cA.rm cA.rh cA.rl hk2
        have hOiM1 : oiAdlFields M1 = oiAdlFields (Market.read s m) :=
          (congrArg oiAdlFields cB.rm.symm).trans hOiB
        have spB : StackRoom sB 48 := match hSp, hspA.1, (settleFirewallLoss_foot hk2).2 with
          | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩ => ⟨by omega, by omega⟩
        have c1 := cA.trans cB
        by_cases hPosSf : sf' > 0
        · simp only [hPosSf, ↓reduceIte] at h
          have c := c1
          iterate 2 ctx_peel_step h
          split at h
          · ctx_peel_step h
            exact (fin_oi c (StackRoom.of_sp_eq spB (storeU8_sp hk)) h).trans hOiM1
          · exact (fin_oi c spB h).trans hOiM1
        · simp only [hPosSf, ↓reduceIte] at h
          exact (fin_oi c1 spB h).trans hOiM1
      · exact fin_oi c (hSp.mono (by decide)) h
  · exact tail_oi c (hSp.mono (by decide)) h

private theorem credit_keeps_oiAdl {d m p i rawAdd cur : UInt64} {side : UInt8} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : creditLegRaw m p i side rawAdd cur s = .ok () s') :
    oiAdlFields (Market.read s' m) = oiAdlFields (Market.read s m) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  unfold creditLegRaw at h
  ctx_peel_step h
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  case' inl =>
    ctx_peel_step h
    have hSp := StackRoom.of_sp_eq hSp (storeU8_sp hk)
    ctx_peel_step h
    ctx_peel_step h
    have hSp := StackRoom.of_sp_eq hSp (storeU64_sp hk)
    ctx_peel_step h
    have hSp := StackRoom.of_sp_eq hSp (kAddU64AtErr_sp hk)
  all_goals
    ctx_peel_step h
    have hSp := StackRoom.of_sp_eq hSp (kAddU64AtErr_sp hk)
    obtain ⟨_, _, _, _, c2, -⟩ := syncLegMargins_spec pf hi cur _ _ c.rd c.rm c.rh c.rl hSp h
    rw [c2.rm]

private theorem debit_keeps_oiAdl {d m p i rawSub cur : UInt64} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s s' : SvmState} (hSp : StackRoom s 40)
    (h : debitLegRaw m p i rawSub cur s = .ok () s') :
    oiAdlFields (Market.read s' m) = oiAdlFields (Market.read s m) ∧
    (Market.read s' m).status = (Market.read s m).status := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  unfold debitLegRaw at h
  iterate 2 ctx_peel_step h
  have e1 := storeU64_sp hk
  split at h
  case' isTrue =>
    ctx_peel_step h
    have e1 := (storeU8_sp hk).trans e1
    ctx_peel_step h
    have e1 := (kSubU64At_sp hk).trans e1
  all_goals
    obtain ⟨_, _, _, _, c2, -⟩ := syncLegMargins_spec pf hi cur _ _ c.rd c.rm c.rh c.rl (hSp.of_sp_eq e1) h
    rw [c2.rm]
    exact ⟨rfl, rfl⟩

private theorem closeSingleLegSide_wd_adl_le {m oiOff rawOff adlOff rawB : UInt64}
    {s s' : SvmState} (vm : SpanValid m Market.size) (hSp : StackRoom s 24)
    (h : closeSingleLegSide m oiOff rawOff adlOff rawB true s = .ok () s')
    (side : (oiOff, rawOff, adlOff) = (Market.oiLongOff, Market.rawBasisLongOff, Market.adlLongOff) ∨
      (oiOff, rawOff, adlOff) = (Market.oiShortOff, Market.rawBasisShortOff, Market.adlShortOff)) :
    ((Market.read s m).adlLong ≤ ADL_ONE ∧ (Market.read s m).adlShort ≤ ADL_ONE) →
      (Market.read s' m).adlLong ≤ ADL_ONE ∧ (Market.read s' m).adlShort ≤ ADL_ONE := by
  intro ⟨hL, hS⟩
  unfold closeSingleLegSide at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, s1, hOi, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hOiEq, hEq1⟩ := (loadU64_ok_iff ..).mp hOi
  rw [hOiEq, hEq1] at h
  obtain ⟨_, s2, hRw, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hRwEq, hEq2⟩ := (loadU64_ok_iff ..).mp hRw
  rw [hRwEq, hEq2] at h
  obtain ⟨r', s3, hSubR, h⟩ := (bind_ok_iff ..).mp h
  have hEq3 : s3 = s := ((checkedSub64_ok_iff ..).mp hSubR).2.2.2
  rw [hEq3] at h
  have hAfter : ∀ (oiRed : UInt64) (sA : SvmState),
      Market.read sA m = Market.read s m → StackRoom sA 16 →
      (do
        let oi' ← checkedSub64 (s.readU64 (m + oiOff)) oiRed
        storeU64 m oiOff oi'
        storeU64 m rawOff r'
        let __do_lift ← deriveAdlU64 oi' r'
        storeU64 m adlOff __do_lift) sA = .ok () s' →
      (Market.read s' m).adlLong ≤ ADL_ONE ∧ (Market.read s' m).adlShort ≤ ADL_ONE := by
    intro oiRed sA hMA spA hA
    obtain ⟨oi', s4, hSubO, hA⟩ := (bind_ok_iff ..).mp hA
    have hEq4 : s4 = sA := ((checkedSub64_ok_iff ..).mp hSubO).2.2.2
    rw [hEq4] at hA
    obtain ⟨_, s5, hSt1, hA⟩ := (bind_ok_iff ..).mp hA
    have sp5 : StackRoom s5 16 := StackRoom.of_sp_eq spA (storeU64_sp hSt1)
    obtain ⟨_, s6, hSt2, hA⟩ := (bind_ok_iff ..).mp hA
    have sp6 : StackRoom s6 16 := StackRoom.of_sp_eq sp5 (storeU64_sp hSt2)
    obtain ⟨adlNew, s7, hAdl, hSt3⟩ := (bind_ok_iff ..).mp hA
    obtain ⟨_, hAdlLe, hAdlSt⟩ := deriveAdlU64_spec (sp6.mono (by decide)) hAdl
    have hLeU : adlNew ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ hAdlLe)
    have hM7 : Market.read s7 m = Market.read s6 m :=
      Market.read_eq_of_memStackOr vm hAdlSt.2.1 fun _ _ hF => False.elim hF
    rcases side with e | e
    · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
      have hR5 := (Market.read_after_set_oiLong _ _ _ _ vm hSt1).1
      have hR6 := (Market.read_after_set_rawBasisLong _ _ _ _ vm hSt2).1
      have hR8 := (Market.read_after_set_adlLong _ _ _ _ vm hSt3).1
      rw [hR8, hM7, hR6, hR5, hMA]
      exact ⟨hLeU, hS⟩
    · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
      have hR5 := (Market.read_after_set_oiShort _ _ _ _ vm hSt1).1
      have hR6 := (Market.read_after_set_rawBasisShort _ _ _ _ vm hSt2).1
      have hR8 := (Market.read_after_set_adlShort _ _ _ _ vm hSt3).1
      rw [hR8, hM7, hR6, hR5, hMA]
      exact ⟨hL, hLeU⟩
  rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · simp only [pure_bind] at h
    exact hAfter _ s rfl (hSp.mono (by decide)) h
  · rcases ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · simp only [pure_bind] at h
      exact hAfter _ s rfl (hSp.mono (by decide)) h
    · obtain ⟨oiRed, sA, hMul, h⟩ := (bind_ok_iff ..).mp h
      have hSt := (mulDiv64_step (hSp.mono (by decide)) hMul).2.2
      have hMA : Market.read sA m = Market.read s m :=
        Market.read_eq_of_memStackOr vm hSt.2.1 fun _ _ hF => False.elim hF
      exact hAfter oiRed sA hMA (stepRoom hSt hSp 16 (by decide)) h

private theorem finK_zero_cap_local {d m p i cur kSide sf0 r : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s s' : SvmState} (hSp : StackRoom s 40) (h : finK d m p i cur kSide 0 sf0 s = .ok r s')
    (hCap : (PortfolioHeader.read s p).capital = 0) (hLk : (Leg.read s (legPtrAt p i)).lockedMm = 0) :
    (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  unfold finK tailK at h
  ctx_peel_step h
  have sp1 := storeU64_sp (show storeU64 _ _ _ _ = .ok () _ from hk)
  unfold realizeWinnerPnl at h
  simp only [beq_self_eq_true, ↓reduceIte, pure_bind] at h
  ctx_peel_step h
  have sp2 := storeU64_sp (show storeU64 _ _ _ _ = .ok () _ from hk)
  obtain ⟨_, s2, hSync, hRet⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hRet
  obtain ⟨newMm, newIm, -, -, c2, -⟩ := syncLegMargins_spec pf hi cur _ _ c.rd c.rm c.rh c.rl
    (StackRoom.of_sp_eq (StackRoom.of_sp_eq hSp sp1) sp2) hSync
  have hrb : (lockRebal (Leg.read s (legPtrAt p i)).lockedMm newMm (PortfolioHeader.read s p).capital
      (PortfolioHeader.read s p).totalLockedMm).2.1 = 0 ∧
      (lockRebal (Leg.read s (legPtrAt p i)).lockedMm newMm (PortfolioHeader.read s p).capital
        (PortfolioHeader.read s p).totalLockedMm).1 = 0 := by
    rw [hLk, hCap]
    unfold lockRebal minU
    simp [UInt64.not_lt.mpr UInt64.zero_le]
  exact ⟨(congrArg PortfolioHeader.capital c2.rh).trans hrb.1, (congrArg Leg.lockedMm c2.rl).trans hrb.2⟩

private theorem settle_shortfall_zero_cap_local {d m p i cur sf : UInt64} {ab : Bool} (pf : PFrame d m p)
    (hi : i.toNat < 8) {s s' : SvmState} (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok sf s') (hsf : sf ≠ 0) :
    (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p)
      (Leg.read s (legPtrAt p i)) := Ctx.init
  have tailK_ret : ∀ {d m p slot cur pp r0 r : UInt64} {s s' : SvmState},
      tailK d m p slot cur pp r0 s = .ok r s' → r = r0 := fun h => by
    unfold tailK at h
    iterate 3 obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
    exact ((pure_ok_iff ..).mp h).1
  have finK_ret : ∀ {d m p slot cur kSide pp r0 r : UInt64} {s s' : SvmState},
      finK d m p slot cur kSide pp r0 s = .ok r s' → r = r0 := fun h => by
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
    exact tailK_ret h
  unfold settleAndRefreshLeg at h
  iterate 3 ctx_peel_step h
  split at h
  · iterate 2 ctx_peel_step h
    generalize s.readU64 (m + if (Leg.read s (legPtrAt p i)).side == SIDE_LONG then Market.kLongOff
      else Market.kShortOff) = kS at h
    split at h
    · iterate 2 obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
      exact absurd (finK_ret h) hsf
    · split at h
      · obtain ⟨loss, sA, hk1, h⟩ := (bind_ok_iff ..).mp h
        have hspA := (mulDiv64CeilSat_spec (by decide) (hSp.mono (by decide)) hk1).2
        have cA := c.stackOnly f hspA.2.1
        obtain ⟨⟨pp', sf'⟩, sB, hk2, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨rx1, rx2, -, -, D1, M1, H1, L1, cB, hH1, hL1, -, -, -, -, -, -, -, hZero⟩ :=
          settleFirewallLoss_spec f _ loss ab _ sB (pp', sf') cA.rd cA.rm cA.rh cA.rl hk2
        have spB : StackRoom sB 48 := match hSp, hspA.1, (settleFirewallLoss_foot hk2).2 with
          | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩ => ⟨by omega, by omega⟩
        have finCase {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p i) D1 Mx H1 L1)
            (spC : StackRoom sC 48) (hF : finK d m p i cur kS pp' sf' sC = .ok sf s') :
            (PortfolioHeader.read s' p).capital = 0 ∧ (Leg.read s' (legPtrAt p i)).lockedMm = 0 := by
          have hnz : sf' ≠ 0 := (finK_ret hF) ▸ hsf
          have hx1 : pp' = 0 := by
            dsimp only at rx1 rx2
            by_cases hlt : loss < (Leg.read s (legPtrAt p i)).posPnl
            · simp only [minU, hlt, ↓reduceIte, UInt64.sub_self] at rx2
              exact absurd (rx2.trans (by grind)) hnz
            · simpa only [minU, hlt, ↓reduceIte, UInt64.sub_self] using rx1
          exact finK_zero_cap_local pf hi (spC.mono (by decide)) (hx1 ▸ hF) (cC.rh ▸ hH1 ▸ (hZero hnz).1)
            (cC.rl ▸ hL1 ▸ (hZero hnz).2)
        have c1 := cA.trans cB
        by_cases hPosSf : sf' > 0
        · simp only [hPosSf, ↓reduceIte] at h
          have c := c1
          iterate 2 ctx_peel_step h
          split at h
          · ctx_peel_step h
            exact finCase c (StackRoom.of_sp_eq spB (storeU8_sp (by assumption))) h
          · exact finCase c spB h
        · simp only [hPosSf, ↓reduceIte] at h
          exact finCase c1 spB h
      · exact absurd (finK_ret h) hsf
  · exact absurd (tailK_ret h) hsf

private theorem next_slot_cursor_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n k : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (hk1 : k + 1 < metas.length) (hk : k < n)
    {s : SvmState} {p : Ptr} (nd : b.nonDup ⟨k, hk⟩ = true)
    (keep : AccMemUnchanged b.sPre s (b.slotPtr k) 88)
    (hcur : AccountView.nextCursor (b.slotPtr k) s = .ok p s) : b.slotPtr (k + 1) = p := by
  have info := b.slot_info nd
  have hMem : s.mem (b.slotPtr k) = b.sPre.mem (b.slotPtr k) :=
    (keep _ ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩).symm
  have nc := LinkedCpiAuto.nextCursor_of_hdr_agree (s0 := b.sPre) (s1 := s) (acc := b.slotPtr k)
    hMem (fun _ => (b.slot_hdr_info_of_unchanged nd keep).2.2.1.trans info.2.2.2.2.2.2.1.symm)
    (b.validInput.nextCursor_at (k := k) (txAccSpecs_length .. ▸ Nat.lt_of_succ_lt hk1))
  exact (SvmStep.ok.inj (nc.symm.trans hcur)).1

private theorem slot_stride_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    (hk : i.val < b.specs.length) :
    88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.specs[i.val]'hk).stride.toNat := by
  have hSlot := b.validInput.slotsValid i.val hk
  have info := b.slot_info hnd
  have hNd : (b.specs[i.val]'hk).isDup = false := b.hNonDup i hnd
  unfold ValidAccSlot at hSlot
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlot
  have hlen : (b.specs[i.val]'hk).dataLen.toNat = (b.acct i).data.size := by
    rw [hSlot.2.2.2.2.2.2.2.1.symm.trans info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bound := accStride_bounds _ hSlot.2.2.2.2.2.2.2.2
  unfold SerializedAccSpec.stride
  simp only [hNd, Bool.false_eq_true, ↓reduceIte]
  dsimp only at bound
  omega

private theorem next_clean_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {k : Nat} (hn : n ≤ k) (hk : k < metas.length)
    (l : List Nat) : ACC_MEM_LO.toNat ≤ (b.slotPtr k).toNat ∧ ¬ b.inDirtySlots l (b.slotPtr k) := by
  have hl : b.specs.length = metas.length := txAccSpecs_length ..
  have pk := b.validInput.accPtr_toNat (k := k) (by omega)
  unfold TxSlotBundle.slotPtr at pk ⊢
  refine ⟨by omega, ?_⟩
  rintro ⟨i, -, hnd, hIn⟩
  have hi : i.val < b.specs.length := by omega
  have := slot_stride_pid b hnd hi
  have := b.validInput.accPtr_toNat (Nat.le_of_lt hi)
  have mono := accOffsetNat_mono (accs := b.specs) (i := i.val + 1) (j := k) (by omega) (by omega)
  rw [accOffsetNat_succ hi] at mono
  unfold inSlotFull inSpanNat TxSlotBundle.slotPtr at hIn
  omega

private theorem dirty_up_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid 7) (b' : TxSlotBundle c metas signers ix pid n)
    (h7 : 7 ≤ n) (nd' : ∀ j : Fin n, j.val < 7 → b'.nonDup j = true) {l : List Nat} {x : UInt64} :
    (b.inDirtySlots l x → b'.inDirtySlots l x) ∧ (b.inDirtyDataSlots l x → b'.inDirtyDataSlots l x) :=
  ⟨fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩,
   fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩⟩

private def view7_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (h7 : 7 ≤ n)
    (nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true) :
    Slots c metas signers ix pid :=
  mkStrictBundle b.hB (Nat.le_trans h7 b.hLen) fun i => b.hNonDup ⟨i.val, Nat.lt_of_lt_of_le i.isLt h7⟩ (nd _ i.isLt)

private theorem xfer_frame_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sF sC : SvmState} {fee : UInt64} {dec bump : UInt8}
    (hNe22 : pid ≠ splToken2022ProgId)
    (b : TxSlotBundle c metas signers ix pid n) (h7 : 7 ≤ n) (nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true)
    (tokProg : b.key (Fin.castLE h7 6) = splTokenProgId ∨ b.key (Fin.castLE h7 6) = splToken2022ProgId)
    (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (signer : VaultSigner defaultCpiHandler pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF)
    (xfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      fee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC) :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x) ∧
      sC.stackSp = sF.stackSp - 448 := by
  let b7 := view7_pid b h7 nd
  have n7 : ∀ i, b7.nonDup i = true := fun _ => rfl
  have pre7 : MemStackOr b7.sPre sF (b7.inDirtyDataSlots [0, 1, 2]) :=
    pre.weaken fun _ ⟨i, hi, _, hm⟩ => ⟨⟨i.val, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      omega⟩, hi, rfl, hm⟩
  have up (h : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b7.inDirtySlots [5, 3] x → sC.mem x = sF.mem x) :
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x :=
    fun x lo hn => h x lo fun ⟨i, hi, _, hm⟩ => hn ⟨Fin.castLE h7 i, hi, nd _ i.isLt, hm⟩
  have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧ (b.slotPtr 0).toNat + 88 + _ + _ < 2 ^ 64 :=
    ⟨(b7.slot_info (n7 0)).1, (b7.slot_info (n7 0)).2.1⟩
  have key := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  obtain ⟨pol, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := id signer
  rcases tokProg with t1 | t22
  · have ctx := AgaveAuto.TransferContext.of_bundle (b := b7) (dirty := [0, 1, 2])
      ⟨6, 5, 4, 3, 5, n7 6, n7 5, n7 4, n7 3, n7 5, by decide, t1⟩ pre7
    obtain ⟨eff, -⟩ := transfer_effect_signed b7 n7 (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (dirty := [0, 1, 2]) (by decide) t1 pre7 (by decide) (by decide) signer xfer
    exact ⟨up (eff_frame_slots n7 eff), (spl_transfer_checked_signed_postgen_spec (by
      rw [hCpiS, hCalS, bytesToPubkey_pubkeyToBytes]
      exact pol) ⟨hSpLo, hSpHi⟩ (TransferGeometry.of_context ctx).1
      (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b7.keyPtr_spanValid (n7 0)).2 (fun _ => ctx.disjoint)
      xfer).2.2.2.1⟩
  · obtain ⟨sp, -, -, fr, -⟩ := tokenTransferCheckedSigned_tok22_frame b7 n7 (src := 5) (dst := 3) (mint := 4)
      (auth := 5) (dirty := [0, 1, 2]) pol hNe22 pre7 hCpiS hCalS hPrivS hLensS hSpLo hSpHi (by omega)
      (by omega) ((b7.slot_hdr_info_of_unchanged (n7 6) (b7.hdr_unchanged_of_inDirtyDataSlots pre7 (n7 6))).1.trans
        t22) xfer
    exact ⟨up fr, sp⟩

/-- World-free entry facts extracted from a successful `handleLiquidate` on slots `0..6`. -/
private structure LiqBase (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (b : TxSlotBundle c metas signers ix pid 7)
    (nd : ∀ i, b.nonDup i = true) (d m p : ChainAcct) : Prop where
  modeLe : byteArrayRead ix 1 ≤ 1
  hd : c.accts (b.key 0) = some d
  hm : c.accts (b.key 1) = some m
  hp : c.accts (b.key 2) = some p
  isD : IsDexAcct pid d
  isM : IsMktAcct pid m
  isP : IsPflAcct pid p
  wr : ∀ i : Fin 7, i.val ≤ 2 → metaIsWritable metas (b.key i) = true
  mDex : (mktOf m).dex = b.key 0
  pDex : (pflOf p).dex = b.key 0
  dMint : (dexOf d).quoteMint = b.key 4
  dVault : (dexOf d).vaultPda = b.key 5
  neLiqVault : b.key 3 ≠ b.key 5
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  vaultOwner : (b.acct 5).owner = b.key 6
  pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  dirty : ∀ {i x : UInt64}, i.toNat < 8 →
    (Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) x ∨
      inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) →
    b.inDirtyDataSlots [0, 1, 2] x

/-- World-free Mode-1 takeover outcome extracted from a successful `takeover`. -/
private structure LiqTaken (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (b : TxSlotBundle c metas signers ix pid 7)
    (b9 : TxSlotBundle c metas signers ix pid 9) (l : ChainAcct) (s sPost : SvmState) : Prop where
  nd : ∀ j : Fin 9, j.val < 7 ∨ j = 7 → b9.nonDup j = true
  acct : c.accts (b9.key 7) = some l
  isPfl : IsPflAcct pid l
  writable : metaIsWritable metas (b9.key 7) = true
  neVictim : b9.key 7 ≠ b.key 2
  lDex : (pflOf l).dex = b.key 0
  owner8 : (pflOf l).owner = b9.key 8 ∧ b9.key 8 ∈ signers
  qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩
  tr : TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩ s sPost
  rewardsEq : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read s (b.dataPtr 0)).totalRewards
  oiAdl : oiAdlFields (Market.read sPost (b.dataPtr 1)) = oiAdlFields (Market.read s (b.dataPtr 1))
  frame : MemStackOr s sPost (b9.inDirtyDataSlots [0, 1, 2, 7])

private def liqTakeoverProg {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (shortfall mid cur raw fc i : UInt64) (side : UInt8) : SolanaM Unit := do
  SolanaM.require (shortfall == 0) PErr.insufficientMargin
  SolanaM.require (UInt64.ofNat metas.length ≥ 9) Err.notEnoughAccountKeys
  let liqPfl ← AccountView.nextCursor (b.slotPtr 6)
  let liqOwner ← AccountView.nextCursor liqPfl
  requireNonDup liqPfl PErr.aliasedAccounts
  requireNonDup liqOwner PErr.aliasedAccounts
  requireSigner liqOwner
  requireWritable liqPfl
  requireKeyNe (AccountView.keyPtr (b.slotPtr 2)) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
  checkOwnedMagic liqPfl b.progIdPtr PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic
  PortfolioHeader.require_dex (AccountView.dataPtr liqPfl) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch
  PortfolioHeader.require_owner (AccountView.dataPtr liqPfl) (AccountView.keyPtr liqOwner) PErr.ownerMismatch
  let oiSide ← if side == SIDE_LONG then Market.get_oiLong (b.dataPtr 1) else Market.get_oiShort (b.dataPtr 1)
  SolanaM.require (oiSide > 0) PErr.adlHaircutActive
  let liqSlot ← findOrAllocLegSlot (AccountView.dataPtr liqPfl) (AccountView.keyPtr (b.slotPtr 1)) mid
  let liqSide ← Leg.get_side (legPtrAt (AccountView.dataPtr liqPfl) liqSlot)
  SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
  let _ ← settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (AccountView.dataPtr liqPfl) liqSlot cur false
  creditLegRaw (b.dataPtr 1) (AccountView.dataPtr liqPfl) liqSlot side raw cur
  requirePortfolioIm (AccountView.dataPtr liqPfl) fc cur
  debitLegRaw (b.dataPtr 1) (b.dataPtr 2) i raw cur
  freeLegIfEmpty (b.dataPtr 2) i

private theorem liq_takeover_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {d m p : ChainAcct} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (B : LiqBase c metas signers ix pid b nd d m p)
    {s sPost : SvmState} {shortfall mid cur raw fc i : UInt64} {side : UInt8} (hi : i.toNat < 8)
    (hdr0 : AccMemUnchanged b.sPre s (b.slotPtr 0) 88)
    (hdr2 : AccMemUnchanged b.sPre s (b.slotPtr 2) 88)
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → s.mem x = b.sPre.mem x)
    (act : (Leg.read s (legPtrAt (b.dataPtr 2) i)).active ≠ 0) (room : StackRoom s 608)
    (run : liqTakeoverProg b shortfall mid cur raw fc i side s = .ok () sPost) :
    shortfall = 0 ∧
      ∃ (b9 : TxSlotBundle c metas signers ix pid 9) (l : ChainAcct),
        LiqTaken c metas signers ix pid b b9 l s sPost := by
  unfold liqTakeoverProg at run
  svm_symexec run 14
  have hSf0 : shortfall = 0 := hreq
  have hl : b.specs.length = metas.length := txAccSpecs_length ..
  have h9 : 9 ≤ metas.length := by
    have le := UInt64.le_iff_toNat_le.mp hreq_1
    rw [UInt64.toNat_ofNat'] at le
    exact Nat.le_trans le (Nat.mod_le _ _)
  have h8 : 8 < metas.length := Nat.lt_of_lt_of_le (by decide) h9
  obtain rfl : b.slotPtr 7 = liqPfl := next_slot_cursor_pid b (by omega) (by decide) (nd 6)
    (clean_of_slots frame (SlotFrameAuto.slotPrefix (nd 6) (by decide)) (nd 6) (by decide)) hcursor
  have ndAt {k : Nat} (h7k : 7 ≤ k) (hk : k < metas.length) (hm : s.readU8 (b.slotPtr k) = 255) :
      (b.specs[k]'(hl ▸ hk)).isDup = false :=
    have cl := next_clean_pid b (by omega) hk [0, 1, 2, 5, 3]
    nonDup_of_marker_on_validInput b.validInput (hl ▸ hk) ((frame _ cl.1 cl.2).symm.trans hm)
  have nd7 := ndAt (Nat.le_refl 7) (by omega) ((requireNonDup_ok_iff ..).mp hrequireNonDup).1
  let b9 : TxSlotBundle c metas signers ix pid 9 := ⟨hB, h9, fun j =>
    !((txAccSpecs c metas signers)[j.val]'(txAccSpecs_length c metas signers ▸
      Nat.lt_of_lt_of_le j.isLt h9)).isDup,
    fun j h => by simpa only [Bool.not_eq_true'] using h⟩
  have nd9 : ∀ j : Fin 9, j.val < 7 ∨ j = 7 → b9.nonDup j = true := fun j hj =>
    hj.elim (fun h => (congrArg (!·) (b.hNonDup ⟨j.val, h⟩ (nd _))).trans rfl)
      (fun e => e ▸ (congrArg (!·) nd7).trans rfl)
  have n7 := nd9 7 (.inr rfl)
  have up := @dirty_up_pid _ _ _ _ _ _ b b9 (by decide) (fun j h => nd9 j (.inl h))
  have fr9 : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ b9.inDirtySlots [0, 1, 2, 5, 3] y → s.mem y = b9.sPre.mem y :=
    fun y hy hn => frame y hy fun h => hn (up.1 h)
  have keep7_92 := clean_of_slots (b := b9) fr9 (SlotFrameAuto.slotPrefix (i := 7) (w := 92) n7 (by decide))
    n7 (by decide)
  have agree : ∀ x : UInt64, inSpanNat (b9.slotPtr 7) 92 x → s.mem x = b9.sPre.mem x := fun x hx =>
    (keep7_92 x hx).symm
  have info7 := b9.slot_info n7
  rw [show (7 : Fin 9).val = 7 from rfl] at info7
  have hPid : readPubkey s b.progIdPtr = pid := by
    refine (LinkedCpiAuto.readPubkey_progId_of_outside_slots b.validInput fun x hx => frame x (by omega) ?_).trans
      b.lift_progId
    rintro ⟨j, -, hnd, hIn⟩
    have hj : j.val < b.specs.length := by omega
    have := slot_stride_pid b hnd hj
    have := b.validInput.accPtr_toNat (Nat.le_of_lt hj)
    have := accOffsetNat_add_stride_le_total hj
    unfold inSlotFull inSpanNat TxSlotBundle.slotPtr at hIn
    omega
  obtain ⟨l, hl', ol, sl, ml, vl⟩ := b9.unpack_owned_magic_slot_of_agree (s := s) n7 (by decide) agree
    (howned.trans hPid) howned_1 howned_2
  have wr7 : metaIsWritable metas (b9.key 7) = true := info7.2.2.2.2.2.2.2.2.1.mp (by
    have off : ABI.accIsWritableOffset.toNat = 2 := rfl
    have nw := u64_add_toNat_noWrap (a := b9.slotPtr 7) (b := ABI.accIsWritableOffset) (by omega)
    exact agree (b9.slotPtr 7 + ABI.accIsWritableOffset) ⟨by omega, by omega⟩ ▸ hrequireWritable)
  have keep7 : AccMemUnchanged b9.sPre s (b9.slotPtr 7) 88 := fun x hx => keep7_92 x ⟨hx.1, by
    rw [show (7 : Fin 9).val = 7 from rfl]
    exact Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide : (88 : UInt64).toNat ≤ (92 : UInt64).toNat) _)⟩
  have hs8 := next_slot_cursor_pid b9 h8 (by decide) n7 keep7 hcursor_1
  have nd8 := ndAt (by decide) h8 ((requireNonDup_ok_iff ..).mp (hs8 ▸ hrequireNonDup_1)).1
  have n8 : b9.nonDup 8 = true := (congrArg (!·) nd8).trans rfl
  have keep8 := clean_of_slots (b := b9) (i := 8) fr9 (SlotFrameAuto.slotPrefix (i := 8) (w := 88) n8 (by decide))
    n8 (by decide)
  have agree7 := clean_of_slots (b := b9) (i := 7) fr9 (FrameAuto.slot_data_span (i := 7) (w := PflOff.size) n7
    (Nat.le_add_right_of_le (acctFit b9 hl' sl))) n7 (by decide)
  obtain ⟨-, hHi8, -, -, -, -, -, hSigIff, -⟩ := b9.slot_info n8
  rw [show (8 : Fin 9).val = 8 from rfl] at hHi8 hSigIff keep8
  have ⟨hOff, h88⟩ : ABI.accIsSignerOffset.toNat = 1 ∧ (88 : UInt64).toNat = 88 := ⟨rfl, rfl⟩
  have hPt8 : (b9.slotPtr 8 + ABI.accIsSignerOffset).toNat = (b9.slotPtr 8).toNat + 1 := by
    rw [u64_add_toNat_noWrap (a := b9.slotPtr 8) (b := ABI.accIsSignerOffset) (by omega), hOff]
  have sig8 : b9.key 8 ∈ signers := hSigIff.mp ((keep8 (b9.slotPtr 8 + ABI.accIsSignerOffset) ⟨by omega, by
    rw [h88, hPt8]
    exact Nat.add_lt_add_left (by decide) _⟩).symm ▸ (hs8 ▸ hrequireSigner))
  have hHdr7 : PortfolioHeader.read s (b9.dataPtr 7) = PortfolioHeader.read b9.sPre (b9.dataPtr 7) :=
    PortfolioHeader.read_eq_of_mem_agree (Specs.legLayout.hdrSpan_valid vl)
      fun x hx => agree7 x (Specs.legLayout.hdrSpan_sub_totalSpan hx)
  have hAc7 : b9.acct 7 = l := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, hl']
  have rL7 := hAc7 ▸ PortfolioHeader.readBytes_eq_read_pre b9 n7
    (hAc7 ▸ Nat.le_trans (by decide) (Nat.le_of_eq sl.symm))
  have owner8 : (pflOf l).owner = b9.key 8 ∧ b9.key 8 ∈ signers :=
    ⟨((congrArg PortfolioHeader.owner rL7).trans (congrArg PortfolioHeader.owner hHdr7).symm).trans
      ((hs8 ▸ hkey_1).trans (b9.slot_hdr_info_of_unchanged n8 keep8).1), sig8⟩
  have lDex : (pflOf l).dex = b.key 0 :=
    ((congrArg PortfolioHeader.dex rL7).trans (congrArg PortfolioHeader.dex hHdr7).symm).trans
      (hkey.trans (b.slot_hdr_info_of_unchanged (nd 0) hdr0).1)
  have neVictim : b9.key 7 ≠ b.key 2 := fun hEq => by
    have hK7 := (b9.slot_hdr_info_of_unchanged n7 keep7).1
    have hK2 := (b.slot_hdr_info_of_unchanged (nd 2) hdr2).1
    have hNeP : readPubkey s (AccountView.keyPtr (b.slotPtr 2)) ≠
        readPubkey s (AccountView.keyPtr (b9.slotPtr 7)) := by assumption
    exact hNeP (hK2.trans (hEq.symm.trans hK7.symm))
  have pf := B.pf
  have dj (j k : Fin 9) (ne : j ≠ k) (hj : j.val < 7 ∨ j = 7) (hk : k.val < 7 ∨ k = 7) {x y : ChainAcct}
      {sx sy : UInt64} (fx : c.accts (b9.key j) = some x) (fy : c.accts (b9.key k) = some y)
      (ex : x.data.size = sx.toNat) (ey : y.data.size = sy.toNat) :=
    b9.lift_disj_data ne (nd9 j hj) (nd9 k hk) (acctFit b9 fx ex) (acctFit b9 fy ey)
  have qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b9.dataPtr 7)⟩ := ⟨fun x => by
    cases x
    · exact ⟨pf.vd, pf.vm, vl, pf.dm, dj 0 7 (by decide) (.inl (by decide)) (.inr rfl) B.hd hl' B.isD.2.1 sl,
        dj 1 7 (by decide) (.inl (by decide)) (.inr rfl) B.hm hl' B.isM.2.1 sl⟩
    · exact pf, fun x => by
    cases x
    · exact dj 7 2 (by decide) (.inr rfl) (.inl (by decide)) hl' B.hp sl B.isP.2.1
    · exact dj 2 7 (by decide) (.inl (by decide)) (.inr rfl) B.hp hl' B.isP.2.1 sl⟩
  have hOiAdlTake : oiAdlFields (Market.read sPost (b.dataPtr 1)) = oiAdlFields (Market.read s (b.dataPtr 1)) := by
    have run2 := run
    rcases ifRun run2 with ⟨_, run2⟩ | ⟨_, run2⟩
    all_goals
      obtain ⟨_, s0, hOiG, run2⟩ := (bind_ok_iff ..).mp run2
      have hEq0 : s0 = s := ((loadU64_ok_iff ..).mp hOiG).2
      rw [hEq0] at run2
      obtain ⟨_, s0, hReqOi, run2⟩ := (bind_ok_iff ..).mp run2
      have hEqR : s0 = s := ((require_ok_iff ..).mp hReqOi).2
      rw [hEqR] at run2
      obtain ⟨liqSlot, s1, hAlloc, run2⟩ := (bind_ok_iff ..).mp run2
      obtain ⟨hSlotLt, hAllocFr, hAllocSt⟩ := findOrAllocLegSlot_foot hAlloc
      have hM1 : Market.read s1 (b.dataPtr 1) = Market.read s (b.dataPtr 1) :=
        Market.read_eq_of_memStackOr pf.vm (hAllocFr.mem.to_memStackOr room.2) fun x hx hw =>
          not_inSpan_of_spansDisjoint (qf.f false).mp (rec_span vl (by decide) (TxCpiFrameAuto.Rec.iff_sub.mp hw)) hx
      have sp1 : StackRoom s1 608 := by
        have ⟨_, _⟩ := room
        have ⟨_, _⟩ := hAllocSt
        exact ⟨by omega, by omega⟩
      obtain ⟨_, s2a, hSideG, run2⟩ := (bind_ok_iff ..).mp run2
      have hEq2a : s2a = s1 := ((loadU8_ok_iff ..).mp hSideG).2
      rw [hEq2a] at run2
      obtain ⟨_, s2b, hReqS, run2⟩ := (bind_ok_iff ..).mp run2
      have hEq2b : s2b = s1 := ((require_ok_iff ..).mp hReqS).2
      rw [hEq2b] at run2
      obtain ⟨_, s2, hSetL, run2⟩ := (bind_ok_iff ..).mp run2
      have hOi2 : oiAdlFields (Market.read s2 (b.dataPtr 1)) = oiAdlFields (Market.read s1 (b.dataPtr 1)) :=
        settle_keeps_oiAdl (qf.f false) (UInt64.lt_iff_toNat_lt.mp hSlotLt) (sp1.mono (by decide)) hSetL
      have ⟨_, hSetSt⟩ := settleAndRefreshLeg_foot hSlotLt (sp1.mono (by decide)).1 hSetL
      have sp2 : StackRoom s2 512 := by
        have ⟨_, _⟩ := sp1
        have ⟨_, _⟩ := hSetSt
        exact ⟨by omega, by omega⟩
      obtain ⟨_, s3, hCred, run2⟩ := (bind_ok_iff ..).mp run2
      have hOi3 : oiAdlFields (Market.read s3 (b.dataPtr 1)) = oiAdlFields (Market.read s2 (b.dataPtr 1)) :=
        credit_keeps_oiAdl (qf.f false) (UInt64.lt_iff_toNat_lt.mp hSlotLt) (sp2.mono (by decide)) hCred
      have ⟨_, hCredSt⟩ := creditLegRaw_foot hSlotLt (sp2.mono (by decide)).1 hCred
      have sp3 : StackRoom s3 448 := by
        have ⟨_, _⟩ := sp2
        have ⟨_, _⟩ := hCredSt
        exact ⟨by omega, by omega⟩
      obtain ⟨_, s4, hIm, run2⟩ := (bind_ok_iff ..).mp run2
      obtain ⟨hImFr, hImSt⟩ := requirePortfolioIm_foot (sp3.mono (by decide)).1 hIm
      have hM4 : Market.read s4 (b.dataPtr 1) = Market.read s3 (b.dataPtr 1) :=
        Market.read_eq_of_memStackOr pf.vm (hImFr.mem.to_memStackOr sp3.2) fun _ _ hw => False.elim hw
      have sp4 : StackRoom s4 64 := by
        have ⟨_, _⟩ := sp3
        have ⟨_, _⟩ := hImSt
        exact ⟨by omega, by omega⟩
      obtain ⟨_, s5, hDeb, hFree⟩ := (bind_ok_iff ..).mp run2
      have hOi5 : oiAdlFields (Market.read s5 (b.dataPtr 1)) = oiAdlFields (Market.read s4 (b.dataPtr 1)) :=
        (debit_keeps_oiAdl pf hi (sp4.mono (by decide)) hDeb).1
      have hM6 : Market.read sPost (b.dataPtr 1) = Market.read s5 (b.dataPtr 1) :=
        (freeLegIfEmpty_spec pf i hi s5 sPost hFree).2.2.2.2.2.2
      exact (congrArg oiAdlFields hM6).trans (hOi5.trans ((congrArg oiAdlFields hM4).trans
        (hOi3.trans (hOi2.trans (congrArg oiAdlFields hM1)))))
  obtain ⟨tr, rew, ft, -⟩ := liq_mode1_body_pres qf (UInt64.lt_iff_toNat_lt.mpr hi) act room.1 room.2 run
  refine ⟨hSf0, b9, l, nd9, hl', ⟨ol, sl, ml⟩, wr7, neVictim, lDex, owner8, qf, tr, rew, hOiAdlTake, fun x hx =>
    ft.mem x fun h => hx (h.elim (fun lt => .inl (Nat.lt_of_lt_of_le lt room.2)) fun h => .inr ?_)⟩
  simp only [TradeW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
  rcases h with h | h | h | h
  · exact slotDirty b9 (nd9 0 (.inl (by decide))) (by decide) (acctFit b9 B.hd B.isD.2.1) (rec_span pf.vd (by decide) h)
  · exact slotDirty b9 (nd9 1 (.inl (by decide))) (by decide) (acctFit b9 B.hm B.isM.2.1)
      (rec_span pf.vm (by decide) h.2.1)
  · exact slotDirty b9 (nd9 2 (.inl (by decide))) (by decide) (acctFit b9 B.hp B.isP.2.1) (rec_span pf.vp (by decide) h)
  · exact slotDirty b9 n7 (by decide) (acctFit b9 hl' sl) (rec_span vl (by decide) h)

private theorem liq_entry_build {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (nd : ∀ i, b.nonDup i = true) (hModeLe : byteArrayRead ix 1 ≤ 1)
    (hO0 : accOwner b.sPre (b.slotPtr 0) = readPubkey b.sPre b.progIdPtr)
    (hL0 : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = Dex.size)
    (hM0 : b.sPre.readU32 (b.dataPtr 0) = MAGIC_DEX)
    (hW0 : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (hO1 : accOwner b.sPre (b.slotPtr 1) = readPubkey b.sPre b.progIdPtr)
    (hL1 : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size)
    (hM1 : b.sPre.readU32 (b.dataPtr 1) = MAGIC_MARKET)
    (hW1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (hO2 : accOwner b.sPre (b.slotPtr 2) = readPubkey b.sPre b.progIdPtr)
    (hL2 : b.sPre.readU64 (b.slotPtr 2 + ABI.accDataLenOffset) = PflOff.size)
    (hM2 : b.sPre.readU32 (b.dataPtr 2) = MAGIC_PORTFOLIO)
    (hW2 : b.sPre.readU8 (b.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0)
    (hMDex : readPubkey b.sPre (b.dataPtr 1 + Market.dexOff) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)))
    (hPDex : readPubkey b.sPre (b.dataPtr 2 + PortfolioHeader.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)))
    (hDMint : readPubkey b.sPre (b.dataPtr 0 + Dex.quoteMintOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)))
    (hDVault : readPubkey b.sPre (b.dataPtr 0 + Dex.vaultPdaOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)))
    (hVOwn : accOwner b.sPre (b.slotPtr 5) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)))
    (hTok : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = splTokenProgId ∨
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = splToken2022ProgId)
    (hNeLV : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) ≠
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5))) :
    ∃ d m p, LiqBase c metas signers ix pid b nd d m p := by
  have acct (i : Fin 7) {sz : UInt64} {magic : UInt32}
      (hO : accOwner b.sPre (b.slotPtr i.val) = readPubkey b.sPre b.progIdPtr)
      (hLn : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : b.sPre.readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPre) (nd i) h4 (fun _ _ => rfl)
      (hO.trans b.lift_progId) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 hO0 hL0 hM0
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 hO1 hL1 hM1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 hO2 hL2 hM2
  have wr3 (i : Fin 7) (hi : i.val ≤ 2) : metaIsWritable metas (b.key i) = true := by
    have hW := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1
    rcases i with ⟨v, hv⟩
    dsimp only at hi
    match v, hi, hv with
    | 0, _, _ => exact hW.mp hW0
    | 1, _, _ => exact hW.mp hW1
    | 2, _, _ => exact hW.mp hW2
    | _ + 3, hi, _ => omega
  have dj (i j : Fin 7) (ne : i ≠ j) {a1 a2 : ChainAcct} {s1 s2 : UInt64}
      (h1 : c.accts (b.key i) = some a1) (h2 : c.accts (b.key j) = some a2)
      (e1 : a1.data.size = s1.toNat) (e2 : a2.data.size = s2.toNat) :=
    b.lift_disj_data ne (nd i) (nd j) (acctFit b h1 e1) (acctFit b h2 e2)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    ⟨vd, vm, vp, dj 0 1 (by decide) hd hm sd sm, dj 0 2 (by decide) hd hp sd sp, dj 1 2 (by decide) hm hp sm sp⟩
  have key (i : Fin 7) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (fun _ _ => rfl)).1
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) := by
    have hEq := accountEq b hd
    have hPre := Dex.readBytes_eq_read_pre b (nd 0) (acctFit b hd sd)
    rw [hEq] at hPre
    exact hPre
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) := by
    have hEq := accountEq b hm
    have hPre := Market.readBytes_eq_read_pre b (nd 1) (acctFit b hm sm)
    rw [hEq] at hPre
    exact hPre
  have pR : pflOf p = PortfolioHeader.read b.sPre (b.dataPtr 2) := by
    have hEq := accountEq b hp
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd 2) (Nat.le_trans (by decide) (acctFit b hp sp))
    rw [hEq] at hPre
    exact hPre
  have dirty : ∀ {i x : UInt64}, i.toNat < 8 →
      (Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) x ∨
        inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) →
      b.inDirtyDataSlots [0, 1, 2] x := by
    intro i x hi hx
    have sdOf (j : Fin 7) (hj : j.val ∈ [0, 1, 2]) {sz : UInt64} {a : ChainAcct} (ha : c.accts (b.key j) = some a)
        (hs : a.data.size = sz.toNat) (h : inSpan (b.dataPtr j.val) sz x) :=
      slotDirty b (nd j) hj (acctFit b ha hs) h
    have leg (h : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) :=
      sdOf 2 (by decide) hp sp (Specs.legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ h))
    rcases hx with (h | h | h | h) | h
    · exact sdOf 0 (by decide) hd sd (inFieldSpans_inSpan vd (by decide) h)
    · exact sdOf 1 (by decide) hm sm (inFieldSpans_inSpan vm (by decide) h)
    · exact sdOf 2 (by decide) hp sp (inFieldSpans_inSpan vp (by decide) h)
    · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
    · exact leg h
  have hMktDexRd (s0 : SvmState) (q : Ptr) : (Market.read s0 q).dex = readPubkey s0 (q + Market.dexOff) := rfl
  have hPflDexRd (s0 : SvmState) (q : Ptr) :
      (PortfolioHeader.read s0 q).dex = readPubkey s0 (q + PortfolioHeader.dexOff) := rfl
  have hDexMintRd (s0 : SvmState) (q : Ptr) : (Dex.read s0 q).quoteMint = readPubkey s0 (q + Dex.quoteMintOff) := rfl
  have hDexVaultRd (s0 : SvmState) (q : Ptr) : (Dex.read s0 q).vaultPda = readPubkey s0 (q + Dex.vaultPdaOff) := rfl
  exact ⟨d, m, p, hModeLe, hd, hm, hp, ⟨od, sd, md⟩, ⟨om, sm, mm⟩, ⟨op, sp, mp⟩, wr3,
    (congrArg Market.dex mR).trans ((hMktDexRd _ _).trans (hMDex.trans (key 0))),
    (congrArg PortfolioHeader.dex pR).trans ((hPflDexRd _ _).trans (hPDex.trans (key 0))),
    (congrArg Dex.quoteMint dR).trans ((hDexMintRd _ _).trans (hDMint.trans (key 4))),
    (congrArg Dex.vaultPda dR).trans ((hDexVaultRd _ _).trans (hDVault.trans (key 5))),
    fun hEq => hNeLV ((key 3).trans (hEq.trans (key 5).symm)),
    hTok.imp ((key 6).symm.trans ·) ((key 6).symm.trans ·),
    (ConstructiveChainAuto.slotFacts b (by decide) (nd 5)).owner.symm.trans (hVOwn.trans (key 6)),
    pf, dirty⟩

private theorem liq_entry_sym {s sPost : SvmState}
    {a0 a1 a2 a3 a4 a5 a6 ixPtr pidPtr : Ptr} {ixLen : UInt64}
    {k : UInt64 → UInt8 → UInt64 → SolanaM Unit}
    (run : (do
      let n ← Input.numAccounts ACC_MEM_LO
      let mode ← loadOptU8 ixPtr ixLen 1
      SolanaM.require (mode ≤ 1) PErr.invalidParams
      let reqQty ← loadOptU64 ixPtr ixLen 2
      (liq_priv% checkDexMarketPortfolio) a0 a1 a2 pidPtr
      Market.require_dex (AccountView.dataPtr a1) (AccountView.keyPtr a0) PErr.dexMismatch
      PortfolioHeader.require_dex (AccountView.dataPtr a2) (AccountView.keyPtr a0) PErr.dexMismatch
      checkDexVaultAndMint (AccountView.dataPtr a0) a4 a5 a6
      requireKeyNe (AccountView.keyPtr a3) (AccountView.keyPtr a5) PErr.aliasedAccounts
      k n mode reqQty) s = .ok () sPost) :
    ((if ixLen > 1 then s.readU8 (ixPtr + 1) else 0) ≤ 1 ∧
      accOwner s a0 = readPubkey s pidPtr ∧
      s.readU64 (a0 + ABI.accDataLenOffset) = Dex.size ∧
      s.readU32 (AccountView.dataPtr a0) = MAGIC_DEX ∧
      s.readU8 (a0 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s a1 = readPubkey s pidPtr ∧
      s.readU64 (a1 + ABI.accDataLenOffset) = Market.size ∧
      s.readU32 (AccountView.dataPtr a1) = MAGIC_MARKET ∧
      s.readU8 (a1 + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s a2 = readPubkey s pidPtr ∧
      s.readU64 (a2 + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr a2) = MAGIC_PORTFOLIO ∧
      s.readU8 (a2 + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr a1 + Market.dexOff) = readPubkey s (AccountView.keyPtr a0) ∧
      readPubkey s (AccountView.dataPtr a2 + PortfolioHeader.dexOff) = readPubkey s (AccountView.keyPtr a0) ∧
      readPubkey s (AccountView.dataPtr a0 + Dex.quoteMintOff) = readPubkey s (AccountView.keyPtr a4) ∧
      readPubkey s (AccountView.dataPtr a0 + Dex.vaultPdaOff) = readPubkey s (AccountView.keyPtr a5) ∧
      accOwner s a5 = readPubkey s (AccountView.keyPtr a6) ∧
      (readPubkey s (AccountView.keyPtr a6) = splTokenProgId ∨
        readPubkey s (AccountView.keyPtr a6) = splToken2022ProgId) ∧
      readPubkey s (AccountView.keyPtr a3) ≠ readPubkey s (AccountView.keyPtr a5)) ∧
      ∃ reqQty, k (s.readU64 ACC_MEM_LO) (if ixLen > 1 then s.readU8 (ixPtr + 1) else 0) reqQty s = .ok () sPost := by
  iterate 2
    svm_symexec run
    replace run := conditionalRead (HandlerStepAuto.step_if_bind run) rfl rfl
  svm_symexec run using [liq_priv% checkDexMarketPortfolio,
    Percolator.Core.Kernels.checkDexVaultAndMint, Percolator.Core.Kernels.checkTokenProg]
  have ht := (kernel_checkToken_iff .. |>.mp hcheckTokenOr2022ProgWithErr).1
  exact ⟨⟨hreq, howned, howned_1, howned_2, by assumption, howned_3, howned_1_1, howned_2_1,
    by assumption, howned_4, howned_1_2, howned_2_2, by assumption, hkey, hkey_1, hkey_2.symm, hkey_3.symm, hkey_5,
    ht, by assumption⟩, _, run⟩

private theorem liq_entry_core {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
    {k : UInt64 → UInt8 → UInt64 → SolanaM Unit}
    (run : (do
      let n ← Input.numAccounts ACC_MEM_LO
      let mode ← loadOptU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 1
      SolanaM.require (mode ≤ 1) PErr.invalidParams
      let reqQty ← loadOptU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) (UInt64.ofNat ix.size) 2
      (liq_priv% checkDexMarketPortfolio) (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr
      Market.require_dex (AccountView.dataPtr (b.slotPtr 1)) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch
      PortfolioHeader.require_dex (AccountView.dataPtr (b.slotPtr 2)) (AccountView.keyPtr (b.slotPtr 0))
        PErr.dexMismatch
      checkDexVaultAndMint (AccountView.dataPtr (b.slotPtr 0)) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      requireKeyNe (AccountView.keyPtr (b.slotPtr 3)) (AccountView.keyPtr (b.slotPtr 5)) PErr.aliasedAccounts
      k n mode reqQty) b.sPre = .ok () sPost) :
    (∃ d m p, LiqBase c metas signers ix pid b nd d m p) ∧
      ∃ reqQty, k (.ofNat metas.length) (byteArrayRead ix 1) reqQty b.sPre = .ok () sPost := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, reqQty, hK⟩ :=
    liq_entry_sym run
  have hMode : (if UInt64.ofNat ix.size > 1 then b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) else 0) =
      byteArrayRead ix 1 := mode_byte_pid hB b
  have hn : b.sPre.readU64 ACC_MEM_LO = .ofNat metas.length :=
    b.validInput.numAccsEq.trans (congrArg UInt64.ofNat (txAccSpecs_length ..))
  rw [hMode] at h1 hK
  rw [hn] at hK
  exact ⟨liq_entry_build b nd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20, reqQty, hK⟩

/-- World-free post-fee outcome of `handleLiquidate`. -/
private structure LiqZeroCore {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (m1 : Bool) (sPost : SvmState) (i : UInt64) (sM : SvmState)
    (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  leg : i.toNat < 8
  ctx : Ctx b.sPre sM (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D M H L
  dm : DM (fun k => k = .pnl ∨ k = .loser ∨ (m1 = false ∧ k = .badDebt)) m1 m1
    (Dex.read b.sPre (b.dataPtr 0)) D (Market.read b.sPre (b.dataPtr 1)) M
  pfl : (H.magic, H.dex) =
    ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex)
  active : L.active ≠ 0
  lock : LegMove (PortfolioHeader.read b.sPre (b.dataPtr 2)) H
    (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) L
  room : StackRoom sM 700
  livePre : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED
  oiAdl : oiAdlFields M = oiAdlFields (Market.read b.sPre (b.dataPtr 1))
  tail : (m1 = false ∧ TailOut (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i b.sPre D M H L sPost ∧
      Mode0AdlPost M (Market.read sPost (b.dataPtr 1))) ∨
    (m1 = true ∧ ∃ shortfall mid cur raw fc side,
      liqTakeoverProg b shortfall mid cur raw fc i side sM = .ok () sPost)

private structure LiqFeeCore {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (m1 : Bool) (sPost : SvmState) (i fee : UInt64) (dec bump : UInt8) (sF sC : SvmState)
    (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  leg : i.toNat < 8
  feePos : 0 < fee.toNat
  isMode1 : m1 = true
  rt : RtMeta b.sPre sF
  room : StackRoom sF 1100
  xfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
    fee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC
  ctx : Ctx b.sPre sF (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i)
    {D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee} M H L
  dm : DM (fun k => k = .pnl ∨ k = .loser ∨ (m1 = false ∧ k = .badDebt)) m1 m1
    (Dex.read b.sPre (b.dataPtr 0)) D (Market.read b.sPre (b.dataPtr 1)) M
  capital : fee.toNat ≤ D.totalCapital.toNat
  funded : fee.toNat ≤ D.vaultBalance.toNat
  pfl : (H.magic, H.dex) =
    ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex)
  active : L.active ≠ 0
  lock : LegMove (PortfolioHeader.read b.sPre (b.dataPtr 2)) H
    (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) L
  preActive : (Market.read b.sPre (b.dataPtr 1)).status = STATUS_ACTIVE
  live : M.status ≠ STATUS_RESOLVED
  oiAdl : oiAdlFields M = oiAdlFields (Market.read b.sPre (b.dataPtr 1))
  tail : StackRoom sC 128 → (Leg.read sC (legPtrAt (b.dataPtr 2) i)).active ≠ 0 →
    ((Market.read sC (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (b.dataPtr 1)).status = STATUS_WINDDOWN) →
    (m1 = false ∧ TailOut (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) i sC
      (Dex.read sC (b.dataPtr 0)) (Market.read sC (b.dataPtr 1))
      (PortfolioHeader.read sC (b.dataPtr 2)) (Leg.read sC (legPtrAt (b.dataPtr 2) i)) sPost ∧
      Mode0AdlPost (Market.read sC (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1))) ∨
    (m1 = true ∧ ∃ shortfall mid cur raw fc side,
      liqTakeoverProg b shortfall mid cur raw fc i side sC = .ok () sPost)

private structure LiqGateFacts {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {d m p : ChainAcct} (b : TxSlotBundle c metas signers ix pid 7)
    (nd : ∀ i, b.nonDup i = true) (B : LiqBase c metas signers ix pid b nd d m p)
    (i : UInt64) : Prop where
  mActive : (mktOf m).status = STATUS_ACTIVE
  oracleFresh : c.slot.toNat ≤ (mktOf m).lastOracleSlot.toNat + (mktOf m).maxStaleness.toNat
  hi : i.toNat < MAX_LEGS.toNat
  openLeg : isOpenLeg (legAt p.data i.toNat) = true
  legMkt : (legAt p.data i.toNat).market = b.key 1
  legMid : (legAt p.data i.toNat).marketId = (mktOf m).marketId
  rawPos : 0 < (legAt p.data i.toNat).rawBasis
  oiPos : 0 < legOi (legAt p.data i.toNat) (mktOf m)
  otherFresh : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i.toNat →
    isOpenLeg (legAt p.data j) = true → (legAt p.data j).lastRefreshSlot = c.slot
  settledGate : LiqSettledUnderMargin c pid metas signers ix i.toNat

local macro "peel_step_rt_l " v:ident "," st:ident "," k:ident "," k0:ident "," rm:term "," rt:ident "," h:ident ","
    sp:term "," rtf:term : tactic => `(tactic| (
  obtain ⟨$v, $st, hk, $h⟩ := (bind_ok_iff ..).mp $h
  have $k := ($k0).trans ($sp (stepRoom $k0 $rm _) hk)
  have $rt := ($rt).trans ($rtf hk)))

private theorem ctx_step_l {α : Type} {d m p lp : Ptr} (f : Frame d m p lp) {m0 : SolanaM α}
    {k : α → SolanaM Unit} {s0 s sPost : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {N kN : Nat} {P : α → Prop} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s N) (hle : 8 ≤ N := by decide)
    (sp : ∀ {r s'}, StackRoom s 8 → m0 s = .ok r s' → P r ∧ StepOK s s' kN) (h : (m0 >>= k) s = .ok () sPost)
    (hk : kN ≤ 8 := by decide) :
    ∃ r s', P r ∧ Ctx s0 s' d m p lp D M H L ∧ StackRoom s' (N - 8) ∧ k r s' = .ok () sPost := by
  obtain ⟨r, s', hm, hf⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hp, st⟩ := sp (room.mono hle) hm
  exact ⟨r, s', hp, c.stackOnly f st.2.1, stepRoom st room (N - 8) (by omega), hf⟩

local macro "peel_sp_l " h:ident "," r:ident "," sp:term : tactic => do
  let hk := Lean.mkIdent `hk
  `(tactic| (ctx_peel_step $h
             have $r := StackRoom.of_sp_eq $r ($sp $hk)))

local macro "peel_sp_rt_l " h:ident "," r:ident "," rt:ident "," sp:term "," rtf:term : tactic => do
  let hk := Lean.mkIdent `hk
  `(tactic| (peel_sp_l $h, $r, $sp
             have $rt := ($rt).trans ($rtf $hk)))

private theorem liq_body_core {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (run : handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () sPost) :
    ∃ (b : TxSlotBundle c metas signers ix pid 7) (nd : ∀ i, b.nonDup i = true)
      (d m p : ChainAcct) (B : LiqBase c metas signers ix pid b nd d m p) (i : UInt64),
      LiqGateFacts b nd B i ∧
      ((∃ sM D M H L, LiqZeroCore b (byteArrayRead ix 1 == 1) sPost i sM D M H L) ∨
       ∃ fee dec bump sF sC D M H L,
         LiqFeeCore b (byteArrayRead ix 1 == 1) sPost i fee dec bump sF sC D M H L) := by
  have hRunOrig := run
  unfold handleLiquidate LiquidateBaseAccs.unpack unpack7 at run
  rw [bind_assoc] at run
  obtain ⟨b, nd, run⟩ := peel_vault_prefix (ctx := .empty) (hCpi := defaultCpiHandler) (pid := pid) hB run
  have hUnpEq : TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix pid) =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) b.sPre := by
    unfold handleLiquidate at hRunOrig
    unfold TradeAndLiqOps.LiquidateBaseAccs.unpack at hRunOrig ⊢
    obtain ⟨_, _, hUnp, _⟩ := (bind_ok_iff ..).mp hRunOrig
    obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ixS, pidPtr⟩, parsed, hU7, _⟩ := (bind_ok_iff ..).mp hUnp
    obtain ⟨rfl, b', _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := unpack7_bundle hB hU7
    exact (bind_ok_iff ..).mpr ⟨_, _, hU7, rfl⟩
  simp -zeta only [pure_bind] at run
  obtain ⟨⟨d, m, p, B⟩, reqQty, run⟩ := liq_entry_core hB b nd run
  generalize hM : byteArrayRead ix 1 = mode at run ⊢
  have stable : ((mode == 1) || (mode == 1)) = true → (mode == 0) = false :=
    fun h => beq_iff_eq.mp (Bool.or_self _ ▸ h) ▸ rfl
  have pf := B.pf
  generalize hdP : AccountView.dataPtr (TxSlotBundle.slotPtr b 0) = dP at run
  generalize hmP : AccountView.dataPtr (TxSlotBundle.slotPtr b 1) = mP at run
  generalize hpP : AccountView.dataPtr (TxSlotBundle.slotPtr b 2) = pP at run
  have pf' : PFrame dP mP pP := hdP ▸ hmP ▸ hpP ▸ pf
  svm_symexec run 2
  peel run with slot clockPost hClock
  have hSlotEq : slot = c.slot := getClockSlot_slot_eq hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock : MemStackOr b.sPre clockPost (fun _ => False) := cf.to_memStackOr (Nat.le_refl _)
  have rt := getClockSlot_rt hClock
  svm_symexec run using [Percolator.Core.Kernels.checkOracleFresh, findLegLoop_spec]
  subst clockPost₁
  have hOraLe : slot.toNat ≤ (clockPost.readU64 (mP + Market.lastOracleSlotOff)).toNat +
      (clockPost.readU64 (mP + Market.maxStalenessOff)).toNat :=
    oracleFresh_le_of_req (by assumption)
  have hlt : slotIdx < MAX_LEGS := by assumption
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt
  generalize hSideEq : clockPost.readU8 (_ + Leg.sideOff) = side at run
  generalize hRawEq : clockPost.readU64 (_ + Leg.rawBasisOff) = rawB at run
  have f := pf'.leg hi
  have c0 := (Ctx.init (s := b.sPre) (d := dP) (m := mP) (p := pP) (lp := legPtrAt pP slotIdx)).stackOnly f clock
  generalize hH : PortfolioHeader.read b.sPre pP = H0 at c0
  generalize hL : Leg.read b.sPre (legPtrAt pP slotIdx) = L0 at c0
  have act : L0.active ≠ 0 := c0.rl ▸ FirstRes.active hfindLegLoop_1 hlt
  have hMidEq : L0.marketId = (Market.read b.sPre mP).marketId := by
    have hF1 : (Leg.read clockPost (legPtrAt pP slotIdx)).marketId =
        (Market.read clockPost mP).marketId :=
      (hfindLegLoop_1.resolve_right (fun ⟨hEq, _⟩ => absurd hEq (UInt64.ne_of_lt hlt))).2.2.1.2
    rw [c0.rl, c0.rm] at hF1
    exact hF1
  obtain ⟨shortfall, settled, hSettle, run⟩ := (bind_ok_iff ..).mp run
  have spRoom : StackRoom clockPost 96 := ⟨Nat.le_trans (show 96 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩
  have ⟨s1, s2⟩ := (settleAndRefreshLeg_foot hlt spRoom.1 hSettle).2
  have act0 : (Market.read b.sPre mP).status = STATUS_ACTIVE := by
    simpa [Market.read] using (show b.sPre.readU8 (mP + Market.statusOff) = STATUS_ACTIVE from by assumption)
  obtain ⟨D1, M1, H1, L1, c1, dm, hp1, i3, bal⟩ := settle_dm
    (ok := fun k => k = .pnl ∨ k = .loser ∨ ((mode == 1) = false ∧ k = .badDebt)) pf' hi c0 act
    (spRoom.mono (by decide)) hSettle stable (.inl (fun e => absurd (act0.symm.trans e) (by decide)))
    (.inl rfl) (.inr (.inl rfl)) fun h0 => .inr (.inr ⟨beq_iff_eq.mp h0 ▸ by decide, rfl⟩)
  have hSfZero := settle_shortfall_zero_cap_local pf' hi (spRoom.mono (by decide)) hSettle
  have hOiSettle : oiAdlFields M1 = oiAdlFields (Market.read b.sPre mP) :=
    (congrArg oiAdlFields c1.rm.symm).trans
      ((settle_keeps_oiAdl pf' hi (spRoom.mono (by decide)) hSettle).trans (congrArg oiAdlFields c0.rm))
  have rt := rt.trans (settleAndRefreshLeg_rt hSettle)
  have live1 : M1.status ≠ STATUS_RESOLVED := fun e => absurd (act0.symm.trans (dm.ins.st.mp e)) (by decide)
  have hM1 : M1.status = STATUS_ACTIVE ∨ M1.status = STATUS_WINDDOWN :=
    (dm.bufRel (act0 ▸ by decide)).mono.elim (Or.imp (·.trans act0) (·.2)) fun ⟨_, hr⟩ => absurd hr live1
  have big : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have s0 : STACK_MEM_HI.toNat - 40 ≤ clockPost.stackSp.toNat := cs.1
  have s3 : clockPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := cs.2
  have up : settled.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec run 5
  generalize hfc : settled.readU64 (pP + PortfolioHeader.capitalOff) = freeCap at run
  generalize hll : settled.readU64 (legPtrAt pP slotIdx + Leg.lockedMmOff) = lockV at run
  generalize hlm : settled.readU64 (legPtrAt pP slotIdx + Leg.cachedMmOff) = legMm at run
  generalize hpp : settled.readU64 (legPtrAt pP slotIdx + Leg.posPnlOff) = posPnl at run
  generalize (if (decide (shortfall > 0) || freeCap == 0 && lockV == 0 || reqQty == 0 || decide (reqQty ≥ rawB)) =
    true then rawB else reqQty) = rawClose at run
  generalize hK : (fun __x : Ptr × UInt64 => (stackAlloc 40 >>= _ : SolanaM Unit)) = K at run
  svm_symexec run 1
  have hA (x : Ptr × UInt64) (run : K x settled₂ = .ok () sPost) :
      LiqGateFacts b nd B slotIdx ∧
      ((∃ sM D M H L, LiqZeroCore b (mode == 1) sPost slotIdx sM D M H L) ∨
       ∃ fee dec bump sF sC D M H L, LiqFeeCore b (mode == 1) sPost slotIdx fee dec bump sF sC D M H L) := by
    subst hK
    svm_symexec run
    have rt8 : RtMeta settled settled₈ := by
      rw [hsettled₈, hsettled₇, hsettled₆, hsettled₅, hsettled₄, hsettled₃, hsettled₂, hsettled₁]
      exact ⟨rfl, rfl, rfl, rfl⟩
    have b2 : freshCtx.toNat + 40 ≤ settled.stackSp.toNat := by svm_frame_arith
    obtain ⟨_, sL, hLoop, run⟩ := (bind_ok_iff ..).mp run
    have ⟨t1, t2⟩ := hstack
    have ⟨lf, t3, t4⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by omega) hLoop
    have hStackFrame : MemStackOr settled settled₈ (fun _ => False) :=
      (hframe.weaken_below (V := fun _ => False) (by
        foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx])).to_memStackOr (by omega)
    have c2 := c1.stackOnly f (hStackFrame.trans_same (lf.to_memStackOr (by omega)))
    have upL : sL.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have rt := (rt.trans rt8).trans (checkAllLegsFreshLoop_rt hLoop)
    have roomL : StackRoom sL 2000 := ⟨by omega, upL⟩
    clear hframe hstack
    have hFreshSnap : ∀ j : UInt64, j.toNat < 8 →
        (Leg.read settled₈ (legPtrAt pP j)).active ≠ 0 →
        (Leg.read settled₈ (legPtrAt pP j)).side ≠ SIDE_FLAT →
        (Leg.read settled₈ (legPtrAt pP j)).lastRefreshSlot = slot :=
      checkAllLegsFreshLoop_snapshot (locked := false) pf'.arr
        ⟨by
          have h0 : (0 : UInt64).toNat = 0 := rfl
          have hF : (if false = true then 320 else 192) = 192 := rfl
          rw [h0] at t3
          rw [hF]
          omega, by omega⟩ hLoop
    have hLegSettledEq : ∀ j : UInt64, j.toNat < 8 →
        Leg.read settled₈ (legPtrAt pP j) = Leg.read settled (legPtrAt pP j) := fun j hj =>
      Leg.read_eq_of_memStackOr (pf'.leg hj).vl hStackFrame fun x hx _ => False.elim ‹_›
    svm_symexec run 9 using [Percolator.Core.Kernels.sideEffQty]
    have hModeOrSf : mode = 1 ∨ shortfall > 0 := by assumption
    have hLiqGuard : shortfall > 0 ∨ freeCap + lockV + posPnl < legMm := by assumption
    have hAdd1 : freeCap.toNat + lockV.toNat < 2 ^ 64 := by assumption
    have hAdd2 : (freeCap + lockV).toNat + posPnl.toNat < 2 ^ 64 := by assumption
    -- Now peel fee and mode fork!
    obtain ⟨closeEff, s1, hk, run⟩ := (bind_ok_iff ..).mp run
    have k1 := (effQtyCeil_spec ⟨by omega, upL⟩ hk).2
    have rt := rt.trans (effQtyCeil_rt hk)
    peel_step_rt_l notional, s2, k2, k1, roomL, rt, run, (fun r h => (mulDiv64Ceil_step r h).2.2), mulDiv64Ceil_rt
    svm_symexec run 1
    peel_step_rt_l maxFee, s3, k3, k2, roomL, rt, run, (fun r h => (mulDiv64_step r h).2.2), mulDiv64_rt
    generalize hfee : (if maxFee < freeCap + lockV then maxFee else freeCap + lockV) = fee at run
    extract_lets isLong postAvail jpD jpM feeFree feeLock jpX jpL at run
    generalize hK2 : (fun __r : Unit => if fee > 0 then _ else jpM ()) = K2 at run
    have hTail {s0 sC : SvmState} {D : Dex} {M0 : Market} {Hc : PortfolioHeader} {Lc : Leg}
        (c : Ctx s0 sC dP mP pP (legPtrAt pP slotIdx) D M0 Hc Lc) (actC : Lc.active ≠ 0) (room : StackRoom sC 128)
        (hM0 : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN) (h : jpM () sC = .ok () sPost) :
        ((mode == 1) = false ∧ TailOut dP mP pP slotIdx s0 D M0 Hc Lc sPost ∧
          Mode0AdlPost M0 (Market.read sPost mP)) ∨
          ((mode == 1) = true ∧ shortfall = 0 ∧ ∃ mid cur raw fc side,
            liqTakeoverProg b shortfall mid cur raw fc slotIdx side sC = .ok () sPost) := by
      have live : M0.status ≠ STATUS_RESOLVED := hM0.elim (· ▸ by decide) (· ▸ by decide)
      have fin {s : SvmState} {M : Market} (c : Ctx s0 s dP mP pP (legPtrAt pP slotIdx) D M Hc Lc)
          (dm : DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M) (room : StackRoom s 40)
          (hAdlM : Mode0AdlPost M0 M)
          (h : (debitLegRaw mP pP slotIdx rawClose slot >>= fun _ => freeLegIfEmpty pP slotIdx) s = .ok () sPost) :
          TailOut dP mP pP slotIdx s0 D M0 Hc Lc sPost ∧ Mode0AdlPost M0 (Market.read sPost mP) := by
        obtain ⟨_, sK, hDebit, hFree⟩ := (bind_ok_iff ..).mp h
        obtain ⟨M', H', L', cD, dmD, hpD, actD, lkD⟩ := debit_dm pf' hi c actC room hDebit
        have ⟨hOiD, hStD⟩ := debit_keeps_oiAdl pf' hi room hDebit
        have hMFree := (freeLegIfEmpty_spec pf' slotIdx hi sK sPost hFree).2.2.2.2.2.2
        have hOiPost : oiAdlFields (Market.read sPost mP) = oiAdlFields M :=
          (congrArg oiAdlFields hMFree).trans (hOiD.trans (congrArg oiAdlFields c.rm))
        have hStPost : (Market.read sPost mP).status = M.status :=
          (congrArg Market.status hMFree).trans (hStD.trans (congrArg Market.status c.rm))
        obtain ⟨hO1, hO2, hR1, hR2, hA1, hA2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
          simpa only [oiAdlFields, Prod.mk.injEq] using hOiPost
        refine ⟨⟨sK, M', H', L', cD, dm.trans dmD, hpD, actD, lkD, hFree⟩, ?_⟩
        unfold Mode0AdlPost at hAdlM ⊢
        rw [hO1, hO2, hR1, hR2, hA1, hA2, hStPost]
        exact hAdlM
      simp -zeta +zetaDelta only at h
      rcases ifRun h with ⟨m1, h⟩ | ⟨m0, h⟩
      · subst hdP hmP hpP
        have hSfEq : shortfall = 0 := by
          obtain ⟨_, _, hR, _⟩ := (bind_ok_iff ..).mp h
          exact beq_iff_eq.mp ((require_ok_iff ..).mp hR).1
        exact .inr ⟨m1, hSfEq, _, _, _, _, _, h⟩
      refine .inl ⟨Bool.eq_false_iff.mpr m0, ?_⟩
      have dm0 : DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M0 := .refl
      ctx_peel_step h
      rcases ifRun h with ⟨hWdEq, h⟩ | ⟨hNW, h⟩
      case' inl =>
        have room := room.mono (show 64 ≤ 128 by decide)
        have hStWd : M0.status = STATUS_WINDDOWN := by
          simpa [c.rm] using hWdEq
        have hAdlKeep : (M0.adlLong ≤ ADL_ONE ∧ M0.adlShort ≤ ADL_ONE) →
            M0.adlLong ≤ ADL_ONE ∧ M0.adlShort ≤ ADL_ONE := id
      case' inr =>
        have actM0 : M0.status = STATUS_ACTIVE := hM0.resolve_right fun hw => hNW (by simpa [c.rm] using hw)
        have adl {s : SvmState} {Mx : Market} {oi raw : UInt64} {N : Nat} {k : UInt64 → SolanaM Unit}
            (c : Ctx s0 s dP mP pP (legPtrAt pP slotIdx) D Mx Hc Lc) (rm : StackRoom s N) (hle : 8 ≤ N := by decide)
            (h : (deriveAdlU64 oi raw >>= k) s = .ok () sPost) :=
          ctx_step_l f c rm hle (P := fun r =>
            r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
            r.toNat ≤ 1000000000) (fun r h =>
            let sp := deriveAdlU64_spec r h
            ⟨⟨sp.1, sp.2.1⟩, sp.2.2⟩) h
        ctx_peel h
        obtain ⟨effProp, _, -, c, room, h⟩ := ctx_step_l f c room (by decide)
          (fun r h => ⟨trivial, (proportionalOiForRawU64_spec r h).2⟩) h
        ctx_peel h
        obtain ⟨dLFloor, _, ⟨hDLFloorEq, _⟩, c, room, h⟩ := adl c room (by decide) h
        obtain ⟨dSFloor, _, ⟨hDSFloorEq, _⟩, c, room, h⟩ := adl c room (by decide) h
        rcases ifRun h with ⟨-, h⟩ | ⟨hNotBelow, h⟩
        case' inl =>
          peel_sp_l h, room, storeU8_sp
          have room := room.mono (show 64 ≤ 104 by decide)
          obtain ⟨M2, c, dm0, hStWd, hAdlKeep⟩ : ∃ M2, Ctx s0 _ dP mP pP (legPtrAt pP slotIdx) D M2 Hc Lc ∧
              DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D D M0 M2 ∧
              M2.status = STATUS_WINDDOWN ∧
              ((M0.adlLong ≤ ADL_ONE ∧ M0.adlShort ≤ ADL_ONE) → M2.adlLong ≤ ADL_ONE ∧ M2.adlShort ≤ ADL_ONE) :=
            ⟨_, c, ⟨rfl, id, fun ⟨a1, a2, a3, a4, a5, _⟩ => ⟨a1, a2, a3, a4, a5, fun e => absurd e
              (show STATUS_WINDDOWN ≠ STATUS_RESOLVED by decide)⟩, rfl, .setStatus live (by decide),
              fun _ => ⟨fun h => absurd h live, .inl (.inr ⟨actM0, rfl⟩), rfl,
                fun _ => ⟨Nat.le_refl _, ((congrArg (M0.cumBadDebtPaid + ·) (UInt64.sub_self M0.buffer)).trans
                  (UInt64.add_zero _)).symm⟩,
                fun e => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from e) (by decide)⟩, .refl _⟩, rfl, id⟩
        case inr =>
          ctx_peel_step h
          have hOiLeRaw := hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hOiLeRaw
          iterate 4 peel_sp_l h, room, storeU64_sp
          obtain ⟨adlL', _, ⟨hAdlLEq, le1⟩, c, room, h⟩ := adl c room (by decide) h
          peel_sp_l h, room, storeU64_sp
          obtain ⟨adlS', _, ⟨hAdlSEq, le2⟩, c, room, h⟩ := adl c room (by decide) h
          peel_sp_l h, room, storeU64_sp
          have hLeL : adlL' ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le1)
          have hLeS : adlS' ≤ ADL_ONE := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le2)
          refine fin c ⟨rfl, id, fun ⟨_, _, a3, a4, a5, a6⟩ => ⟨hLeL, hLeS, a3, a4, a5, a6⟩, rfl, .ofEq rfl,
            fun _ => .ofEq rfl, .refl _⟩ (room.mono (by decide)) ?_ h
          refine ⟨fun _ => ⟨hLeL, hLeS⟩, ?_⟩
          · intro _
            let minOi := if M0.oiLong < M0.oiShort then M0.oiLong else M0.oiShort
            let eff := if effProp < minOi then effProp else minOi
            have hEffLeMin : eff ≤ minOi := by
              dsimp only [eff]
              by_cases hlt : effProp < minOi
              · simp only [hlt, ↓reduceIte]
                exact UInt64.le_of_lt hlt
              · simp only [hlt, ↓reduceIte]
                exact UInt64.le_refl _
            have hMinLeL : minOi ≤ M0.oiLong := by
              dsimp only [minOi]
              by_cases hlt : M0.oiLong < M0.oiShort
              · simp only [hlt, ↓reduceIte]
                exact UInt64.le_refl _
              · simp only [hlt, ↓reduceIte]
                exact UInt64.not_lt.mp hlt
            have hMinLeS : minOi ≤ M0.oiShort := by
              dsimp only [minOi]
              by_cases hlt : M0.oiLong < M0.oiShort
              · simp only [hlt, ↓reduceIte]
                exact UInt64.le_of_lt hlt
              · simp only [hlt, ↓reduceIte]
                exact UInt64.le_refl _
            have hEffLeL : eff ≤ M0.oiLong := UInt64.le_trans hEffLeMin hMinLeL
            have hEffLeS : eff ≤ M0.oiShort := UInt64.le_trans hEffLeMin hMinLeS
            have hOiLLe : M0.oiLong - eff ≤ M0.oiLong := UInt64.le_iff_toNat_le.mpr (by
              rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeL)]
              omega)
            have hOiSLe : M0.oiShort - eff ≤ M0.oiShort := UInt64.le_iff_toNat_le.mpr (by
              rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeS)]
              omega)
            have hSymOi : M0.oiLong - (M0.oiLong - eff) = M0.oiShort - (M0.oiShort - eff) := UInt64.toNat_inj.mp (by
              have hEL := UInt64.le_iff_toNat_le.mp hEffLeL
              have hES := UInt64.le_iff_toNat_le.mp hEffLeS
              rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hOiLLe),
                u64_sub_toNat (UInt64.le_iff_toNat_le.mp hOiSLe),
                u64_sub_toNat hEL, u64_sub_toNat hES]
              omega)
            let rL' := M0.rawBasisLong - if (side == SIDE_LONG) = true then rawClose else 0
            let rS' := M0.rawBasisShort - if (side == SIDE_SHORT) = true then rawClose else 0
            have hAdlLNat : adlL'.toNat = adlIndexNat (M0.oiLong - eff).toNat rL'.toNat := by
              simpa only [adlIndexNat, c_adl_one, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
                UInt64.toNat_zero, rL'] using hAdlLEq
            have hAdlSNat : adlS'.toNat = adlIndexNat (M0.oiShort - eff).toNat rS'.toNat := by
              simpa only [adlIndexNat, c_adl_one, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
                UInt64.toNat_zero, rS'] using hAdlSEq
            have hDLNat : dLFloor.toNat = adlIndexNat (minOi - eff).toNat rL'.toNat := by
              simpa only [adlIndexNat, c_adl_one, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
                UInt64.toNat_zero, rL'] using hDLFloorEq
            have hDSNat : dSFloor.toNat = adlIndexNat (minOi - eff).toNat rS'.toNat := by
              simpa only [adlIndexNat, c_adl_one, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
                UInt64.toNat_zero, rS'] using hDSFloorEq
            have hRemLeL : (minOi - eff).toNat ≤ (M0.oiLong - eff).toNat := by
              rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeMin),
                u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeL)]
              have := UInt64.le_iff_toNat_le.mp hMinLeL
              omega
            have hRemLeS : (minOi - eff).toNat ≤ (M0.oiShort - eff).toNat := by
              rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeMin),
                u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeS)]
              have := UInt64.le_iff_toNat_le.mp hMinLeS
              omega
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_and] at hNotBelow
            refine ⟨hOiLeRaw.1, hOiLeRaw.2, hAdlLNat, hAdlSNat, hLeL, hLeS, ?_, ?_, hOiLLe, hOiSLe, hSymOi⟩
            · rintro ⟨hPosL, hPosS⟩
              have hEffLt : eff < minOi := by
                have hLeN := UInt64.le_iff_toNat_le.mp hEffLeMin
                have hPL := u64_pos_iff.mp hPosL
                have hPS := u64_pos_iff.mp hPosS
                rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeL)] at hPL
                rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeS)] at hPS
                apply UInt64.lt_iff_toNat_lt.mpr
                dsimp only [minOi] at hLeN ⊢
                by_cases hCmp : M0.oiLong < M0.oiShort
                · simp only [hCmp, ↓reduceIte] at hLeN ⊢
                  omega
                · simp only [hCmp, ↓reduceIte] at hLeN ⊢
                  omega
              have hNoFloor := hNotBelow.2 hEffLt
              refine ⟨fun hRL => ?_, fun hRS => ?_⟩
              · dsimp only at hRL
                have hRL' : (M0.rawBasisLong - if side = SIDE_LONG then rawClose else 0) > 0 := by
                  simpa only [beq_iff_eq] using hRL
                have hGeL : ADL_MIN ≤ dLFloor := UInt64.not_lt.mp (hNoFloor.1 hRL')
                have hGeNat : ADL_MIN.toNat ≤ adlL'.toNat := by
                  rw [hAdlLNat]
                  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hGeL)
                    (hDLNat ▸ adlIndexNat_mono_oi hRemLeL)
                exact ⟨UInt64.le_iff_toNat_le.mpr hGeNat,
                  raw_le_thousand_oi_of_adl (u64_pos_iff.mp hRL) (hAdlLNat ▸ hGeNat)⟩
              · dsimp only at hRS
                have hRS' : (M0.rawBasisShort - if side = SIDE_SHORT then rawClose else 0) > 0 := by
                  simpa only [beq_iff_eq] using hRS
                have hGeS : ADL_MIN ≤ dSFloor := UInt64.not_lt.mp (hNoFloor.2 hRS')
                have hGeNat : ADL_MIN.toNat ≤ adlS'.toNat := by
                  rw [hAdlSNat]
                  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp hGeS)
                    (hDSNat ▸ adlIndexNat_mono_oi hRemLeS)
                exact ⟨UInt64.le_iff_toNat_le.mpr hGeNat,
                  raw_le_thousand_oi_of_adl (u64_pos_iff.mp hRS) (hAdlSNat ▸ hGeNat)⟩
            · intro hZero
              dsimp only at hZero
              have hEffEq : eff = minOi := UInt64.toNat_inj.mp (by
                have hLeN := UInt64.le_iff_toNat_le.mp hEffLeMin
                have hLL := UInt64.le_iff_toNat_le.mp hMinLeL
                have hLS := UInt64.le_iff_toNat_le.mp hMinLeS
                rcases hZero with hZL | hZS
                · have h0 := congrArg UInt64.toNat hZL
                  rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeL), UInt64.toNat_zero] at h0
                  omega
                · have h0 := congrArg UInt64.toNat hZS
                  rw [u64_sub_toNat (UInt64.le_iff_toNat_le.mp hEffLeS), UInt64.toNat_zero] at h0
                  omega)
              have hSameZero := u64_eq_zero_of_not_pos (hNotBelow.1 hEffEq)
              by_cases hSideL : side = SIDE_LONG
              · simp only [hSideL, ↓reduceIte] at hSameZero
                exact .inl (by simpa only [beq_iff_eq, hSideL, ↓reduceIte] using hSameZero)
              · simp only [hSideL, ↓reduceIte] at hSameZero
                exact .inr (by simpa only [beq_iff_eq] using hSameZero)
      all_goals
        rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        all_goals
          obtain ⟨_, s5, hClose, h⟩ := (bind_ok_iff ..).mp h
          obtain ⟨-, r1, r2⟩ := closeSingleLegSide_foot (Nat.le_trans (by decide) room.1) hClose
          have hCloseAdl := closeSingleLegSide_wd_adl_le pf'.vm (room.mono (by decide)) hClose
            (by first | exact .inl rfl | exact .inr rfl)
          obtain ⟨M3, c', relC⟩ := close_rel f c (room.mono (by decide)) hClose
            (by first | exact .inl rfl | exact .inr rfl)
          have hStM3 : M3.status = STATUS_WINDDOWN := (relC.status trivial).trans hStWd
          have hAdlM3 : Mode0AdlPost M0 M3 :=
            ⟨fun hPre => c'.rm ▸ hCloseAdl (by
              rw [c.rm]
              exact hAdlKeep hPre), fun hAct => absurd (hStM3.symm.trans hAct) (by decide)⟩
          have ⟨r3, r4⟩ := room
          exact fin c' (dm0.trans (DM.ofRel relC rfl rfl (absurd · (by decide))
            fun _ hk => hk.imp_right (·.imp_right fun h => h.1))) ⟨by omega, by omega⟩ hAdlM3 h
    -- Prove mode == 1 ↔ shortfall == 0!
    have hGateOf (hModeIff : mode = 1 ↔ shortfall = 0) : LiqGateFacts b nd B slotIdx := by
      have hmP' : b.dataPtr 1 = mP := hmP
      have hpP' : b.dataPtr 2 = pP := hpP
      have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) :=
        accountEq b B.hm ▸ Market.readBytes_eq_read_pre b (nd 1) (acctFit b B.hm B.isM.2.1)
      have legReadPre : ∀ j : Nat, j < 8 →
          legAt p.data j = Leg.read b.sPre (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) := fun j hj => by
        have hpEq : b.acct 2 = p := accountEq b B.hp
        have hFit : PflOff.size.toNat ≤ (b.acct 2).data.size := acctFit b B.hp B.isP.2.1
        have hRead := (portfolioLayout.readBytes_pre b (i := 2) (nd 2) hFit).2.1 j hj
        rw [hpEq] at hRead
        exact hRead
      have hLegI : legAt p.data slotIdx.toNat = L0 := by
        rw [legReadPre slotIdx.toNat hi, UInt64.ofNat_toNat, hpP', hL]
      have hSideNe : L0.side ≠ SIDE_FLAT := by
        have hS : (Leg.read clockPost (legPtrAt pP slotIdx)).side = L0.side := congrArg Leg.side c0.rl
        rw [← hS]
        exact hreq_3.1
      have hRawPos : 0 < L0.rawBasis := by
        have hR : (Leg.read clockPost (legPtrAt pP slotIdx)).rawBasis = L0.rawBasis :=
          congrArg Leg.rawBasis c0.rl
        rw [← hR]
        exact hreq_3.2
      have hOiPos : 0 < legOi L0 (mktOf m) := by
        have hS : clockPost.readU8 (legPtrAt pP slotIdx + Leg.sideOff) = L0.side := congrArg Leg.side c0.rl
        have hO1 := hreq_4
        rw [hS] at hO1
        unfold legOi
        rw [mR, hmP']
        by_cases hLg : L0.side = SIDE_LONG
        · simp only [hLg, ↓reduceIte] at hO1
          simp only [hLg, beq_self_eq_true, ↓reduceIte]
          have hM : (Market.read clockPost mP).oiLong = (Market.read b.sPre mP).oiLong :=
            congrArg Market.oiLong c0.rm
          rw [← hM]
          exact hO1
        · simp only [hLg, ↓reduceIte] at hO1
          simp only [beq_eq_false_iff_ne.mpr hLg, Bool.false_eq_true, ↓reduceIte]
          have hM : (Market.read clockPost mP).oiShort = (Market.read b.sPre mP).oiShort :=
            congrArg Market.oiShort c0.rm
          rw [← hM]
          exact hO1
      have hMktKey : L0.market = b.key 1 := by
        have hHdr1 : AccMemUnchanged b.sPre clockPost (b.slotPtr 1) 88 := fun x hx =>
          (clock x fun h => h.elim (Nat.not_lt.mpr (Nat.le_trans (by decide)
            (Nat.le_trans (b.slot_info (nd 1)).1 hx.1))) False.elim).symm
        have hLRead : L0.market = readPubkey clockPost (legPtrAt pP slotIdx + Leg.marketOff) :=
          (congrArg Leg.market c0.rl).symm
        exact hLRead.trans (hkey.trans (b.slot_hdr_info_of_unchanged (nd 1) hHdr1).1)
      have hOtherFresh : ∀ j : Nat, j < MAX_LEGS.toNat → j ≠ slotIdx.toNat →
          isOpenLeg (legAt p.data j) = true → (legAt p.data j).lastRefreshSlot = c.slot := by
        intro j hj hne hOpen
        have hj8 : j < 8 := hj
        have hjU : j < UInt64.size := Nat.lt_trans hj8 (by decide)
        have hNeU : slotIdx ≠ UInt64.ofNat j := fun h => hne (by
          have := congrArg UInt64.toNat h
          rw [UInt64.toNat_ofNat_of_lt' hjU] at this
          exact this.symm)
        have hEqSet := Ctx.other_leg pf' hi (show (UInt64.ofNat j).toNat < 8 by
          rw [UInt64.toNat_ofNat_of_lt' hjU]
          exact hj8) hNeU c1
        have hEqPre : legAt p.data j = Leg.read settled₈ (legPtrAt pP (UInt64.ofNat j)) := by
          rw [legReadPre j hj8, hpP', hLegSettledEq (UInt64.ofNat j) (by
            rw [UInt64.toNat_ofNat_of_lt' hjU]
            exact hj8), hEqSet]
        rw [hEqPre] at hOpen ⊢
        simp only [isOpenLeg, Bool.and_eq_true, bne_iff_ne, ne_eq] at hOpen
        rw [← hSlotEq]
        exact hFreshSnap (UInt64.ofNat j) (by
          rw [UInt64.toNat_ofNat_of_lt' hjU]
          exact hj8) hOpen.1 hOpen.2
      have hSettledGate : LiqSettledUnderMargin c pid metas signers ix slotIdx.toNat := by
        refine ⟨b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
          ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr,
          b.sPre, clockPost, settled, shortfall, hUnpEq, hSlotEq ▸ hClock, ?_, ?_, hM.symm ▸ hModeIff, ?_⟩
        · rw [UInt64.ofNat_toNat, ← hSlotEq, hM]
          simpa only [TxSlotBundle.dataPtr, hdP, hmP, hpP] using hSettle
        · rw [UInt64.ofNat_toNat]
          rcases hLiqGuard with hPos | hLt
          · exact Or.inl hPos
          · right
            have hLtNat := UInt64.lt_iff_toNat_lt.mp hLt
            rw [u64_add_toNat hAdd2, u64_add_toNat hAdd1] at hLtNat
            have hfc' : (PortfolioHeader.read settled (AccountView.dataPtr (b.slotPtr 2))).capital = freeCap := by
              rw [hpP]
              exact hfc
            have hll' : (Leg.read settled (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).lockedMm = lockV := by
              rw [hpP]
              exact hll
            have hpp' : (Leg.read settled (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).posPnl = posPnl := by
              rw [hpP]
              exact hpp
            have hlm' : (Leg.read settled (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).cachedMm = legMm := by
              rw [hpP]
              exact hlm
            rw [hfc', hll', hpp', hlm']
            exact hLtNat
        · intro j hj
          dsimp only
          intro hOpen
          have hjU : j < UInt64.size := Nat.lt_trans hj (by decide)
          have hj8 : (UInt64.ofNat j).toNat < 8 := by
            rw [UInt64.toNat_ofNat_of_lt' hjU]
            exact hj
          rw [hpP] at hOpen ⊢
          rw [← hLegSettledEq (UInt64.ofNat j) hj8] at hOpen ⊢
          simp only [isOpenLeg, Bool.and_eq_true, bne_iff_ne, ne_eq] at hOpen
          rw [← hSlotEq]
          exact hFreshSnap (UInt64.ofNat j) hj8 hOpen.1 hOpen.2
      have hO1 : (Market.read clockPost mP).lastOracleSlot = (Market.read b.sPre mP).lastOracleSlot :=
        congrArg Market.lastOracleSlot c0.rm
      have hO2 : (Market.read clockPost mP).maxStaleness = (Market.read b.sPre mP).maxStaleness :=
        congrArg Market.maxStaleness c0.rm
      exact ⟨mR ▸ hmP' ▸ act0, by
        rw [mR, hmP', ← hSlotEq, ← hO1, ← hO2]
        exact hOraLe,
        hi, by
          rw [hLegI]
          simp only [isOpenLeg, Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨act, hSideNe⟩,
        hLegI ▸ hMktKey, hLegI ▸ (mR ▸ hmP' ▸ hMidEq), hLegI ▸ hRawPos, hLegI ▸ hOiPos, hOtherFresh, hSettledGate⟩
    have hFee {sM : SvmState} (kM : StepOK sL sM 64) (rt : RtMeta b.sPre sM)
        (run : K2 () sM = .ok () sPost) :
        LiqGateFacts b nd B slotIdx ∧
        ((∃ sM D M H L, LiqZeroCore b (mode == 1) sPost slotIdx sM D M H L) ∨
         ∃ fee dec bump sF sC D M H L, LiqFeeCore b (mode == 1) sPost slotIdx fee dec bump sF sC D M H L) := by
      subst hK2
      have c := c2.stackOnly f kM.2.1
      have act1 : L1.active ≠ 0 := fun e => act (i3 ▸ e)
      rcases ifRun run with ⟨hfPos, h⟩ | ⟨-, run⟩
      · have room := stepRoom kM roomL 1100
        have lockEq : L1.lockedMm = lockV := (congrArg Leg.lockedMm c1.rl).symm.trans hll
        have flLe : feeLock.toNat ≤ lockV.toNat := feeLock_le hAdd1 hfee
        rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        case' inl => peel_sp_rt_l h, room, rt, storeU64_sp, set_capital_rt
        all_goals
          obtain ⟨H2, c, e2⟩ : ∃ H2, Ctx b.sPre _ dP mP pP (legPtrAt pP slotIdx) D1 M1 H2 L1 ∧
            (H2.magic, H2.dex, H2.totalLockedMm, H2.totalMm, H2.totalIm) =
              (H1.magic, H1.dex, H1.totalLockedMm, H1.totalMm, H1.totalIm) := ⟨_, c, rfl⟩
          simp -zeta +zetaDelta only at h
          rcases ifRun h with ⟨-, h⟩ | ⟨-, h⟩
          case' inl =>
            peel_sp_rt_l h, room, rt, storeU64_sp, set_lockedMm_rt
            peel_sp_rt_l h, room, rt, kSubU64At_sp, sub_totalLockedMm_rt
          all_goals
            obtain ⟨H3, L3, c, e3, a3, l3⟩ : ∃ H3 L3, Ctx b.sPre _ dP mP pP (legPtrAt pP slotIdx) D1 M1 H3 L3 ∧
                (H3.magic, H3.dex) = (H1.magic, H1.dex) ∧ L3.active = L1.active ∧ LegMove H1 H3 L1 L3 := by
              obtain ⟨m2, d2, t2, mm2, im2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e2
              refine ⟨_, _, c, Prod.ext m2 d2, rfl, ?_, fun _ => by simp only [legVal, mm2],
                fun _ => by simp only [legVal, im2], ?_⟩
              · first
                  | exact fun _ => congrArg (· + legVal Leg.lockedMm L1) (congrArg UInt64.toNat t2)
                  | intro _
                    have ro' : feeLock.toNat ≤ H1.totalLockedMm.toNat := t2 ▸ ro
                    simp only [legVal, act1, ↓reduceIte]
                    show (H2.totalLockedMm - feeLock).toNat + L1.lockedMm.toNat =
                      H1.totalLockedMm.toNat + (lockV - feeLock).toNat
                    rw [t2, lockEq, u64_sub_toNat ro', u64_sub_toNat flLe]
                    omega
              · first
                  | exact id
                  | intro hf hOr
                    obtain ⟨z1, z2, z3⟩ := hf hOr
                    refine ⟨z1, z2, ?_⟩
                    have lv0 : lockV = 0 := lockEq.symm.trans z3
                    have fl0 : feeLock = 0 :=
                      UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero
                        (Nat.le_trans flLe (Nat.le_of_eq (congrArg UInt64.toNat lv0))))
                    show lockV - feeLock = 0
                    rw [lv0, fl0, UInt64.sub_zero]
            peel_sp_rt_l h, room, rt, kSubU64At_sp, sub_totalCapital_rt
            have capLe := ro
            peel_sp_rt_l h, room, rt, kSubU64At_sp, sub_vaultBalance_rt
            have vbLe := ro
            ctx_peel h
            obtain ⟨_, sC, hX, h⟩ := (bind_ok_iff ..).mp h
            have hSfZeroHere : shortfall = 0 := Classical.byContradiction fun hNz => by
              obtain ⟨z1, z2⟩ := hSfZero hNz
              have f0 : fee = 0 := by
                rw [← hfee, hfc.symm.trans z1, hll.symm.trans z2, UInt64.add_zero,
                  ite_eq_right (UInt64.not_lt.mpr UInt64.zero_le)]
              exact Nat.ne_of_gt (u64_pos_iff.mp hfPos) (congrArg UInt64.toNat f0)
            have hm1Eq : mode = 1 := hModeOrSf.resolve_right fun hPos =>
              Nat.ne_of_gt (u64_pos_iff.mp hPos) (congrArg UInt64.toNat hSfZeroHere)
            have hm1 : (mode == 1) = true := beq_iff_eq.mpr hm1Eq
            subst hH hL hdP hmP hpP
            refine ⟨hGateOf ⟨fun _ => hSfZeroHere, fun _ => hm1Eq⟩,
              .inr ⟨fee, _, _, _, sC, D1, M1, H3, L3, hi, u64_pos_iff.mp hfPos, hm1, rt, room, hX, c,
                dm, capLe, vbLe, e3.trans hp1, fun e => act1 (a3 ▸ e), legMove_trans bal l3, act0, live1, hOiSettle,
                fun roomC actC hStC =>
                  (hTail Ctx.init actC roomC hStC h).imp_right fun ⟨m1, _, rest⟩ => ⟨m1, shortfall, rest⟩⟩⟩
      have hT := hTail c act1 (stepRoom kM roomL 128) hM1 run
      have hModeIff : mode = 1 ↔ shortfall = 0 := by
        rcases hT with ⟨hm0, _⟩ | ⟨hm1, hSf0, _⟩
        · have hNe1 : mode ≠ 1 := fun e => Bool.noConfusion ((beq_iff_eq.mpr e).symm.trans hm0)
          have hSfPos : shortfall > 0 := hModeOrSf.resolve_left hNe1
          exact ⟨fun e => absurd e hNe1,
            fun e => absurd (congrArg UInt64.toNat e) (Nat.ne_of_gt (u64_pos_iff.mp hSfPos))⟩
        · exact ⟨fun _ => hSf0, fun _ => beq_iff_eq.mp hm1⟩
      subst hH hL hdP hmP hpP
      exact ⟨hGateOf hModeIff, .inl ⟨_, D1, M1, H1, L1, hi, c, dm, hp1, act1, bal, stepRoom kM roomL 700,
        act0 ▸ by decide, hOiSettle, hT.imp_right fun ⟨m1, _, rest⟩ => ⟨m1, shortfall, rest⟩⟩⟩
    rcases ifRun run with ⟨-, run⟩ | ⟨-, run⟩
    · svm_symexec run 4
      peel_step_rt_l remEff, s4, k4, k3, roomL, rt, run, (fun r h => (effQtyCeil_spec r h).2), effQtyCeil_rt
      peel_step_rt_l remCap, s5, k5, k4, roomL, rt, run, (fun r h => (legCloseCap_spec r h).2), legCloseCap_rt
      peel_step_rt_l remMm, s6, k6, k5, roomL, rt, run,
        (fun r h => (computeMarginWithAdlFloor_spec r h).2), computeMarginWithAdlFloor_rt
      svm_symexec run 2
      exact hFee (k6.mono (by decide)) rt run
    · exact hFee (k3.mono (by decide)) rt run
  svm_symexec +split run
  all_goals first
    | exact ⟨b, nd, d, m, p, B, slotIdx, hA _ run⟩
    | omega

/-! ### 3. Promise 11: `LiquidateRequiresUnderMarginAndFresh` (Op 12) -/

theorem liquidateRequiresUnderMarginAndFresh_proved : LiquidateRequiresUnderMarginAndFresh := by
  intro c pid ms sg ix S hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  rw [dispatch_op12_eq S hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, i, G, _⟩ := liq_body_core S.bounds hDisp
  match ms, S, hDisp, b, nd, B, G with
  | dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest, _, _, b, nd, B, G =>
    have hdEq : c.acctOrEmpty dex.key = d := accountEq b B.hd
    have hmEq : c.acctOrEmpty mkt.key = m := accountEq b B.hm
    have hpEq : c.acctOrEmpty pfl.key = p := accountEq b B.hp
    exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, i.toNat, rfl, B.modeLe,
      hdEq ▸ B.isD.2.2, hmEq ▸ B.isM.2.2, hpEq ▸ B.isP.2.2,
      hmEq ▸ B.mDex, hpEq ▸ B.pDex, hdEq ▸ B.dMint, hdEq ▸ B.dVault, B.neLiqVault,
      hmEq ▸ G.mActive, hmEq ▸ G.oracleFresh, G.hi,
      hpEq ▸ G.openLeg, hpEq ▸ G.legMkt, hpEq ▸ hmEq ▸ G.legMid,
      hpEq ▸ G.rawPos, hpEq ▸ hmEq ▸ G.oiPos,
      fun j hj hne hOpen => hpEq ▸ G.otherFresh j hj hne (hpEq ▸ hOpen), G.settledGate⟩
  | [], _, _, b, _, _, _ | [_], _, _, b, _, _, _ | [_, _], _, _, b, _, _, _
  | [_, _, _], _, _, b, _, _, _ | [_, _, _, _], _, _, b, _, _, _
  | [_, _, _, _, _], _, _, b, _, _, _ | [_, _, _, _, _, _], _, _, b, _, _, _ =>
    have := b.hLen
    simp only [List.length_cons, List.length_nil] at this
    omega

/-! ### 4. Shared Commit Extraction for Promises 12 & 13 -/

private theorem dexBucketsConserved_iff (d : Dex) :
    dexBucketsConserved d ↔ DexBucketsConserved d := Iff.rfl

private theorem dexTrace_buffer_eq {D D' : Dex} (h : DexTrace (fun k => k = .pnl ∨ k = .loser) D D') :
    D'.totalBuffer = D.totalBuffer := by
  induction h with
  | refl => rfl
  | snoc _ s ih =>
    obtain ⟨_, rfl | rfl, hst⟩ := s
    all_goals cases hst
    all_goals exact ih

private theorem dm_kept_fields {ok : DexOp → Prop} {bad buf : Bool} {D D' : Dex} {M M' : Market}
    (dm : DM ok bad buf D D' M M') :
    M'.magic = M.magic ∧ M'.dex = M.dex ∧
    M'.markPrice = M.markPrice ∧ M'.lastOracleSlot = M.lastOracleSlot ∧
    M'.kLong = M.kLong ∧ M'.kShort = M.kShort ∧
    (bad = true → M'.cumBadDebtPaid = M.cumBadDebtPaid) ∧
    (buf = true → M'.buffer = M.buffer) := by
  obtain ⟨hMag, hDex, _, hKept⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using dm.mkt
  obtain ⟨hOra, hBad, hBuf⟩ : _ ∧ _ ∧ _ := by simpa only [keptOf, Prod.mk.injEq] using hKept
  obtain ⟨hP, hS, hKL, hKS⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa only [oracleF, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] using hOra
  refine ⟨hMag, hDex, hP, hS, hKL, hKS, ?_, ?_⟩
  · intro hb
    subst hb
    simpa using hBad
  · intro hb
    subst hb
    simpa using hBuf

private abbrev LiqCommitOut (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (sPost : SvmState)
    (b : TxSlotBundle c ms sg ix pid 7) (nd : ∀ i, b.nonDup i = true)
    (d m p : ChainAcct) (_B : LiqBase c ms sg ix pid b nd d m p) : Prop :=
  ∃ (d' m' p' : ChainAcct) (fee : UInt64),
    (commitTx c ms sg sPost).accts (b.key 0) = some d' ∧
    (commitTx c ms sg sPost).accts (b.key 1) = some m' ∧
    (commitTx c ms sg sPost).accts (b.key 2) = some p' ∧
    (dexOf d').magic = MAGIC_DEX ∧
    (dexOf d').quoteMint = (dexOf d).quoteMint ∧
    (dexOf d').vaultPda = (dexOf d).vaultPda ∧
    fee.toNat ≤ (dexOf d).vaultBalance.toNat ∧
    (dexOf d').vaultBalance = (dexOf d).vaultBalance - fee ∧
    (byteArrayRead ix 1 = 0 → fee = 0) ∧
    (dexBucketsConserved (dexOf d) → dexBucketsConserved (dexOf d')) ∧
    (mktOf m').magic = MAGIC_MARKET ∧
    (mktOf m').dex = (mktOf m).dex ∧
    ((mktOf m').status = STATUS_ACTIVE ∨ (mktOf m').status = STATUS_WINDDOWN) ∧
    (mktOf m').markPrice = (mktOf m).markPrice ∧
    (mktOf m').lastOracleSlot = (mktOf m).lastOracleSlot ∧
    (mktOf m').kLong = (mktOf m).kLong ∧
    (mktOf m').kShort = (mktOf m).kShort ∧
    (pflOf p').magic = MAGIC_PORTFOLIO ∧
    (pflOf p').dex = b.key 0 ∧
    (byteArrayRead ix 1 = 1 →
      ∃ (b9 : TxSlotBundle c ms sg ix pid 9) (lp0 lp' : ChainAcct),
        metaIsWritable ms (b9.key 7) = true ∧ b9.key 7 ≠ b.key 2 ∧
        c.accts (b9.key 7) = some lp0 ∧ IsPflAcct pid lp0 ∧
        (pflOf lp0).dex = b.key 0 ∧ (pflOf lp0).owner = b9.key 8 ∧ b9.key 8 ∈ sg ∧
        (commitTx c ms sg sPost).accts (b9.key 7) = some lp' ∧
        ((mktOf m').status = STATUS_ACTIVE ∨ (mktOf m').status = STATUS_WINDDOWN) ∧
        (mktOf m').buffer = (mktOf m).buffer ∧
        (mktOf m').cumBadDebtPaid = (mktOf m).cumBadDebtPaid ∧
        (dexOf d').totalBuffer = (dexOf d).totalBuffer ∧
        (dexOf d').totalRewards = (dexOf d).totalRewards) ∧
    (∀ k a, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
      c.accts k = some a →
      ∃ a', (commitTx c ms sg sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
    (∀ k, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
      c.accts k = none →
      ∀ a', (commitTx c ms sg sPost).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
    (b.key 6 = splTokenProgId →
      (0 < fee →
        (∃ v', (commitTx c ms sg sPost).accts (b.key 5) = some v' ∧
          fee.toNat ≤ (c.acctOrEmpty (b.key 5)).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty (b.key 5)).splAmount - fee) ∧
        (∃ lt', (commitTx c ms sg sPost).accts (b.key 3) = some lt' ∧
          (c.acctOrEmpty (b.key 3)).splAmount.toNat + fee.toNat < 2 ^ 64 ∧
          lt'.splAmount = (c.acctOrEmpty (b.key 3)).splAmount + fee)) ∧
      (∀ k a, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
        c.accts k = some a → (commitTx c ms sg sPost).accts k = some a)) ∧
    (mktOf m').buffer.toNat ≤ (mktOf m).buffer.toNat ∧
    (mktOf m').cumBadDebtPaid = (mktOf m).cumBadDebtPaid + ((mktOf m).buffer - (mktOf m').buffer) ∧
    (mktOf m').bufferAuth = (mktOf m).bufferAuth ∧
    (mktOf m').insurance.toNat + (mktOf m').insFronted.toNat =
      (mktOf m).insurance.toNat + (mktOf m).insFronted.toNat ∧
    (((mktOf m).insurance.toNat ≤ (mktOf m').insurance.toNat ∧
        (mktOf m').insFronted.toNat ≤ (mktOf m).insFronted.toNat) ∨
      (mktOf m').insFronted.toNat * BPS_DEN.toNat ≤
        ((mktOf m').insurance.toNat + (mktOf m').insFronted.toNat) * (mktOf m).maxFrontBps.toNat) ∧
    (mktOf m').maxFrontBps = (mktOf m).maxFrontBps ∧
    (mktOf m').insuranceAuth = (mktOf m).insuranceAuth ∧
    (dexSolvent (dexOf d) → dexSolvent (dexOf d')) ∧
    (((mktOf m).adlLong ≤ ADL_ONE ∧ (mktOf m).adlShort ≤ ADL_ONE) →
      (mktOf m').adlLong ≤ ADL_ONE ∧ (mktOf m').adlShort ≤ ADL_ONE) ∧
    (byteArrayRead ix 1 = 1 → oiAdlFields (mktOf m') = oiAdlFields (mktOf m)) ∧
    (byteArrayRead ix 1 = 0 → Mode0AdlPost (mktOf m) (mktOf m'))

private theorem liq_commit_m0 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost sM sK : SvmState}
    {b : TxSlotBundle c ms sg ix pid 7} {nd : ∀ i, b.nonDup i = true}
    {d m p : ChainAcct} (B : LiqBase c ms sg ix pid b nd d m p)
    (hLive : VaultLive c ms) {i : UInt64} (hMAct : (mktOf m).status = STATUS_ACTIVE)
    (hM1 : (byteArrayRead ix 1 == 1) = false)
    {D0 : Dex} {M0 M1 : Market} {H0 H1 : PortfolioHeader} {L0 L1 : Leg}
    (R : LiqZeroCore b false sPost i sM D0 M0 H0 L0)
    (cK : Ctx b.sPre sK (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D0 M1 H1 L1)
    (dmK : DM (fun k => k = .pnl ∨ k = .loser ∨ k = .badDebt) false false D0 D0 M0 M1)
    (hpK : (H1.magic, H1.dex) = (H0.magic, H0.dex))
    (hFree : freeLegIfEmpty (b.dataPtr 2) i sK = .ok () sPost)
    (hAdlPost : Mode0AdlPost M0 (Market.read sPost (b.dataPtr 1))) :
    LiqCommitOut c ms sg ix pid sPost b nd d m p B := by
  have fd := acctFit b B.hd B.isD.2.1
  have fm := acctFit b B.hm B.isM.2.1
  have fp := acctFit b B.hp B.isP.2.1
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b B.hd ▸ Dex.readBytes_eq_read_pre b (nd 0) fd
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b B.hm ▸ Market.readBytes_eq_read_pre b (nd 1) fm
  have pR : pflOf p = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
    accountEq b B.hp ▸ PortfolioHeader.readBytes_eq_read_pre b (nd 2) (Nat.le_trans (by decide) fp)
  let cPost := commitTx c ms sg sPost
  have hNe1 : byteArrayRead ix 1 ≠ 1 := fun e => Bool.noConfusion ((beq_iff_eq.mpr e).symm.trans hM1)
  have hFrK : MemStackOr b.sPre sK (b.inDirtyDataSlots [0, 1, 2]) :=
    cK.w.weaken fun _ hx => B.dirty R.leg (.inl hx)
  have hFreeSp := freeLegIfEmpty_spec B.pf i R.leg sK sPost hFree
  have hFreeFr : MemStackOr sK sPost (b.inDirtyDataSlots [0, 1, 2]) := fun x hx =>
    hFreeSp.1 x fun hw => hx (hw.imp_right fun ⟨f, hf, hIn⟩ => by
      simp only [List.mem_singleton] at hf
      subst hf
      exact B.dirty R.leg (.inr (by simpa [inFieldSpan] using hIn)))
  have hFrPost : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) :=
    hFrK.trans_same hFreeFr
  have rb (j : Fin 7) (hj : j.val ≤ 2) {a : ChainAcct} (ha : c.accts (b.key j) = some a) :
      TxCommitFrame.SlotReadback b sPost j :=
    (TxCommitFrame.readback_of_header ⟨nd j, B.wr j hj⟩ (accountEq b ha ▸ hLive.1 _ (B.wr j hj) _ ha)
      (b.hdr_unchanged_of_inDirtyDataSlots hFrPost (nd j))).1
  have rb0 := rb 0 (by decide) B.hd
  have rb1 := rb 1 (by decide) B.hm
  have rb2 := rb 2 (by decide) B.hp
  have dPost : dexOf (cPost.acctOrEmpty (b.key 0)) = D0 :=
    (rb0.readStruct (svm_codec Dex) fd).trans (hFreeSp.2.2.2.2.2.1.trans cK.rd)
  have mPost : mktOf (cPost.acctOrEmpty (b.key 1)) = M1 :=
    (rb1.readStruct (svm_codec Market) fm).trans (hFreeSp.2.2.2.2.2.2.trans cK.rm)
  have pPost : pflOf (cPost.acctOrEmpty (b.key 2)) = H1 :=
    (rb2.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) fp)).trans
      (hFreeSp.2.2.2.2.1.trans cK.rh)
  have dmAll : DM (fun k => k = .pnl ∨ k = .loser ∨ (false = false ∧ k = .badDebt)) false false
      (Dex.read b.sPre (b.dataPtr 0)) D0 (Market.read b.sPre (b.dataPtr 1)) M1 :=
    R.dm.trans (dmK.mono fun _ hk =>
      hk.elim Or.inl (·.elim (fun e => Or.inr (Or.inl e)) fun h => Or.inr (Or.inr ⟨rfl, h⟩)))
  have hDK := dmAll.dex
  simp only [Prod.mk.injEq] at hDK
  obtain ⟨hDMag, hDMint, hDPda, hDVb⟩ := hDK
  have hMK := dm_kept_fields dmAll
  have hMSt : M1.status = STATUS_ACTIVE ∨ M1.status = STATUS_WINDDOWN :=
    (dmAll.bufRel R.livePre).mono.elim
      (Or.imp (fun h => h.trans (mR ▸ hMAct)) (·.2))
      (fun ⟨_, hr⟩ => absurd (dmAll.ins.st.mp hr) R.livePre)
  have hM1NotRes : M1.status ≠ STATUS_RESOLVED := hMSt.elim (· ▸ by decide) (· ▸ by decide)
  have hBufL := (dmAll.bufRel R.livePre).live hM1NotRes
  have hInsL := dmAll.ins.live R.livePre
  have hInsK := dmAll.ins.keys
  simp only [Prod.mk.injEq] at hInsK
  have hNoLiqFee : ∀ k : DexOp, (k = .pnl ∨ k = .loser ∨ (false = false ∧ k = .badDebt)) → k ≠ .liqFee := by
    intro k hk
    rcases hk with rfl | rfl | ⟨_, rfl⟩
    all_goals decide
  have hSol : dexSolvent (dexOf d) → dexSolvent (dexOf (cPost.acctOrEmpty (b.key 0))) := fun h0 =>
    dPost ▸ dm_solvent hNoLiqFee dmAll (dR ▸ h0)
  have hMPostEq : Market.read sPost (b.dataPtr 1) = M1 := hFreeSp.2.2.2.2.2.2.trans cK.rm
  have hMode0 : Mode0AdlPost (mktOf m) (mktOf (cPost.acctOrEmpty (b.key 1))) := by
    have hOi0 := R.oiAdl
    rw [← mR] at hOi0
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
      simpa only [oiAdlFields, Prod.mk.injEq] using hOi0
    rw [mPost, ← hMPostEq]
    unfold Mode0AdlPost at hAdlPost ⊢
    rw [← e1, ← e2, ← e5, ← e6]
    exact hAdlPost
  have hPK : H1.magic = (pflOf p).magic ∧ H1.dex = (pflOf p).dex := by
    have h := hpK.trans R.pfl
    simp only [Prod.mk.injEq] at h
    exact ⟨pR ▸ h.1, pR ▸ h.2⟩
  have hOth : ∀ k, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
      (∀ a, c.accts k = some a → cPost.accts k = some a) ∧
      (c.accts k = none → ∀ a', cPost.accts k = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0) := fun k hk =>
    others hLive.1 (by decide) (slots_of_data hFrPost) fun j hj e =>
      hk (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h0 | h1 | h2
        · exact .inl (e.trans (congrArg b.key (Fin.ext h0)))
        · exact .inr (.inl (e.trans (congrArg b.key (Fin.ext h1))))
        · exact .inr (.inr (.inl (e.trans (congrArg b.key (Fin.ext h2))))))
  exact ⟨cPost.acctOrEmpty (b.key 0), cPost.acctOrEmpty (b.key 1),
    cPost.acctOrEmpty (b.key 2), 0, rb0.lookup, rb1.lookup, rb2.lookup,
    dPost ▸ hDMag.trans (dR ▸ B.isD.2.2), dPost ▸ hDMint.trans (congrArg Dex.quoteMint dR.symm),
    dPost ▸ hDPda.trans (congrArg Dex.vaultPda dR.symm), Nat.zero_le _,
    by rw [dPost, hDVb, ← dR, UInt64.sub_zero], fun _ => rfl,
    fun hc => dPost ▸ dmAll.buckets (dR ▸ hc),
    mPost ▸ hMK.1.trans (mR ▸ B.isM.2.2), mPost ▸ hMK.2.1.trans (congrArg Market.dex mR.symm),
    mPost ▸ hMSt,
    mPost ▸ hMK.2.2.1.trans (congrArg Market.markPrice mR.symm),
    mPost ▸ hMK.2.2.2.1.trans (congrArg Market.lastOracleSlot mR.symm),
    mPost ▸ hMK.2.2.2.2.1.trans (congrArg Market.kLong mR.symm),
    mPost ▸ hMK.2.2.2.2.2.1.trans (congrArg Market.kShort mR.symm),
    pPost ▸ hPK.1.trans B.isP.2.2, pPost ▸ hPK.2.trans B.pDex,
    fun h1 => absurd h1 hNe1,
    fun k a hk ha => ⟨a, (hOth k hk).1 a ha, rfl, rfl⟩,
    fun k hk hNone a' ha' => (hOth k hk).2 hNone a' ha',
    fun _ => ⟨fun h0 => absurd h0 (by decide), fun k a hk ha => (hOth k hk).1 a ha⟩,
    mPost ▸ mR.symm ▸ hBufL.1, mPost ▸ mR.symm ▸ hBufL.2,
    mPost ▸ mR.symm ▸ (dmAll.bufRel R.livePre).auth,
    mPost ▸ mR.symm ▸ hInsL.1, mPost ▸ mR.symm ▸ hInsL.2,
    mPost ▸ mR.symm ▸ hInsK.1, mPost ▸ mR.symm ▸ hInsK.2,
    hSol, hMode0.1, fun h1 => absurd h1 hNe1, fun _ => hMode0⟩

private theorem liq_m1_zero_takeover {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost sM : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    {b : TxSlotBundle c ms sg ix pid 7} {nd : ∀ i, b.nonDup i = true}
    {d m p : ChainAcct} (B : LiqBase c ms sg ix pid b nd d m p)
    {i : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (R : LiqZeroCore b true sPost i sM D M H L)
    {shortfall mid cur raw fc : UInt64} {side : UInt8}
    (tk : liqTakeoverProg b shortfall mid cur raw fc i side sM = .ok () sPost) :
    ∃ (b9 : TxSlotBundle c ms sg ix pid 9) (l : ChainAcct),
      LiqTaken c ms sg ix pid b b9 l sM sPost := by
  have pre : MemStackOr b.sPre sM (b.inDirtyDataSlots [0, 1, 2]) :=
    R.ctx.w.weaken fun _ hx => B.dirty R.leg (.inl hx)
  have hStill : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → sM.mem x = b.sPre.mem x :=
    fun x hx hn => slots_of_data pre x hx fun ⟨j, hj, a, e⟩ => hn ⟨j, List.mem_append_left [5, 3] hj, a, e⟩
  have hHdr0 : AccMemUnchanged b.sPre sM (b.slotPtr 0) 88 :=
    b.hdr_unchanged_of_inDirtyDataSlots pre (i := ⟨0, by decide⟩) (nd ⟨0, by decide⟩)
  have hHdr2 : AccMemUnchanged b.sPre sM (b.slotPtr 2) 88 :=
    b.hdr_unchanged_of_inDirtyDataSlots pre (i := ⟨2, by decide⟩) (nd ⟨2, by decide⟩)
  have hActM : (Leg.read sM (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := R.ctx.rl ▸ R.active
  exact (liq_takeover_pid S.bounds b nd B R.leg hHdr0 hHdr2 hStill
    hActM (R.room.mono (by omega)) tk).2

private theorem liq_commit_m1_zero {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost sM : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms)
    {b : TxSlotBundle c ms sg ix pid 7} {nd : ∀ i, b.nonDup i = true}
    {d m p : ChainAcct} (B : LiqBase c ms sg ix pid b nd d m p)
    {i : UInt64} (hMAct : (mktOf m).status = STATUS_ACTIVE)
    (hM1 : (byteArrayRead ix 1 == 1) = true)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (R : LiqZeroCore b true sPost i sM D M H L)
    {shortfall mid cur raw fc : UInt64} {side : UInt8}
    (tk : liqTakeoverProg b shortfall mid cur raw fc i side sM = .ok () sPost) :
    LiqCommitOut c ms sg ix pid sPost b nd d m p B := by
  have fd := acctFit b B.hd B.isD.2.1
  have fm := acctFit b B.hm B.isM.2.1
  have fp := acctFit b B.hp B.isP.2.1
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) := by
    have hEq := accountEq b B.hd
    have hPre := Dex.readBytes_eq_read_pre b (nd 0) fd
    rw [hEq] at hPre
    exact hPre
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) := by
    have hEq := accountEq b B.hm
    have hPre := Market.readBytes_eq_read_pre b (nd 1) fm
    rw [hEq] at hPre
    exact hPre
  have pR : pflOf p = PortfolioHeader.read b.sPre (b.dataPtr 2) := by
    have hEq := accountEq b B.hp
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd 2) (Nat.le_trans (by decide) fp)
    rw [hEq] at hPre
    exact hPre
  let cPost := commitTx c ms sg sPost
  have hm1Eq : byteArrayRead ix 1 = 1 := beq_iff_eq.mp hM1
  obtain ⟨b9, l, T⟩ := liq_m1_zero_takeover S B R tk
  have pre : MemStackOr b.sPre sM (b.inDirtyDataSlots [0, 1, 2]) :=
    R.ctx.w.weaken fun _ hx => B.dirty R.leg (.inl hx)
  have up := @dirty_up_pid _ _ _ _ _ _ b b9 (by decide) (fun j h => T.nd j (.inl h))
  have pre9 : MemStackOr b9.sPre sM (b9.inDirtyDataSlots [0, 1, 2]) := pre.weaken fun _ => up.2
  have hDropHead : (ms.drop 7).head?.map TxAccMeta.key = some (b9.key 7) := by
    have h7 : 7 < ms.length := Nat.lt_of_lt_of_le (by decide) b9.hLen
    rw [List.head?_drop, List.getElem?_eq_getElem h7]
    rfl
  have wr9 (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : metaIsWritable ms (b9.key j) = true :=
    hj.elim (fun h => B.wr ⟨j.val, by omega⟩ h) (· ▸ T.writable)
  have nd9 (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : b9.nonDup j = true :=
    T.nd j (hj.imp_left fun h => by omega)
  have rb (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) {a : ChainAcct} (ha : c.accts (b9.key j) = some a) :
      TxCommitFrame.SlotReadback b9 sPost j :=
    (TxCommitFrame.readback_of_header ⟨nd9 j hj, wr9 j hj⟩ (accountEq b9 ha ▸ hLive.1 _ (wr9 j hj) _ ha)
      fun x hx => (hdr_clean pre9 (nd9 j hj) x hx).trans (hdr_clean T.frame (nd9 j hj) x hx)).1
  have rb0 := rb 0 (.inl (by decide)) B.hd
  have rb1 := rb 1 (.inl (by decide)) B.hm
  have rb2 := rb 2 (.inl (by decide)) B.hp
  have rb7 := rb 7 (.inr rfl) T.acct
  have dPost : dexOf (cPost.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
    rb0.readStruct (svm_codec Dex) fd
  have mPost : mktOf (cPost.acctOrEmpty (b.key 1)) = Market.read sPost (b.dataPtr 1) :=
    rb1.readStruct (svm_codec Market) fm
  have pPost : pflOf (cPost.acctOrEmpty (b.key 2)) = PortfolioHeader.read sPost (b.dataPtr 2) :=
    rb2.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) fp)
  have dmPre : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read b.sPre (b.dataPtr 0)) D
      (Market.read b.sPre (b.dataPtr 1)) M := R.dm.mono fun _ hk =>
    hk.elim Or.inl (·.elim (fun e => Or.inr e) fun ⟨hf, _⟩ => absurd hf (by decide))
  have dmPost : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read sM (b.dataPtr 0))
      (Dex.read sPost (b.dataPtr 0)) (Market.read sM (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
    ⟨T.tr.dm.dex, T.tr.dm.buckets, T.tr.dm.mktInv, T.tr.dm.mkt, T.tr.dm.ins, T.tr.dm.bufRel,
      dexTrace_noFee_of_rewardsEq T.tr.dm.dexStep T.rewardsEq⟩
  have hDK1 := dmPre.dex
  have hDK2 := dmPost.dex
  simp only [Prod.mk.injEq] at hDK1 hDK2
  obtain ⟨hDMag1, hDMint1, hDPda1, hDVb1⟩ := hDK1
  obtain ⟨hDMag2, hDMint2, hDPda2, hDVb2⟩ := hDK2
  have hD_sM : Dex.read sM (b.dataPtr 0) = D := R.ctx.rd
  have hM_sM : Market.read sM (b.dataPtr 1) = M := R.ctx.rm
  have hMK1 := dm_kept_fields dmPre
  have hMK2 := dm_kept_fields dmPost
  have hStM : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN :=
    (dmPre.bufRel R.livePre).mono.elim
      (Or.imp (fun h => h.trans (mR ▸ hMAct)) (·.2))
      (fun ⟨_, hr⟩ => absurd (dmPre.ins.st.mp hr) R.livePre)
  have hLiveM : (Market.read sM (b.dataPtr 1)).status ≠ STATUS_RESOLVED :=
    hM_sM.symm ▸ hStM.elim (· ▸ by decide) (· ▸ by decide)
  have hMSt' : (Market.read sPost (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sPost (b.dataPtr 1)).status = STATUS_WINDDOWN := by
    rcases (dmPost.bufRel hLiveM).mono with hMo | ⟨_, hr⟩
    · rcases hMo with hEq | ⟨_, hWd⟩
      · exact hEq.symm ▸ (hM_sM.symm ▸ hStM)
      · exact .inr hWd
    · exact absurd (dmPost.ins.st.mp hr) hLiveM
  have hPK : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = (pflOf p).magic ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).dex = (pflOf p).dex := by
    have hP2 := (T.tr.pp true).id.trans (R.ctx.rh ▸ R.pfl)
    simp only [Prod.mk.injEq] at hP2
    exact ⟨pR ▸ hP2.1, pR ▸ hP2.2⟩
  have hBuck : dexBucketsConserved (dexOf d) → dexBucketsConserved (dexOf (cPost.acctOrEmpty (b.key 0))) :=
    fun h0 => dPost ▸ dmPost.buckets (hD_sM.symm ▸ dmPre.buckets (dR ▸ h0))
  have hDmAll : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read b.sPre (b.dataPtr 0))
      (Dex.read sPost (b.dataPtr 0)) (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
    (hD_sM ▸ hM_sM ▸ dmPre).trans dmPost
  have hMNotRes' : (Market.read sPost (b.dataPtr 1)).status ≠ STATUS_RESOLVED :=
    hMSt'.elim (· ▸ by decide) (· ▸ by decide)
  have hBufL := (hDmAll.bufRel R.livePre).live hMNotRes'
  have hInsL := hDmAll.ins.live R.livePre
  have hInsK := hDmAll.ins.keys
  simp only [Prod.mk.injEq] at hInsK
  have hNoLiqFee : ∀ k : DexOp, (k = .pnl ∨ k = .loser) → k ≠ .liqFee := fun k hk => by
    rcases hk with rfl | rfl
    all_goals decide
  have hSol : dexSolvent (dexOf d) → dexSolvent (dexOf (cPost.acctOrEmpty (b.key 0))) := fun h0 =>
    dPost ▸ dm_solvent hNoLiqFee hDmAll (dR ▸ h0)
  have hOiEq : oiAdlFields (mktOf (cPost.acctOrEmpty (b.key 1))) = oiAdlFields (mktOf m) := by
    rw [mPost, mR]
    exact T.oiAdl.trans ((congrArg oiAdlFields hM_sM).trans R.oiAdl)
  have hAdlCap : ((mktOf m).adlLong ≤ ADL_ONE ∧ (mktOf m).adlShort ≤ ADL_ONE) →
      (mktOf (cPost.acctOrEmpty (b.key 1))).adlLong ≤ ADL_ONE ∧
      (mktOf (cPost.acctOrEmpty (b.key 1))).adlShort ≤ ADL_ONE := by
    obtain ⟨_, _, _, _, eL, eS⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
      simpa only [oiAdlFields, Prod.mk.injEq] using hOiEq
    rw [eL, eS]
    exact id
  have hBufD : (Dex.read sPost (b.dataPtr 0)).totalBuffer = (Dex.read b.sPre (b.dataPtr 0)).totalBuffer :=
    (dexTrace_buffer_eq dmPost.dexStep).trans
      ((congrArg Dex.totalBuffer hD_sM).trans (dexTrace_buffer_eq dmPre.dexStep))
  have hRewD : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read b.sPre (b.dataPtr 0)).totalRewards :=
    (dexTrace_rewards_eq dmPost.dexStep).trans
      ((congrArg Dex.totalRewards hD_sM).trans (dexTrace_rewards_eq dmPre.dexStep))
  have hOth : ∀ k, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
      (∀ a, c.accts k = some a → cPost.accts k = some a) ∧
      (c.accts k = none → ∀ a', cPost.accts k = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0) := fun k hk =>
    others hLive.1 (by decide)
      (fun x hx hn => (slots_of_data T.frame x hx hn).trans
        (slots_of_data pre9 x hx fun ⟨j, hj, a, e⟩ => hn ⟨j, List.mem_append_left [7] hj, a, e⟩))
      fun j hj e =>
      hk (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h0 | h1 | h2 | h7
        · exact .inl (e.trans (congrArg b9.key (Fin.ext h0 : j = 0)))
        · exact .inr (.inl (e.trans (congrArg b9.key (Fin.ext h1 : j = 1))))
        · exact .inr (.inr (.inl (e.trans (congrArg b9.key (Fin.ext h2 : j = 2)))))
        · exact .inr (.inr (.inr ⟨hm1Eq, .inr (.inr (hDropHead.trans
            (congrArg some (e.trans (congrArg b9.key (Fin.ext h7 : j = 7))).symm)))⟩)))
  exact ⟨cPost.acctOrEmpty (b.key 0), cPost.acctOrEmpty (b.key 1),
    cPost.acctOrEmpty (b.key 2), 0, rb0.lookup, rb1.lookup, rb2.lookup,
    dPost ▸ hDMag2.trans ((congrArg Dex.magic hD_sM).trans (hDMag1.trans (dR ▸ B.isD.2.2))),
    dPost ▸ hDMint2.trans ((congrArg Dex.quoteMint hD_sM).trans (hDMint1.trans (congrArg Dex.quoteMint dR.symm))),
    dPost ▸ hDPda2.trans ((congrArg Dex.vaultPda hD_sM).trans (hDPda1.trans (congrArg Dex.vaultPda dR.symm))),
    Nat.zero_le _,
    by rw [dPost, hDVb2, hD_sM, hDVb1, ← dR, UInt64.sub_zero],
    fun h0 => absurd (h0.symm.trans hm1Eq) (by decide), hBuck,
    mPost ▸ hMK2.1.trans ((congrArg Market.magic hM_sM).trans (hMK1.1.trans (mR ▸ B.isM.2.2))),
    mPost ▸ hMK2.2.1.trans ((congrArg Market.dex hM_sM).trans (hMK1.2.1.trans (congrArg Market.dex mR.symm))),
    mPost ▸ hMSt',
    mPost ▸ hMK2.2.2.1.trans ((congrArg Market.markPrice hM_sM).trans
      (hMK1.2.2.1.trans (congrArg Market.markPrice mR.symm))),
    mPost ▸ hMK2.2.2.2.1.trans ((congrArg Market.lastOracleSlot hM_sM).trans
      (hMK1.2.2.2.1.trans (congrArg Market.lastOracleSlot mR.symm))),
    mPost ▸ hMK2.2.2.2.2.1.trans ((congrArg Market.kLong hM_sM).trans
      (hMK1.2.2.2.2.1.trans (congrArg Market.kLong mR.symm))),
    mPost ▸ hMK2.2.2.2.2.2.1.trans ((congrArg Market.kShort hM_sM).trans
      (hMK1.2.2.2.2.2.1.trans (congrArg Market.kShort mR.symm))),
    pPost ▸ hPK.1.trans B.isP.2.2, pPost ▸ hPK.2.trans B.pDex,
    fun _ => ⟨b9, l, cPost.acctOrEmpty (b9.key 7), T.writable, T.neVictim, T.acct, T.isPfl,
      T.lDex, T.owner8.1, T.owner8.2, rb7.lookup, mPost ▸ hMSt',
      mPost ▸ (hMK2.2.2.2.2.2.2.2 rfl).trans ((congrArg Market.buffer hM_sM).trans
        ((hMK1.2.2.2.2.2.2.2 rfl).trans (congrArg Market.buffer mR.symm))),
      mPost ▸ (hMK2.2.2.2.2.2.2.1 rfl).trans ((congrArg Market.cumBadDebtPaid hM_sM).trans
        ((hMK1.2.2.2.2.2.2.1 rfl).trans (congrArg Market.cumBadDebtPaid mR.symm))),
      dPost ▸ hBufD.trans (congrArg Dex.totalBuffer dR.symm),
      dPost ▸ hRewD.trans (congrArg Dex.totalRewards dR.symm)⟩,
    fun k a hk ha => ⟨a, (hOth k hk).1 a ha, rfl, rfl⟩,
    fun k hk hNone a' ha' => (hOth k hk).2 hNone a' ha',
    fun _ => ⟨fun h0 => absurd h0 (by decide), fun k a hk ha => (hOth k hk).1 a ha⟩,
    mPost ▸ mR.symm ▸ hBufL.1, mPost ▸ mR.symm ▸ hBufL.2,
    mPost ▸ mR.symm ▸ (hDmAll.bufRel R.livePre).auth,
    mPost ▸ mR.symm ▸ hInsL.1, mPost ▸ mR.symm ▸ hInsL.2,
    mPost ▸ mR.symm ▸ hInsK.1, mPost ▸ mR.symm ▸ hInsK.2,
    hSol, hAdlCap, fun _ => hOiEq, fun h0 => absurd (h0.symm.trans hm1Eq) (by decide)⟩

private theorem liq_commit_m1_fee {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost sF sC : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    {b : TxSlotBundle c ms sg ix pid 7} {nd : ∀ i, b.nonDup i = true}
    {d m p : ChainAcct} (B : LiqBase c ms sg ix pid b nd d m p)
    {i fee : UInt64} {dec bump : UInt8}
    (hM1 : (byteArrayRead ix 1 == 1) = true)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (R : LiqFeeCore b true sPost i fee dec bump sF sC D M H L) :
    LiqCommitOut c ms sg ix pid sPost b nd d m p B := by
  have hPol : CpiPolicyAgave pid defaultCpiHandler := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  have fd := acctFit b B.hd B.isD.2.1
  have fm := acctFit b B.hm B.isM.2.1
  have fp := acctFit b B.hp B.isP.2.1
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) := by
    have hEq := accountEq b B.hd
    have hPre := Dex.readBytes_eq_read_pre b (nd 0) fd
    rw [hEq] at hPre
    exact hPre
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) := by
    have hEq := accountEq b B.hm
    have hPre := Market.readBytes_eq_read_pre b (nd 1) fm
    rw [hEq] at hPre
    exact hPre
  have pR : pflOf p = PortfolioHeader.read b.sPre (b.dataPtr 2) := by
    have hEq := accountEq b B.hp
    have hPre := PortfolioHeader.readBytes_eq_read_pre b (nd 2) (Nat.le_trans (by decide) fp)
    rw [hEq] at hPre
    exact hPre
  let cPost := commitTx c ms sg sPost
  have hm1Eq : byteArrayRead ix 1 = 1 := beq_iff_eq.mp hM1
  have pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]) :=
    R.ctx.w.weaken fun _ hx => B.dirty R.leg (.inl hx)
  have signer : VaultSigner defaultCpiHandler pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF :=
    ⟨hPol, R.rt.1, R.rt.2.1.trans (serializeTx_resets_runtime c ms sg ix pid).2.2.2.2,
      R.rt.2.2.1, R.rt.2.2.2, R.room.mono (by decide)⟩
  obtain ⟨hFr, spC⟩ := xfer_frame_pid hNe22 b (Nat.le_refl 7) (fun j _ => nd j) B.tokProg pre signer R.xfer
  have roomC : StackRoom sC 608 := by
    have ⟨_, _⟩ := R.room
    have h448 : (448 : UInt64).toNat = 448 := rfl
    have le : (448 : UInt64).toNat ≤ sF.stackSp.toNat := by omega
    have e : sC.stackSp.toNat = sF.stackSp.toNat - 448 := by rw [spC, u64_sub_toNat le, h448]
    exact ⟨by omega, by omega⟩
  have agr (j : Fin 7) (clean : j.val ∉ [5, 3]) {sz : UInt64} {a : ChainAcct}
      (ha : c.accts (b.key j) = some a) (es : a.data.size = sz.toNat) : AccMemUnchanged sF sC (b.dataPtr j.val) sz :=
    clean_of_slots hFr (FrameAuto.slot_data_span (nd j) (Nat.le_add_right_of_le (acctFit b ha es))) (nd j) clean
  have lC : Leg.read sC (legPtrAt (b.dataPtr 2) i) = Leg.read sF (legPtrAt (b.dataPtr 2) i) :=
    Leg.read_eq_of_mem_agree (B.pf.leg R.leg).vl fun x hx => agr 2 (by decide) B.hp B.isP.2.1 x
      (Specs.legLayout.elemSpan_sub_totalSpan B.pf.vp R.leg ((legLayout_ptr _ _).symm ▸ hx))
  have actC : (Leg.read sC (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := lC ▸ R.ctx.rl ▸ R.active
  have mC : Market.read sC (b.dataPtr 1) = Market.read sF (b.dataPtr 1) :=
    Market.read_eq_of_mem_agree B.pf.vm (agr 1 (by decide) B.hm B.isM.2.1)
  have dC : Dex.read sC (b.dataPtr 0) = Dex.read sF (b.dataPtr 0) :=
    Dex.read_eq_of_mem_agree B.pf.vd (agr 0 (by decide) B.hd B.isD.2.1)
  have pC : PortfolioHeader.read sC (b.dataPtr 2) = PortfolioHeader.read sF (b.dataPtr 2) :=
    PortfolioHeader.read_eq_of_mem_agree (Specs.legLayout.hdrSpan_valid B.pf.vp) fun x hx =>
      agr 2 (by decide) B.hp B.isP.2.1 x (Specs.legLayout.hdrSpan_sub_totalSpan hx)
  have hStC : (Market.read sC (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (b.dataPtr 1)).status = STATUS_WINDDOWN :=
    mC ▸ R.ctx.rm ▸ (R.dm.bufRel (R.preActive ▸ by decide)).mono.elim
      (Or.imp (·.trans R.preActive) (·.2)) fun ⟨_, hr⟩ => absurd hr R.live
  rcases R.tail (roomC.mono (by decide)) actC hStC with ⟨hm0, -⟩ | ⟨_, _, _, _, _, _, _, tk⟩
  · exact absurd (R.isMode1.symm.trans hm0) (by decide)
  have hdrC (j : Fin 7) (hj : j.val ∉ [5, 3]) : AccMemUnchanged b.sPre sC (b.slotPtr j.val) 88 := fun x hx =>
    (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j) x hx).trans
      (clean_of_slots hFr (SlotFrameAuto.slotPrefix (nd j) (by decide)) (nd j) hj x hx)
  have hStill : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, 2, 5, 3] x → sC.mem x = b.sPre.mem x :=
    fun x hx hn => (hFr x hx fun ⟨j, hj, a, e⟩ =>
      hn ⟨j, List.mem_append_right [0, 1, 2] hj, a, e⟩).trans
      (slots_of_data pre x hx fun ⟨j, hj, a, e⟩ => hn ⟨j, List.mem_append_left [5, 3] hj, a, e⟩)
  obtain ⟨_, b9, l, T⟩ := liq_takeover_pid S.bounds b nd B R.leg
    (hdrC 0 (by decide)) (hdrC 2 (by decide)) hStill actC roomC tk
  have hDropHead : (ms.drop 7).head?.map TxAccMeta.key = some (b9.key 7) := by
    have h7 : 7 < ms.length := Nat.lt_of_lt_of_le (by decide) b9.hLen
    rw [List.head?_drop, List.getElem?_eq_getElem h7]
    rfl
  have up := @dirty_up_pid _ _ _ _ _ _ b b9 (by decide) (fun j h => T.nd j (.inl h))
  have pre9 : MemStackOr b9.sPre sF (b9.inDirtyDataSlots [0, 1, 2]) := pre.weaken fun _ => up.2
  have hFr9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b9.inDirtySlots [5, 3] x → sC.mem x = sF.mem x :=
    fun x hx hn => hFr x hx fun h => hn (up.1 h)
  have wr9 (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : metaIsWritable ms (b9.key j) = true :=
    hj.elim (fun h => B.wr ⟨j.val, by omega⟩ h) (· ▸ T.writable)
  have nd9 (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : b9.nonDup j = true :=
    T.nd j (hj.imp_left fun h => by omega)
  have noTok (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) : j.val ∉ [5, 3] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hj with h | rfl
    all_goals omega
  have rb (j : Fin 9) (hj : j.val ≤ 2 ∨ j = 7) {a : ChainAcct} (ha : c.accts (b9.key j) = some a) :
      TxCommitFrame.SlotReadback b9 sPost j :=
    (TxCommitFrame.readback_of_header ⟨nd9 j hj, wr9 j hj⟩ (accountEq b9 ha ▸ hLive.1 _ (wr9 j hj) _ ha)
      fun x hx => (hdr_clean pre9 (nd9 j hj) x hx).trans
        ((clean_of_slots hFr9 (SlotFrameAuto.slotPrefix (nd9 j hj) (by decide)) (nd9 j hj) (noTok j hj) x hx).trans
          (hdr_clean T.frame (nd9 j hj) x hx))).1
  have rb0 := rb 0 (.inl (by decide)) B.hd
  have rb1 := rb 1 (.inl (by decide)) B.hm
  have rb2 := rb 2 (.inl (by decide)) B.hp
  have rb7 := rb 7 (.inr rfl) T.acct
  have dPost : dexOf (cPost.acctOrEmpty (b.key 0)) = Dex.read sPost (b.dataPtr 0) :=
    rb0.readStruct (svm_codec Dex) fd
  have mPost : mktOf (cPost.acctOrEmpty (b.key 1)) = Market.read sPost (b.dataPtr 1) :=
    rb1.readStruct (svm_codec Market) fm
  have pPost : pflOf (cPost.acctOrEmpty (b.key 2)) = PortfolioHeader.read sPost (b.dataPtr 2) :=
    rb2.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) fp)
  have dmPre : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read b.sPre (b.dataPtr 0)) D
      (Market.read b.sPre (b.dataPtr 1)) M := R.dm.mono fun _ hk =>
    hk.elim Or.inl (·.elim (fun e => Or.inr e) fun ⟨hf, _⟩ => absurd hf (by decide))
  have dmPost : DM (fun k => k = .pnl ∨ k = .loser) true true (Dex.read sC (b.dataPtr 0))
      (Dex.read sPost (b.dataPtr 0)) (Market.read sC (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
    ⟨T.tr.dm.dex, T.tr.dm.buckets, T.tr.dm.mktInv, T.tr.dm.mkt, T.tr.dm.ins, T.tr.dm.bufRel,
      dexTrace_noFee_of_rewardsEq T.tr.dm.dexStep T.rewardsEq⟩
  have hDK1 := dmPre.dex
  have hDK2 := dmPost.dex
  simp only [Prod.mk.injEq] at hDK1 hDK2
  obtain ⟨hDMag1, hDMint1, hDPda1, hDVb1⟩ := hDK1
  obtain ⟨hDMag2, hDMint2, hDPda2, hDVb2⟩ := hDK2
  have hD_sC : Dex.read sC (b.dataPtr 0) =
      { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee } :=
    dC.trans R.ctx.rd
  have hM_sC : Market.read sC (b.dataPtr 1) = M := mC.trans R.ctx.rm
  have hMK1 := dm_kept_fields dmPre
  have hMK2 := dm_kept_fields (hM_sC ▸ dmPost)
  have hMSt' : (Market.read sPost (b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sPost (b.dataPtr 1)).status = STATUS_WINDDOWN := by
    rcases (dmPost.bufRel (hM_sC ▸ R.live)).mono with hMo | ⟨_, hr⟩
    · rcases hMo with hEq | ⟨_, hWd⟩
      · exact hEq.symm ▸ hStC
      · exact .inr hWd
    · exact absurd (dmPost.ins.st.mp hr) (hM_sC ▸ R.live)
  have hPK : (PortfolioHeader.read sPost (b.dataPtr 2)).magic = (pflOf p).magic ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).dex = (pflOf p).dex := by
    have hP2 := (T.tr.pp true).id.trans ((congrArg (fun h => (h.magic, h.dex)) (pC.trans R.ctx.rh)).trans R.pfl)
    simp only [Prod.mk.injEq] at hP2
    exact ⟨pR ▸ hP2.1, pR ▸ hP2.2⟩
  have hBuck : dexBucketsConserved (dexOf d) → dexBucketsConserved (dexOf (cPost.acctOrEmpty (b.key 0))) :=
    fun h0 => by
      have h1 : DexBucketsConserved D := dmPre.buckets (dR ▸ h0)
      have hCap := R.capital
      have hFnd := R.funded
      have h2 : DexBucketsConserved
          { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee } := by
        unfold DexBucketsConserved at h1 ⊢
        show (D.totalCapital - fee).toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat +
          D.totalBuffer.toNat = (D.vaultBalance - fee).toNat
        rw [u64_sub_toNat hCap, u64_sub_toNat hFnd]
        omega
      exact dPost ▸ dmPost.buckets (hD_sC ▸ h2)
  have hNoLiqFee : ∀ k : DexOp, (k = .pnl ∨ k = .loser) → k ≠ .liqFee := fun k hk => by
    rcases hk with rfl | rfl
    all_goals decide
  have hSol : dexSolvent (dexOf d) → dexSolvent (dexOf (cPost.acctOrEmpty (b.key 0))) := fun h0 => by
    have h1 : dexSolvent D := dm_solvent hNoLiqFee dmPre (dR ▸ h0)
    have hCap := R.capital
    have hFnd := R.funded
    have h2 : dexSolvent { D with totalCapital := D.totalCapital - fee, vaultBalance := D.vaultBalance - fee } := by
      unfold dexSolvent at h1 ⊢
      show (D.totalCapital - fee).toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat +
        D.totalBuffer.toNat ≤ (D.vaultBalance - fee).toNat
      rw [u64_sub_toNat hCap, u64_sub_toNat hFnd]
      omega
    exact dPost ▸ dm_solvent hNoLiqFee dmPost (hD_sC ▸ h2)
  have hPreLive : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED := R.preActive ▸ by decide
  have hMNotRes' : (Market.read sPost (b.dataPtr 1)).status ≠ STATUS_RESOLVED :=
    hMSt'.elim (· ▸ by decide) (· ▸ by decide)
  have hBufAll : BufRel (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
    (dmPre.bufRel hPreLive).transLive (hM_sC ▸ dmPost.bufRel (hM_sC ▸ R.live)) hMNotRes'
  have hInsAll : InsRel (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) :=
    dmPre.ins.trans (hM_sC ▸ dmPost.ins)
  have hBufL := hBufAll.live hMNotRes'
  have hInsL := hInsAll.live hPreLive
  have hInsK := hInsAll.keys
  simp only [Prod.mk.injEq] at hInsK
  have hOiEq : oiAdlFields (mktOf (cPost.acctOrEmpty (b.key 1))) = oiAdlFields (mktOf m) := by
    rw [mPost, mR]
    exact T.oiAdl.trans ((congrArg oiAdlFields hM_sC).trans R.oiAdl)
  have hAdlCap : ((mktOf m).adlLong ≤ ADL_ONE ∧ (mktOf m).adlShort ≤ ADL_ONE) →
      (mktOf (cPost.acctOrEmpty (b.key 1))).adlLong ≤ ADL_ONE ∧
      (mktOf (cPost.acctOrEmpty (b.key 1))).adlShort ≤ ADL_ONE := by
    obtain ⟨_, _, _, _, eL, eS⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
      simpa only [oiAdlFields, Prod.mk.injEq] using hOiEq
    rw [eL, eS]
    exact id
  have hBufD : (Dex.read sPost (b.dataPtr 0)).totalBuffer = (Dex.read b.sPre (b.dataPtr 0)).totalBuffer := by
    have h1 : (Dex.read sC (b.dataPtr 0)).totalBuffer = D.totalBuffer := by rw [hD_sC]
    exact (dexTrace_buffer_eq dmPost.dexStep).trans (h1.trans (dexTrace_buffer_eq dmPre.dexStep))
  have hRewD : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read b.sPre (b.dataPtr 0)).totalRewards := by
    have h1 : (Dex.read sC (b.dataPtr 0)).totalRewards = D.totalRewards := by rw [hD_sC]
    exact (dexTrace_rewards_eq dmPost.dexStep).trans (h1.trans (dexTrace_rewards_eq dmPre.dexStep))
  have hOth : ∀ k, ¬ liqTouchedKey (b.key 0) (b.key 1) (b.key 2) (b.key 3) (b.key 5) (ms.drop 7) ix k →
      (∀ a, c.accts k = some a → cPost.accts k = some a) ∧
      (c.accts k = none → ∀ a', cPost.accts k = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0) := fun k hk =>
    others hLive.1 (by decide) (liq_frame pre9 hFr9 T.frame) fun j hj e =>
      hk (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with h0 | h1 | h2 | h7 | h5 | h3
        · exact .inl (e.trans (congrArg b9.key (Fin.ext h0 : j = 0)))
        · exact .inr (.inl (e.trans (congrArg b9.key (Fin.ext h1 : j = 1))))
        · exact .inr (.inr (.inl (e.trans (congrArg b9.key (Fin.ext h2 : j = 2)))))
        · exact .inr (.inr (.inr ⟨hm1Eq, .inr (.inr (hDropHead.trans
            (congrArg some (e.trans (congrArg b9.key (Fin.ext h7 : j = 7))).symm)))⟩))
        · exact .inr (.inr (.inr ⟨hm1Eq, .inl (e.trans (congrArg b9.key (Fin.ext h5 : j = 5)))⟩))
        · exact .inr (.inr (.inr ⟨hm1Eq, .inr (.inl (e.trans (congrArg b9.key (Fin.ext h3 : j = 3))))⟩)))
  have hSpl : b.key 6 = splTokenProgId →
      (∃ v', cPost.accts (b.key 5) = some v' ∧
        fee.toNat ≤ (c.acctOrEmpty (b.key 5)).splAmount.toNat ∧
        v'.splAmount = (c.acctOrEmpty (b.key 5)).splAmount - fee) ∧
      (∃ lt', cPost.accts (b.key 3) = some lt' ∧
        (c.acctOrEmpty (b.key 3)).splAmount.toNat + fee.toNat < 2 ^ 64 ∧
        lt'.splAmount = (c.acctOrEmpty (b.key 3)).splAmount + fee) := fun hT1 => by
    let b7 := view7_pid b9 (by decide) (fun j hj => T.nd j (.inl hj))
    have n7 : ∀ j, b7.nonDup j = true := fun _ => rfl
    have pre7 : MemStackOr b7.sPre sF (b7.inDirtyDataSlots [0, 1, 2]) :=
      pre.weaken fun _ ⟨j, hj, _, hm⟩ => ⟨j, hj, rfl, hm⟩
    obtain ⟨eff, _⟩ := transfer_effect_signed b7 n7 (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (dirty := [0, 1, 2]) (by decide) hT1 pre7 (by decide) (by decide) signer R.xfer
    have same (j : Fin 7) (hj : j = 5 ∨ j = 3) : AccMemUnchanged sPost sC (b7.slotPtr j.val) 253 :=
      fun x hx => (clean_of_slots (slots_of_data T.frame)
        (SlotFrameAuto.slotPrefix (i := Fin.castLE (by decide) j) (T.nd _ (.inl j.isLt)) (by decide))
        (T.nd _ (.inl j.isLt)) (by
          rcases hj with rfl | rfl
          all_goals decide) x hx).symm
    obtain ⟨srcLive, dstLive⟩ := eff.funding ⟨hLive.1, hLive.2⟩
    obtain ⟨s', hsc, _, _, _, _, _, _, _, hsa, _, -⟩ :=
      tok_commit b7 (n7 5) eff.srcSize eff.srcWritable srcLive
      eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm) (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
      (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead)) eff.spl.srcState (same 5 (.inl rfl))
    obtain ⟨d2, hdc, _, _, _, _, _, _, _, hda, _, -⟩ :=
      tok_commit b7 (n7 3) eff.dstSize eff.dstWritable dstLive
      eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm) (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
      (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead)) eff.spl.dstState (same 3 (.inr rfl))
    obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
    rw [show splBalance sF (b7.slotPtr (5 : Fin 7).val) = _ from congrArg VaultTokenFields.amount eff.srcRead]
      at funded debit
    rw [show splBalance sF (b7.slotPtr (3 : Fin 7).val) = _ from congrArg VaultTokenFields.amount eff.dstRead]
      at noOverflow credit
    exact ⟨⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc, noOverflow, hda.trans credit⟩⟩
  exact ⟨cPost.acctOrEmpty (b.key 0), cPost.acctOrEmpty (b.key 1),
    cPost.acctOrEmpty (b.key 2), fee, rb0.lookup, rb1.lookup, rb2.lookup,
    dPost ▸ hDMag2.trans ((congrArg Dex.magic hD_sC).trans (hDMag1.trans (dR ▸ B.isD.2.2))),
    dPost ▸ hDMint2.trans ((congrArg Dex.quoteMint hD_sC).trans (hDMint1.trans (congrArg Dex.quoteMint dR.symm))),
    dPost ▸ hDPda2.trans ((congrArg Dex.vaultPda hD_sC).trans (hDPda1.trans (congrArg Dex.vaultPda dR.symm))),
    dR.symm ▸ hDVb1 ▸ R.funded,
    by rw [dPost, hDVb2, hD_sC, hDVb1, ← dR],
    fun h0 => absurd (h0.symm.trans hm1Eq) (by decide), hBuck,
    mPost ▸ hMK2.1.trans (hMK1.1.trans (mR ▸ B.isM.2.2)),
    mPost ▸ hMK2.2.1.trans (hMK1.2.1.trans (congrArg Market.dex mR.symm)),
    mPost ▸ hMSt',
    mPost ▸ hMK2.2.2.1.trans (hMK1.2.2.1.trans (congrArg Market.markPrice mR.symm)),
    mPost ▸ hMK2.2.2.2.1.trans (hMK1.2.2.2.1.trans (congrArg Market.lastOracleSlot mR.symm)),
    mPost ▸ hMK2.2.2.2.2.1.trans (hMK1.2.2.2.2.1.trans (congrArg Market.kLong mR.symm)),
    mPost ▸ hMK2.2.2.2.2.2.1.trans (hMK1.2.2.2.2.2.1.trans (congrArg Market.kShort mR.symm)),
    pPost ▸ hPK.1.trans B.isP.2.2, pPost ▸ hPK.2.trans B.pDex,
    fun _ => ⟨b9, l, cPost.acctOrEmpty (b9.key 7), T.writable, T.neVictim, T.acct, T.isPfl,
      T.lDex, T.owner8.1, T.owner8.2, rb7.lookup, mPost ▸ hMSt',
      mPost ▸ (hMK2.2.2.2.2.2.2.2 rfl).trans ((hMK1.2.2.2.2.2.2.2 rfl).trans (congrArg Market.buffer mR.symm)),
      mPost ▸ (hMK2.2.2.2.2.2.2.1 rfl).trans ((hMK1.2.2.2.2.2.2.1 rfl).trans (congrArg Market.cumBadDebtPaid mR.symm)),
      dPost ▸ hBufD.trans (congrArg Dex.totalBuffer dR.symm),
      dPost ▸ hRewD.trans (congrArg Dex.totalRewards dR.symm)⟩,
    fun k a hk ha => ⟨a, (hOth k hk).1 a ha, rfl, rfl⟩,
    fun k hk hNone a' ha' => (hOth k hk).2 hNone a' ha',
    fun hT1 => ⟨fun _ => hSpl hT1, fun k a hk ha => (hOth k hk).1 a ha⟩,
    mPost ▸ mR.symm ▸ hBufL.1, mPost ▸ mR.symm ▸ hBufL.2,
    mPost ▸ mR.symm ▸ hBufAll.auth,
    mPost ▸ mR.symm ▸ hInsL.1, mPost ▸ mR.symm ▸ hInsL.2,
    mPost ▸ mR.symm ▸ hInsK.1, mPost ▸ mR.symm ▸ hInsK.2,
    hSol, hAdlCap, fun _ => hOiEq, fun h0 => absurd (h0.symm.trans hm1Eq) (by decide)⟩

private theorem liq_commit_both {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    ∃ (b : TxSlotBundle c ms sg ix pid 7) (nd : ∀ i, b.nonDup i = true)
      (d m p : ChainAcct) (B : LiqBase c ms sg ix pid b nd d m p),
      c.accts (b.key 2) = some p ∧ LiqCommitOut c ms sg ix pid sPost b nd d m p B := by
  obtain ⟨b, nd, d, m, p, B, i, G, out⟩ := liq_body_core S.bounds hRun
  generalize hM1 : (byteArrayRead ix 1 == 1) = m1 at out
  rcases out with ⟨sM, D, M, H, L, R⟩ | ⟨fee, dec, bump, sF, sC, D, M, H, L, R⟩
  · rcases R.tail with ⟨rfl, ⟨sK, M', H', L', cK, dmK, hpK, _, _, hFree⟩, hAdl⟩ | ⟨rfl, _, _, _, _, _, _, tk⟩
    · exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m0 B hLive G.mActive hM1 R cK dmK hpK hFree hAdl⟩
    · exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m1_zero S hLive B G.mActive hM1 R tk⟩
  · have hT := R.isMode1
    subst hT
    exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m1_fee S hLive hNe22 B hM1 R⟩

/-! ### 5. Promises 12–14 (`LiquidateMode1AuthAndBoundary`, `LiquidateBooksAndCustody`, `LiquidateRejectsInvalid`) -/

theorem liquidateMode1AuthAndBoundary_proved : LiquidateMode1AuthAndBoundary := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hM1 hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq S hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', p', fee, hd', hm', hp', hDMag, hDMint, hDPda, _, _, _, hBuck,
    hMMag, hMDex, _, hMPx, hMSl, hMKL, hMKS, _, _, hMode1, _, _, _, _⟩ :=
    liq_commit_both S hLive hNe22 hDisp
  obtain ⟨b9, lp0, lp', hWr7, hNeV, hLp0, hIsLp, hLDex, hLOwn, hLSig, hLp', hMSt, hMBuf, hMBad, hDBuf, hDRew⟩ :=
    hMode1 hM1
  rw [hRunCore]
  match ms, S, hLive, hDisp, b, nd, B, hd', hm', hp', b9, hWr7, hNeV, hLp0, hLDex, hLOwn, hLSig, hLp' with
  | dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: rest,
      _, _, _, b, _, B, hd', hm', hp', _, hWr7, hNeV, hLp0, hLDex, hLOwn, hLSig, hLp' =>
    have hdEq : c.acctOrEmpty dex.key = d := accountEq b B.hd
    have hmEq : c.acctOrEmpty mkt.key = m := accountEq b B.hm
    exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, liqPfl, liqOwner, rest, lp0, d', m', p', lp', rfl,
      hWr7, hNeV, hLp0, hIsLp.1, hIsLp.2.1, hIsLp.2.2, hLDex, hLOwn, hLSig,
      hd', hm', hp', hLp',
      hMMag, hMDex.trans B.mDex, hMSt, hmEq ▸ hMBuf, hmEq ▸ hMBad,
      hmEq ▸ hMPx, hmEq ▸ hMSl, hmEq ▸ hMKL, hmEq ▸ hMKS,
      hDMag, hDMint.trans B.dMint, hDPda.trans B.dVault,
      hdEq ▸ hDBuf, hdEq ▸ hDRew, hdEq ▸ hBuck⟩
  | [], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _, _, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _
  | [_, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, b9, _, _, _, _, _, _, _ =>
    have := b9.hLen
    simp only [List.length_cons, List.length_nil] at this
    omega

theorem liquidateBooksAndCustody_proved : LiquidateBooksAndCustody := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq S hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', p', fee, hd', hm', hp', hDMag, hDMint, hDPda, hFeeLe, hDVb, hM0Fee, hBuck,
    hMMag, hMDex, hMSt, hMPx, hMSl, hMKL, hMKS, hPMag, hPDex, _, hOthSome, hOthNone, hSpl, _⟩ :=
    liq_commit_both S hLive hNe22 hDisp
  rw [hRunCore]
  match ms, S, hLive, hDisp, b, nd, B, hd', hm', hp', hPDex, hOthSome, hOthNone, hSpl with
  | dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest,
      _, _, _, b, _, B, hd', hm', hp', hPDex, hOthSome, hOthNone, hSpl =>
    have hdEq : c.acctOrEmpty dex.key = d := accountEq b B.hd
    have hmEq : c.acctOrEmpty mkt.key = m := accountEq b B.hm
    exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', p', fee, rfl,
      hdEq ▸ B.dVault, hdEq ▸ B.dMint, B.neLiqVault,
      hd', hm', hp',
      hDMag, hdEq ▸ hDMint, hdEq ▸ hDPda,
      hdEq ▸ hFeeLe, hdEq ▸ hDVb, hM0Fee, hdEq ▸ hBuck,
      hMMag, hmEq ▸ hMDex, hMSt, hmEq ▸ hMPx, hmEq ▸ hMSl, hmEq ▸ hMKL, hmEq ▸ hMKS,
      hPMag, hPDex, hOthSome, hOthNone, hSpl⟩
  | [], _, _, _, b, _, _, _, _, _, _, _, _, _ | [_], _, _, _, b, _, _, _, _, _, _, _, _, _
  | [_, _], _, _, _, b, _, _, _, _, _, _, _, _, _ | [_, _, _], _, _, _, b, _, _, _, _, _, _, _, _, _
  | [_, _, _, _], _, _, _, b, _, _, _, _, _, _, _, _, _ | [_, _, _, _, _], _, _, _, b, _, _, _, _, _, _, _, _, _
  | [_, _, _, _, _, _], _, _, _, b, _, _, _, _, _, _, _, _, _ =>
    have := b.hLen
    simp only [List.length_cons, List.length_nil] at this
    omega

theorem liquidateRejectsInvalid_proved : LiquidateRejectsInvalid := by
  intro c pid dex mkt pfl liqTok mint vault tok rest sg ix ms m0 S hLive hNe22 hPos hOp hBad
  have hFalse : coreOk c pid ms sg ix = false := by
    cases hOk : coreOk c pid ms sg ix with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d', m', p', lt', mn', v', tk', r', i, hMs, hModeLe,
        _, _, _, _, _, _, _, hNeLV, hAct, hFresh, hi, _, _, _, _, _, _, hGate⟩ :=
        liquidateRequiresUnderMarginAndFresh_proved c pid ms sg ix S hPos hOp hOk
      simp only [ms, List.cons.injEq] at hMs
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
      rcases hBad with hMode | hAlias | hNotAct | hStale | hHealthy | ⟨hM1, hNoSig⟩
      · exact absurd hMode (UInt8.not_lt.mpr hModeLe)
      · exact hNeLV hAlias
      · exact hNotAct hAct
      · dsimp only [m0] at hStale
        omega
      · exact hHealthy i hi hGate
      · obtain ⟨_, _, _, _, _, _, _, liqPfl, liqOwner, rest', _, _, _, _, _, hMs9,
          _, _, _, _, _, _, _, _, hSig, _⟩ :=
          liquidateMode1AuthAndBoundary_proved c pid ms sg ix S hLive hNe22 hPos hOp hM1 hOk
        simp only [ms, List.cons.injEq] at hMs9
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hMs9
        exact hNoSig liqPfl liqOwner rest' rfl hSig
  exact ⟨hFalse, runCore_fail_accts hFalse⟩

/-! ### 6. Promise 15: `LiquidateBankruptSolvencyAndAdlBound` (Op 12) -/

theorem liquidateBankruptSolvencyAndAdlBound_proved : LiquidateBankruptSolvencyAndAdlBound := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq S hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', _, _, hd', hm', _, _, _, _, _, _, _, hBuck,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBufLe, hBadEq, hBufAuth, hInsSum, hInsCap, hFrontBps, hInsAuth,
    hSol, hAdlCap, hM1OiAdl, hM0Adl⟩ :=
    liq_commit_both S hLive hNe22 hDisp
  rw [hRunCore]
  match ms, S, hLive, hDisp, b, nd, B, hd', hm' with
  | dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest,
      _, _, _, b, _, B, hd', hm' =>
    have hdEq : c.acctOrEmpty dex.key = d := accountEq b B.hd
    have hmEq : c.acctOrEmpty mkt.key = m := accountEq b B.hm
    exact ⟨dex, mkt, pfl, liqTok, mint, vault, tok, rest, d', m', rfl,
      hd', hm',
      hmEq ▸ hBufLe, hmEq ▸ hBadEq, hmEq ▸ hBufAuth,
      hmEq ▸ hInsSum, hmEq ▸ hInsCap, hmEq ▸ hFrontBps, hmEq ▸ hInsAuth,
      hdEq ▸ hBuck, hdEq ▸ hSol, hmEq ▸ hAdlCap,
      fun h1 => by
        have hEq := hM1OiAdl h1
        rw [← hmEq] at hEq
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
          simpa only [oiAdlFields, Prod.mk.injEq] using hEq
        exact ⟨e5, e6, e1, e2, e3, e4⟩,
      fun h0 hAct => hmEq ▸ (hM0Adl h0).2 hAct⟩
  | [], _, _, _, b, _, _, _, _ | [_], _, _, _, b, _, _, _, _
  | [_, _], _, _, _, b, _, _, _, _ | [_, _, _], _, _, _, b, _, _, _, _
  | [_, _, _, _], _, _, _, b, _, _, _, _ | [_, _, _, _, _], _, _, _, b, _, _, _, _
  | [_, _, _, _, _, _], _, _, _, b, _, _, _, _ =>
    have := b.hLen
    simp only [List.length_cons, List.length_nil] at this
    omega

end Percolator.Core.Proofs
