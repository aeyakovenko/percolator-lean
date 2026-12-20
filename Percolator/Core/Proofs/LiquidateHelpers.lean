import Percolator.Core.Audit.Liquidate
import Percolator.Core.Proofs.TradeAndLiqHelpers
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.RefineWindDown
import LeanSVM.Verify.ConstructivePdaTransferAuto

/-!
# Percolator.Core.Proofs.LiquidateHelpers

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

theorem dispatch_op12_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.liquidate) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleLiquidate ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := TradeHelpers.dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) hB hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO
      (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

theorem coreOk_eq_true_iff {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} :
    coreOk c pid ms sg ix = true ↔
      ∃ sPost, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  unfold coreOk Contract.succeeded
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => rfl⟩
  | err _ _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

theorem runCore_eq_commitTx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    runCore c pid ms sg ix = commitTx c ms sg sPost := by
  unfold runCore executeChainTxn
  dsimp only
  rw [h]

theorem runCore_fail_accts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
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

theorem getClockSlot_slot_eq {slot : UInt64} {s t : SvmState}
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

theorem oracleFresh_le_of_req {curSlot lastSlot maxStale : UInt64}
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

abbrev oiAdlFields (M : Market) :=
  (M.oiLong, M.oiShort, M.rawBasisLong, M.rawBasisShort, M.adlLong, M.adlShort)

def Mode0AdlPost (M0 M1 : Market) : Prop :=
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

theorem adlIndexNat_mono_oi {oi1 oi2 raw : Nat} (hLe : oi1 ≤ oi2) :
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

theorem raw_le_thousand_oi_of_adl {oi raw : Nat} (hRaw : 0 < raw)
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

theorem dm_solvent {ok : DexOp → Prop} (hNoFee : ∀ k, ok k → k ≠ .liqFee) {bad buf : Bool}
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

theorem settle_keeps_oiAdl {d m p i cur sf : UInt64} {ab : Bool} (pf : PFrame d m p)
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

theorem debit_keeps_oiAdl {d m p i rawSub cur : UInt64} (pf : PFrame d m p)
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

theorem closeSingleLegSide_wd_adl_le {m oiOff rawOff adlOff rawB : UInt64}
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

theorem settle_shortfall_zero_cap_local {d m p i cur sf : UInt64} {ab : Bool} (pf : PFrame d m p)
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

theorem dirty_up_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid 7) (b' : TxSlotBundle c metas signers ix pid n)
    (h7 : 7 ≤ n) (nd' : ∀ j : Fin n, j.val < 7 → b'.nonDup j = true) {l : List Nat} {x : UInt64} :
    (b.inDirtySlots l x → b'.inDirtySlots l x) ∧ (b.inDirtyDataSlots l x → b'.inDirtyDataSlots l x) :=
  ⟨fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩,
   fun ⟨j, hj, _, hm⟩ => ⟨j.castLE h7, hj, nd' _ j.isLt, hm⟩⟩

def view7_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) (h7 : 7 ≤ n)
    (nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true) :
    Slots c metas signers ix pid :=
  mkStrictBundle b.hB (Nat.le_trans h7 b.hLen) fun i => b.hNonDup ⟨i.val, Nat.lt_of_lt_of_le i.isLt h7⟩ (nd _ i.isLt)

theorem xfer_frame_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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
structure LiqBase (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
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
structure LiqTaken (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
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

def liqTakeoverProg {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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

theorem liq_takeover_pid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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

theorem liq_entry_core {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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
structure LiqZeroCore {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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

structure LiqFeeCore {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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

structure LiqGateFacts {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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


end Percolator.Core.Proofs
