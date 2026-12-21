import Percolator.Core.Proofs.LiquidateDslNVFix

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFootprints (Rec)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 4. Mode 0 Forward & Non-Vacuity (`LiquidateMode0BankruptcySafetyNV`) -/

private theorem settle_mode0_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (room : StackRoom s 40)
    (hSt : M.status = STATUS_ACTIVE) (hBuf : M.buffer = 0) (hK : M.kLong = K_ZERO)
    (hSide : L.side = SIDE_LONG) (hRaw : L.rawBasis = 2_000_000)
    (hEk : L.entryK = K_ZERO + 1_000_000_000) (hPnl : L.posPnl = 0)
    (hCap : H.capital = 0) (hLock : L.lockedMm = 0)
    (hFit : SyncFits ({ L with entryK := K_ZERO } : Leg) ({ M with status := STATUS_WINDDOWN } : Market) H) :
    ∃ t, settleAndRefreshLeg d m p 0 2 true s = .ok 200_000 t ∧ StackStep s t 40 ∧
      Ctx s0 t d m p (legPtrAt p 0) D ({ M with status := STATUS_WINDDOWN } : Market)
        (refHdr H ({ L with entryK := K_ZERO } : Leg) ({ M with status := STATUS_WINDDOWN } : Market))
        (refLeg H ({ L with entryK := K_ZERO } : Leg) ({ M with status := STATUS_WINDDOWN } : Market) 2) := by
  have f := pf.leg (i := 0) (by decide)
  let lp := legPtrAt p 0
  let s1 := s.writeU8 (m + Market.statusOff) STATUS_WINDDOWN
  have h1 := Market.read_after_set_status m STATUS_WINDDOWN s s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (by rw [h1.1, c.rm]) h1.2
  let s2 := s1.writeU64 (lp + Leg.entryKOff) K_ZERO
  have h2 := Leg.read_after_set_entryK lp K_ZERO s1 s2 f.vl rfl
  have c2 := c1.wL f (by decide) (by decide) (by rw [h2.1, c1.rl]) h2.2
  let s3 := s2.writeU64 (lp + Leg.posPnlOff) 0
  have h3 := Leg.read_after_set_posPnl lp 0 s2 s3 f.vl rfl
  have hL3Eq : Leg.read s3 lp = ({ L with entryK := K_ZERO } : Leg) := by
    rw [h3.1, c2.rl]
    cases L
    dsimp only at hPnl
    subst hPnl
    rfl
  have c3 := c2.wL f (by decide) (by decide) hL3Eq h3.2
  have hRoom3 : StackRoom s3 40 := room
  obtain ⟨t, hSync, sy⟩ := syncLegMargins_fwd pf (i := 0) (by decide) 2 c3 hRoom3 hFit
  have hLoss : Kernels.mulDiv64CeilSat 2_000_000 ((K_ZERO + 1_000_000_000) - K_ZERO) (POS_SCALE * K_SCALE) s =
      .ok 200_000 s := by
    unfold Kernels.mulDiv64CeilSat
    have hMd : Math.mulDiv64 2_000_000 ((K_ZERO + 1_000_000_000) - K_ZERO) (POS_SCALE * K_SCALE) s =
        .ok 200_000 s :=
      (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    rw [ite_eq_right (by decide), bind_ok hMd, ite_eq_right (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide)]
    rfl
  have hFw : settleFirewallLoss d m p lp 0 200_000 true s = .ok (0, 200_000) s := by
    have gCap : PortfolioHeader.get_capital p s = .ok 0 s := by
      change SvmStep.ok (PortfolioHeader.read s p).capital s = _
      rw [c.rh, hCap]
    have gLk : Leg.get_lockedMm lp s = .ok 0 s := by
      change SvmStep.ok (Leg.read s lp).lockedMm s = _
      rw [c.rl, hLock]
    have gBuf : Market.get_buffer m s = .ok 0 s := by
      change SvmStep.ok (Market.read s m).buffer s = _
      rw [c.rm, hBuf]
    have hWr : writeOffShortfall d m 200_000 true s = .ok 200_000 s := by
      unfold writeOffShortfall
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only
      rw [bind_ok gBuf, ite_eq_right (by decide)]
      rfl
    unfold settleFirewallLoss
    rw [ite_eq_right (by decide)]
    dsimp only
    rw [bind_ok gCap, ite_eq_right (by decide), bind_ok gLk, ite_eq_right (by decide)]
    change (writeOffShortfall d m 200_000 true >>= _) s = _
    rw [bind_ok hWr, ite_eq_right (by decide)]
    rfl
  have hRun : settleAndRefreshLeg d m p 0 2 true s = .ok 200_000 t := by
    unfold settleAndRefreshLeg
    have gSide : Leg.get_side lp s = .ok SIDE_LONG s := by
      change SvmStep.ok (Leg.read s lp).side s = _
      rw [c.rl, hSide]
    have gRaw : Leg.get_rawBasis lp s = .ok 2_000_000 s := by
      change SvmStep.ok (Leg.read s lp).rawBasis s = _
      rw [c.rl, hRaw]
    have gPnl : Leg.get_posPnl lp s = .ok 0 s := by
      change SvmStep.ok (Leg.read s lp).posPnl s = _
      rw [c.rl, hPnl]
    have gK : loadU64 m Market.kLongOff s = .ok K_ZERO s := by
      change SvmStep.ok (Market.read s m).kLong s = _
      rw [c.rm, hK]
    have gEk : Leg.get_entryK lp s = .ok (K_ZERO + 1_000_000_000) s := by
      change SvmStep.ok (Leg.read s lp).entryK s = _
      rw [c.rl, hEk]
    have gSt : Market.get_status m s = .ok STATUS_ACTIVE s := by
      change SvmStep.ok (Market.read s m).status s = _
      rw [c.rm, hSt]
    have gBuf : Market.get_buffer m s = .ok 0 s := by
      change SvmStep.ok (Market.read s m).buffer s = _
      rw [c.rm, hBuf]
    rw [bind_ok gSide, bind_ok gRaw, bind_ok gPnl, ite_eq_left (by decide),
      ite_eq_left (by decide), bind_ok gK, bind_ok gEk,
      ite_eq_right (by decide), ite_eq_left (by decide),
      bind_ok hLoss, bind_ok hFw]
    dsimp only
    rw [ite_eq_left (by decide), bind_ok gSt, bind_ok gBuf, ite_eq_left (by decide)]
    refine (bind_ok_iff ..).mpr ⟨(), s1, rfl, (bind_ok_iff ..).mpr ⟨(), s2, rfl,
      (bind_ok_iff ..).mpr ⟨0, s2, rfl, (bind_ok_iff ..).mpr ⟨(), s3, rfl, ?_⟩⟩⟩⟩
    rw [bind_ok hSync]
    rfl
  exact ⟨t, hRun, sy.ref.1, sy.ref.2⟩

private theorem closeSingleLegSide_mode0_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hOi : M.oiLong = 2_000_000) (hRaw : M.rawBasisLong = 2_000_000) :
    ∃ t, closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff 2_000_000 true s = .ok () t ∧
      t.stackSp = s.stackSp ∧
      Ctx s0 t d m p (legPtrAt p 0) D ({ M with oiLong := 0, rawBasisLong := 0, adlLong := ADL_ONE } : Market) H L := by
  have f := pf.leg (i := 0) (by decide)
  let s1 := s.writeU64 (m + Market.oiLongOff) 0
  have h1 := Market.read_after_set_oiLong m 0 s s1 f.vm rfl
  have c1 := c.wM f (by decide) (by decide) (by rw [h1.1, c.rm]) h1.2
  let s2 := s1.writeU64 (m + Market.rawBasisLongOff) 0
  have h2 := Market.read_after_set_rawBasisLong m 0 s1 s2 f.vm rfl
  have c2 := c1.wM f (by decide) (by decide) (by rw [h2.1, c1.rm]) h2.2
  let s3 := s2.writeU64 (m + Market.adlLongOff) ADL_ONE
  have h3 := Market.read_after_set_adlLong m ADL_ONE s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (by rw [h3.1, c2.rm]) h3.2
  have hRun : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff 2_000_000 true s =
      .ok () s3 := by
    unfold closeSingleLegSide
    have gOi : loadU64 m Market.oiLongOff s = .ok 2_000_000 s := by
      change SvmStep.ok (Market.read s m).oiLong s = _
      rw [c.rm, hOi]
    have gR : loadU64 m Market.rawBasisLongOff s = .ok 2_000_000 s := by
      change SvmStep.ok (Market.read s m).rawBasisLong s = _
      rw [c.rm, hRaw]
    rw [bind_ok gOi, bind_ok gR, ite_eq_right (by decide),
      bind_ok (checkedSub64_succeeds 2_000_000 2_000_000 _ s (by decide)),
      ite_eq_right (by decide), ite_eq_left (by decide),
      bind_ok (rfl : (Pure.pure (2_000_000 : UInt64) : SolanaM UInt64) s = .ok 2_000_000 s)]
    dsimp only
    rw [bind_ok (checkedSub64_succeeds 2_000_000 2_000_000 _ s (by decide))]
    refine (bind_ok_iff ..).mpr ⟨(), s1, rfl, (bind_ok_iff ..).mpr ⟨(), s2, rfl, ?_⟩⟩
    have hSub0 : (2_000_000 : UInt64) - 2_000_000 = 0 := rfl
    have hAdl : deriveAdlU64 0 0 s2 = .ok ADL_ONE s2 := rfl
    rw [hSub0, bind_ok hAdl]
    rfl
  exact ⟨s3, hRun, rfl, c3⟩

theorem legAt_eq_read_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {k : Nat}
    (b : TxSlotBundle c ms sg ix pid k) {i : Fin k} (hnd : b.nonDup i = true)
    (hVp : SpanValid (b.dataPtr i.val) PflOff.size)
    (hSz : (b.acct i).data.size = PflOff.size.toNat) {j : Nat} (hj : j < 8) :
    legAt (b.acct i).data j = Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j)) := by
  let codec : TypedStructCodec Leg := svm_codec Leg
  have hPfl : PflOff.size.toNat = 976 := by decide
  have hLeg : codec.size.toNat = 104 := by decide
  have hEnd : (b.dataPtr i.val).toNat + PflOff.size.toNat < 2 ^ 64 := hVp.2
  have hPtrEq : legPtrAt (b.dataPtr i.val) (UInt64.ofNat j) = b.dataPtr i.val + UInt64.ofNat (144 + j * 104) := by
    have hjN : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
      change j < 2 ^ 64
      omega)
    change b.dataPtr i.val + (144 : UInt64) + UInt64.ofNat j * (104 : UInt64) =
      b.dataPtr i.val + UInt64.ofNat (144 + j * 104)
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have h104 : (104 : UInt64).toNat = 104 := rfl
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have hMul : (UInt64.ofNat j * (104 : UInt64)).toNat = j * 104 := by
      rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by
        change j * 104 < 2 ^ 64
        omega)]
    rw [UInt64.toNat_add, h144, hMul, Nat.mod_eq_of_lt (by
      change 144 + j * 104 < 2 ^ 64
      omega), UInt64.toNat_ofNat_of_lt' (by
      change 144 + j * 104 < 2 ^ 64
      omega)]
  have hPtr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104) (by omega)
  change Leg.readBytes (sliceBytes (b.acct i).data (144 + j * 104) Leg.size.toNat) =
    Leg.read b.sPre (legPtrAt (b.dataPtr i.val) (UInt64.ofNat j))
  rw [hPtrEq]
  have hLegSpan : SpanValid (b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) codec.size := by
    refine ⟨?_, ?_⟩
    · rw [hPtr]
      have := hVp.1
      omega
    · rw [hPtr]
      omega
  apply codec.readBytes_eq hLegSpan
  intro m hm
  have hIdx : 144 + j * 104 + m < (b.acct i).data.size := by omega
  have hB := (serializeTx_slot_readU8 c ms sg ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) (144 + j * 104 + m) hIdx).symm
  rw [byteArrayRead_sliceBytes _ _ _ _ hm]
  change byteArrayRead (c.acctOrEmpty (ms[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key).data
    (144 + j * 104 + m) = _
  rw [hB]
  change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (144 + j * 104 + m)) = _
  congr 1
  apply UInt64.toNat_inj.mp
  have hK := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val + UInt64.ofNat (144 + j * 104)) (k := m) (by omega)
  have hAll := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := 144 + j * 104 + m) (by omega)
  omega

theorem legAt0_rawBasis_eq (d : ByteArray) : (legAt d 0).rawBasis = byteArrayReadU64 d 192 := by
  change byteArrayReadU64 (sliceBytes d 144 104) 48 = byteArrayReadU64 d 192
  unfold byteArrayReadU64 byteArrayReadU32
  have hb (k : Nat) (hk : k < 104) :
      byteArrayRead (sliceBytes d 144 104) k = byteArrayRead d (144 + k) :=
    byteArrayRead_sliceBytes d 144 104 k hk
  simp only [Nat.reduceAdd, hb 48 (by decide), hb 49 (by decide), hb 50 (by decide), hb 51 (by decide),
    hb 52 (by decide), hb 53 (by decide), hb 54 (by decide), hb 55 (by decide)]

theorem step_ok {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {a : α} {b : β}
    {s s1 s2 : SvmState} (h1 : m s = .ok a s1) (h2 : k a s1 = .ok b s2) :
    (m >>= k) s = .ok b s2 := by
  rw [bind_ok h1]
  exact h2

theorem if_true_ok {α : Type} {c : Bool} {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hc : c = true) (ht : t s = .ok a s') : (if c = true then t else e) s = .ok a s' := by
  rw [hc]
  exact ht

theorem if_false_ok {α : Type} {c : Bool} {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hc : c = false) (he : e s = .ok a s') : (if c = true then t else e) s = .ok a s' := by
  rw [hc]
  exact he

theorem if_pos_ok {α : Type} {p : Prop} [Decidable p] {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hp : p) (ht : t s = .ok a s') : (if p then t else e) s = .ok a s' := by
  cases ‹Decidable p› with
  | isTrue _ => exact ht
  | isFalse h => exact absurd hp h

theorem if_neg_ok {α : Type} {p : Prop} [Decidable p] {t e : SolanaM α} {a : α} {s s' : SvmState}
    (hp : ¬ p) (he : e s = .ok a s') : (if p then t else e) s = .ok a s' := by
  cases ‹Decidable p› with
  | isTrue h => exact absurd h hp
  | isFalse _ => exact he

private theorem market_get_status_eq (m : Ptr) (s : SvmState) (v : UInt8)
    (h : (Market.read s m).status = v) : Market.get_status m s = .ok v s := by
  change SvmStep.ok (Market.read s m).status s = _
  rw [h]

private theorem mk_status_eq (M : Market) (v : UInt8) :
    ({ M with status := v } : Market).status = v := rfl

private theorem debitMkt_oiLong (M : Market) (L : Leg) (q : UInt64) :
    (debitMkt M L q).oiLong = M.oiLong := rfl

private theorem mk_oiLong_eq (M : Market) (a b c : UInt64) :
    ({ M with oiLong := a, rawBasisLong := b, adlLong := c } : Market).oiLong = a := rfl

private theorem liq0_sol0 : dexSolvent (Dex.readBytes liq0DexAcct.data) := by
  unfold dexSolvent
  decide +kernel

private theorem liq0_stage1_settle
    (S : LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid) :
    let b := S.slots
    let dData := b.dataPtr 0
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    let D0 := Dex.readBytes liq0DexAcct.data
    let M0 := Market.readBytes mkLiqMktAcct.data
    let H0 := PortfolioHeader.readBytes liq0PflAcct.data
    let L0 := legAt liq0PflAcct.data 0
    let M1 : Market := { M0 with status := STATUS_WINDDOWN }
    let L1 : Leg := { L0 with entryK := K_ZERO }
    ∃ sClk sSet,
      checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre ∧
      checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) b.sPre =
        .ok () b.sPre ∧
      Kernels.getClockSlot b.sPre = .ok 2 sClk ∧
      checkOracleFresh mData 2 sClk = .ok () sClk ∧
      findLegLoop fData 0 0 sClk = .ok 0 sClk ∧
      Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1)) PErr.marketMismatch sClk =
        .ok () sClk ∧
      settleAndRefreshLeg dData mData fData 0 2 true sClk = .ok 200_000 sSet ∧
      Ctx b.sPre sClk dData mData fData (legPtrAt fData 0) D0 M0 H0 L0 ∧
      Ctx b.sPre sSet dData mData fData (legPtrAt fData 0) D0 M1 (refHdr H0 L1 M1) (refLeg H0 L1 M1 2) ∧
      (sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) := by
  let b := S.slots
  obtain ⟨hSzD, hSzM, hSzP, hDMag, hDMint, hDVault, hMMag, hMDex, hMSt, hMid, hMark, hLast, hMaxSt,
    hImB, hMmB, hFeeB, hOiL, hOiS, hRawL, hRawS, hAdlL, hAdlS, hKL, hKS, hActL, hMinMm, hBuf,
    hPMag, hPDex, hPCap, hPLock, hPMm, hPIm, hLAct, hLSide, hLBk, hLMid, hLMkt, hLRaw, hLEk,
    hLPnl, hLCMm, hLCIm, hLSlot, hLLock, hLTail⟩ := liq0_data_props
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let D0 := Dex.readBytes liq0DexAcct.data
  let M0 := Market.readBytes mkLiqMktAcct.data
  let H0 := PortfolioHeader.readBytes liq0PflAcct.data
  let L0 := legAt liq0PflAcct.data 0
  have hRdD0 : Dex.read b.sPre dData = D0 :=
    (Dex.readBytes_eq_read_pre b (rfl : b.nonDup ⟨0, by decide⟩ = true) (by
      change Dex.size.toNat ≤ liq0DexAcct.data.size
      omega)).symm
  have hRdM0 : Market.read b.sPre mData = M0 :=
    (Market.readBytes_eq_read_pre b (rfl : b.nonDup ⟨1, by decide⟩ = true) (by
      change Market.size.toNat ≤ mkLiqMktAcct.data.size
      omega)).symm
  have hRdH0 : PortfolioHeader.read b.sPre fData = H0 :=
    (PortfolioHeader.readBytes_eq_read_pre b (rfl : b.nonDup ⟨2, by decide⟩ = true) (by
      change PortfolioHeader.size.toNat ≤ liq0PflAcct.data.size
      have : PortfolioHeader.size.toNat ≤ PflOff.size.toNat := by decide
      omega)).symm
  have hRdL0 : ∀ j : Nat, j < 8 → Leg.read b.sPre (legPtrAt fData (UInt64.ofNat j)) = legAt liq0PflAcct.data j :=
    fun j hj => (legAt_eq_read_pre b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj).symm
  have hRdL00 : Leg.read b.sPre (legPtrAt fData 0) = L0 := hRdL0 0 (by decide)
  have hCtx0 : Ctx b.sPre b.sPre dData mData fData (legPtrAt fData 0) D0 M0 H0 L0 :=
    ⟨hRdD0, hRdM0, hRdH0, hRdL00, MemStackOr.refl _ _⟩
  have f0 := S.facts 0 (by decide)
  have f1 := S.facts 1 (by decide)
  have f2 := S.facts 2 (by decide)
  have f3 := S.facts 3 (by decide)
  have f4 := S.facts 4 (by decide)
  have f5 := S.facts 5 (by decide)
  have f6 := S.facts 6 (by decide)
  have fk0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = liqDexK := f0.key
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key
  have fk2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = liqPflK := f2.key
  have fk3 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)) = liqDestK := f3.key
  have fk4 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = liqMintK := f4.key
  have fk5 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 5)) = liqVaultK := f5.key
  have fk6 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 6)) = splTokenProgId := f6.key
  have fo4 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 4)) = splTokenProgId := f4.owner
  have fo5 : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 5)) = splTokenProgId := f5.owner
  have hdPtrEq : AccountView.dataPtr (b.slotPtr 0) = dData := rfl
  have hmPtrEq : AccountView.dataPtr (b.slotPtr 1) = mData := rfl
  have hfPtrEq : AccountView.dataPtr (b.slotPtr 2) = fData := rfl
  have hStDsl : checkLiqStateDsl (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok 0 b.sPre := by
    have hC := checkLiqStateDsl_fwd
      (f0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl))
      (f1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl))
      (f2.writable_ne (S.metaWritable ⟨2, by decide⟩ rfl))
      (f0.owned rfl)
      (by rw [f0.dataLen]
          change UInt64.ofNat liq0DexAcct.data.size = Dex.size
          rw [hSzD]
          rfl)
      (by change (Dex.read b.sPre dData).magic = MAGIC_DEX
          rw [hRdD0]
          exact hDMag)
      (f1.owned rfl)
      (by rw [f1.dataLen]
          change UInt64.ofNat mkLiqMktAcct.data.size = Market.size
          rw [hSzM]
          rfl)
      (by change (Market.read b.sPre mData).magic = MAGIC_MARKET
          rw [hRdM0]
          exact hMMag)
      (f2.owned rfl)
      (by rw [f2.dataLen]
          change UInt64.ofNat liq0PflAcct.data.size = PflOff.size
          rw [hSzP]
          rfl)
      (by change (PortfolioHeader.read b.sPre fData).magic = MAGIC_PORTFOLIO
          rw [hRdH0]
          exact hPMag)
      (by rw [fk0, fk1]
          decide)
      (by rw [fk0, fk2]
          decide)
      (by rw [fk1, fk2]
          decide)
      (by change (Market.read b.sPre mData).dex = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0))
          rw [hRdM0, fk0]
          exact hMDex)
      (by change (PortfolioHeader.read b.sPre fData).dex = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0))
          rw [hRdH0, fk0]
          exact hPDex)
      (by rw [hmPtrEq]
          have h := (congrArg Market.status hRdM0).trans hMSt
          simpa [Market.read] using h)
    have hMid0 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + Market.marketIdOff) = 0 := by
      rw [hmPtrEq]
      have h := (congrArg Market.marketId hRdM0).trans hMid
      simpa [Market.read] using h
    rwa [hMid0] at hC
  have hCust : checkLiqCustodyDsl (b.slotPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) b.sPre =
      .ok () b.sPre :=
    checkLiqCustodyDsl_fwd fk6
      (by rw [hdPtrEq]
          have h := (congrArg Dex.quoteMint hRdD0).trans (hDMint.trans fk4.symm)
          simpa [Dex.read] using h)
      (by rw [hdPtrEq]
          have h := (congrArg Dex.vaultPda hRdD0).trans (hDVault.trans fk5.symm)
          simpa [Dex.read] using h)
      (by rw [fo4, fk6])
      (by rw [fo5, fk6])
      (by rw [fk3, fk5]
          decide)
  have hRoomPre : StackRoom b.sPre 256 := ⟨by change 256 ≤ STACK_MEM_HI.toNat
                                              decide, Nat.le_refl _⟩
  obtain ⟨slotV, sClk, hClkCert, hSlotEq, hSpClk⟩ :=
    TxForward.fwd_getClockSlot b.sPre (hRoomPre.mono (by decide)) (by
      change STACK_MEM_HI.toNat % 8 = 0
      decide)
  have hSlot2 : slotV = 2 := hSlotEq
  subst hSlot2
  have hClk : Kernels.getClockSlot b.sPre = .ok 2 sClk := clock_eq hClkCert.run
  have hCtxClk := hCtx0.stackOnly (hPf.leg (i := 0) (by decide)) hClkCert.mem
  have hOrac : checkOracleFresh mData 2 sClk = .ok () sClk := by
    unfold checkOracleFresh
    have gLast : Market.get_lastOracleSlot mData sClk = .ok 1 sClk := by
      change SvmStep.ok (Market.read sClk mData).lastOracleSlot sClk = _
      rw [hCtxClk.rm, hLast]
    have gMax : Market.get_maxStaleness mData sClk = .ok 10 sClk := by
      change SvmStep.ok (Market.read sClk mData).maxStaleness sClk = _
      rw [hCtxClk.rm, hMaxSt]
    rw [bind_ok gLast, bind_ok gMax, ite_eq_left (by decide),
      require_succeeds _ _ sClk (by decide)]
  have hFind0 : findLegLoop fData 0 0 sClk = .ok 0 sClk :=
    findLegLoop_fwd fData 0 0 sClk (by decide) ⟨by
      rw [hCtxClk.rl, hLAct]
      decide, by
      rw [hCtxClk.rl]
      exact hLMid⟩ (by
        intro j _ hj0
        have : (0 : UInt64).toNat = 0 := rfl
        omega)
  have hClkSlot1Key : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := by
    have hInfo1 := b.slot_info (i := ⟨1, by decide⟩) rfl
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by
        have h2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
        omega)
    have hEq : readPubkey sClk (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) :=
      readPubkey_eq_of_mem_agree (by
        have h2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
            ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
        change (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hClkCert.mem x fun hW => hW.elim
          (fun hSt => by
            have h1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := hInfo1.1
            have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            unfold inSpanNat at hx
            change (b.slotPtr 1 + ABI.accKeyOffset).toNat ≤ x.toNat ∧ _ at hx
            omega)
          False.elim
    exact hEq.trans fk1
  have hReqMkt : Leg.require_market (legPtrAt fData 0) (AccountView.keyPtr (b.slotPtr 1)) PErr.marketMismatch sClk =
      .ok () sClk :=
    (requireKeyEq_ok_iff ..).mpr ⟨by
      change (Leg.read sClk (legPtrAt fData 0)).market = readPubkey sClk (AccountView.keyPtr (b.slotPtr 1))
      rw [hCtxClk.rl, hClkSlot1Key]
      exact hLMkt, rfl⟩
  obtain ⟨hFit1, _⟩ := liq0_sync_fits
  have hRoomClk : StackRoom sClk 40 := (room_sub40 hRoomPre hSpClk).mono (by decide)
  obtain ⟨sSet, hSet, hStepSet, hCtxSet⟩ := settle_mode0_fwd hPf hCtxClk hRoomClk
    hMSt hBuf hKL hLSide hLRaw hLEk hLPnl hPCap hLLock hFit1
  have hSpSet : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := hStepSet.1
    have h2 := hStepSet.2
    have hPreSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hHi : STACK_MEM_HI.toNat ≥ 4000 := by decide
    have hClkN : sClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
      rw [hSpClk, hPreSp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
    exact ⟨by omega, Nat.le_trans h2 (by omega)⟩
  exact ⟨sClk, sSet, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt, hSet, hCtxClk, hCtxSet, hSpSet⟩

private theorem liq0_stage2_fresh
    (S : LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid)
    {sSet : SvmState}
    (hCtxSet :
      let b := S.slots
      let D0 := Dex.readBytes liq0DexAcct.data
      let M0 := Market.readBytes mkLiqMktAcct.data
      let H0 := PortfolioHeader.readBytes liq0PflAcct.data
      let L0 := legAt liq0PflAcct.data 0
      let M1 : Market := { M0 with status := STATUS_WINDDOWN }
      let L1 : Leg := { L0 with entryK := K_ZERO }
      Ctx b.sPre sSet (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        D0 M1 (refHdr H0 L1 M1) (refLeg H0 L1 M1 2))
    (hSpSet : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let b := S.slots
    let mktArr := sSet.stackSp - 8
    let fc := mktArr - 40
    let D0 := Dex.readBytes liq0DexAcct.data
    let M0 := Market.readBytes mkLiqMktAcct.data
    let H0 := PortfolioHeader.readBytes liq0PflAcct.data
    let L0 := legAt liq0PflAcct.data 0
    let M1 : Market := { M0 with status := STATUS_WINDDOWN }
    let L1 : Leg := { L0 with entryK := K_ZERO }
    ∃ sFc1 sFc,
      stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr } ∧
      storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () sFc1 ∧
      stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc } ∧
      (∀ {α : Type} (k : SolanaM α),
        (do
          storeU64 fc 0 b.progIdPtr
          storeU64 fc 8 mktArr
          storeU64 fc 16 1
          storeU64 fc 24 0
          storeU64 fc 32 0
          k) { sFc1 with stackSp := fc } = k sFc) ∧
      checkAllLegsFreshLoop (b.dataPtr 2) fc 2 0 false sFc = .ok () sFc ∧
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        D0 M1 (refHdr H0 L1 M1) (refLeg H0 L1 M1 2) ∧
      sFc.stackSp = fc := by
  let b := S.slots
  obtain ⟨hSzD, hSzM, hSzP, _, _, _, hMMag, _, _, _, hMark, hLast, _, hImB, hMmB, _,
    hOiL, _, hRawL, _, _, _, hKL, _, _, hMinMm, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hLTail⟩ := liq0_data_props
  obtain ⟨_, _, hL1Side, hL1Raw, hL1Ek, hL1Bk, hL1Mm, hL1Im, hL1Slot, _, _, hL1Mkt, _, _⟩ := liq0_sync_fits
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  have hmPtrEq : AccountView.dataPtr (b.slotPtr 1) = mData := rfl
  have f1 := S.facts 1 (by decide)
  have fk1 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := f1.key
  have hRdL0 : ∀ j : Nat, j < 8 → Leg.read b.sPre (legPtrAt fData (UInt64.ofNat j)) = legAt liq0PflAcct.data j :=
    fun j hj => (legAt_eq_read_pre b (i := ⟨2, by decide⟩) rfl hPf.vp hSzP hj).symm
  have hStF := setup_fresh_stack (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr) hSpSet
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  obtain ⟨sFc1, hFc1Def⟩ : ∃ u,
      ({ sSet with stackSp := mktArr } : SvmState).writeU64 mktArr (b.slotPtr 1) = u := ⟨_, rfl⟩
  let sFc2 := ({ sFc1 with stackSp := fc } : SvmState)
  obtain ⟨sFc, hFcDef⟩ : ∃ u,
      ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
        (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0 = u := ⟨_, rfl⟩
  have hStF' := hStF
  dsimp only [mktArr, fc, sFc2] at hStF' hFcDef
  rw [hFc1Def] at hStF'
  rw [hFcDef] at hStF'
  have hCtxFc := hCtxSet.stackOnly (hPf.leg (i := 0) (by decide)) hStF'.2.2.2.2.2.1
  have hWallSub (x : Ptr) (hx : Wall dData mData fData (legPtrAt fData 0) x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  have hHdrAgree (i : Fin liq0Metas.length) :
      ∀ x, inSpanNat (b.slotPtr i.val) 88 x → sFc.mem x = b.sPre.mem x := fun x hx => by
    have hInfoI := b.slot_info (i := i) rfl
    refine hCtxFc.w x fun hW => hW.elim
      (fun hSt => by
        have := hInfoI.1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSpanNat at hx
        omega)
      (fun hWall => by
        obtain ⟨j, _, _, hInJ⟩ := hWallSub x hWall
        have hP88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 := by
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have := (b.slot_info (i := j) rfl).2.1
          exact u64_add_toNat_noWrap (by omega)
        by_cases hEq : j = i
        · subst hEq
          unfold inSpanNat at hx hInJ
          change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧ _ at hInJ
          omega
        · have hInFullI : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq0Chain liq0Metas []) i.val)
              (liq0Chain.acctOrEmpty (liq0Metas[i.val]'i.isLt).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq0Chain liq0Metas []) i.val = b.slotPtr i.val := rfl
            have hEqSz : (liq0Chain.acctOrEmpty (liq0Metas[i.val]'i.isLt).key).data.size = (b.acct i).data.size := rfl
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpanNat at hx
            omega
          have hInFullJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs liq0Chain liq0Metas []) j.val)
              (liq0Chain.acctOrEmpty (liq0Metas[j.val]'j.isLt).key).data.size x := by
            have hEqS : accPtr ACC_MEM_LO (txAccSpecs liq0Chain liq0Metas []) j.val = b.slotPtr j.val := rfl
            have hEqSz : (liq0Chain.acctOrEmpty (liq0Metas[j.val]'j.isLt).key).data.size = (b.acct j).data.size := rfl
            have hD : b.dataPtr j.val = b.slotPtr j.val + 88 := rfl
            unfold inSlotFull inSpanNat
            rw [hEqS, hEqSz]
            unfold inSpanNat at hInJ
            rw [hD, hP88] at hInJ
            omega
          exact inSlotFull_disjoint_of_ne liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid b.hB
            j.isLt i.isLt (fun e => hEq (Fin.ext e)) (b.hNonDup j rfl) (b.hNonDup i rfl) hInFullI hInFullJ)
  have hPidAgree : readPubkey sFc b.progIdPtr = readPubkey b.sPre b.progIdPtr := by
    have hInfoP : (b.slotPtr 0).toNat + 88 + (b.acct ⟨0, by decide⟩).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ b.progIdPtr.toNat ∧
        b.progIdPtr.toNat + 32 < 2 ^ 64 := b.disj_progId (i := ⟨0, by decide⟩) rfl
    refine readPubkey_eq_of_mem_agree (Nat.le_of_lt hInfoP.2) fun x hx =>
      hCtxFc.w x fun hW => hW.elim
        (fun hSt => by
          have hSep : STACK_MEM_HI.toNat ≤ (b.slotPtr 0).toNat :=
            Nat.le_of_lt (b.disj_stack (i := ⟨0, by decide⟩) rfl).1
          unfold inSpanNat at hx
          omega)
        (fun hWall => by
          obtain ⟨j, _, hNdJ, hInJ⟩ := hWallSub x hWall
          have hDj := b.disj_progId hNdJ
          have hInfoJ := b.slot_info hNdJ
          have h88 : (88 : UInt64).toNat = 88 := rfl
          have hA88 : (b.slotPtr j.val + 88).toNat = (b.slotPtr j.val).toNat + 88 :=
            u64_add_toNat_noWrap (by omega)
          unfold inSpanNat at hInJ hx
          change (b.slotPtr j.val + 88).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr j.val + 88).toNat +
              ((b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat) at hInJ
          omega)
  have hInfo1 := b.slot_info (i := ⟨1, by decide⟩) rfl
  have hInfo1_2 : (b.slotPtr 1).toNat + 88 + (b.acct ⟨1, by decide⟩).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo1.2.1
  have hMktKeyFc : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) = liqMktK := by
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hAdd : (b.slotPtr 1 + ABI.accKeyOffset).toNat = (b.slotPtr 1).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hEq : readPubkey sFc (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) :=
      readPubkey_eq_of_mem_agree (by
        change (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hHdrAgree ⟨1, by decide⟩ x (by
          unfold inSpanNat at hx ⊢
          change (b.slotPtr 1 + ABI.accKeyOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr 1 + ABI.accKeyOffset).toNat + 32 at hx
          change (b.slotPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 88
          omega)
    exact hEq.trans fk1
  have hMktOwnFc : readPubkey sFc (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey sFc b.progIdPtr := by
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have hAdd : (b.slotPtr 1 + ABI.accOwnerOffset).toNat = (b.slotPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by omega)
    have hEq : readPubkey sFc (AccountView.ownerPtr (b.slotPtr 1)) =
        readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) :=
      readPubkey_eq_of_mem_agree (by
        change (b.slotPtr 1 + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64
        omega) fun x hx => hHdrAgree ⟨1, by decide⟩ x (by
          unfold inSpanNat at hx ⊢
          change (b.slotPtr 1 + ABI.accOwnerOffset).toNat ≤ x.toNat ∧
            x.toNat < (b.slotPtr 1 + ABI.accOwnerOffset).toNat + 32 at hx
          change (b.slotPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 88
          omega)
    rw [hEq, hPidAgree]
    exact f1.owned rfl
  have hMktLenFc : sFc.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = Market.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hAdd : (b.slotPtr 1 + ABI.accDataLenOffset).toNat = (b.slotPtr 1).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    have hEq : sFc.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by omega) fun x hx => hHdrAgree ⟨1, by decide⟩ x (by
          unfold inSpanNat at hx ⊢
          change (b.slotPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 88
          omega)
    rw [hEq, f1.dataLen]
    change UInt64.ofNat mkLiqMktAcct.data.size = Market.size
    rw [hSzM]
    rfl
  have hTailInactive : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 → (Leg.read sFc (legPtrAt fData j)).active = 0 := by
    intro j hj1 hj8
    have hVpf : SpanValid fData PflOff.size := hPf.vp
    have hVlj : SpanValid (legPtrAt fData j) Leg.size := legSpanValid hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
    have hEqJ : (Leg.read sFc (legPtrAt fData j)).active = (Leg.read b.sPre (legPtrAt fData j)).active := by
      refine hCtxFc.w (legPtrAt fData j + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have h1 : STACK_MEM_HI.toNat ≤ (legPtrAt fData j).toNat := hVlj.1
          have h0 : Leg.activeOff = 0 := rfl
          rw [h0, UInt64.add_zero] at hSt
          omega)
        (fun hWall => by
          have hInJ : inSpan (legPtrAt fData j) Leg.size (legPtrAt fData j + Leg.activeOff) := by
            have h0 : Leg.activeOff.toNat = 0 := rfl
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan
            rw [UInt64.add_zero]
            omega
          have hInP := leg_in_pfl hPf hj8 hInJ
          rcases hWall with hD | hM | hH | hL0
          · exact not_inSpan_of_spansDisjoint hPf.dp hInP (inFieldSpans_inSpan hPf.vd (by decide) hD)
          · exact not_inSpan_of_spansDisjoint hPf.mp hInP (inFieldSpans_inSpan hPf.vm (by decide) hM)
          · have hVh : SpanValid fData PortfolioHeader.size := legLayout.hdrSpan_valid hVpf
            have hHdr := inFieldSpans_inSpan hVh (by decide) hH
            have hLpJ : (legPtrAt fData j).toNat = fData.toNat + 144 + j.toNat * 104 :=
              legPtrAt_toNat hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hH144 : PortfolioHeader.size.toNat = 144 := by decide
            unfold inSpan at hHdr
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hHdr
            omega
          · have hLp0 : (legPtrAt fData 0).toNat = fData.toNat + 144 + (0 : UInt64).toNat * 104 :=
              legPtrAt_toNat hVpf (by decide : (0 : UInt64) < MAX_LEGS)
            have hLpJ : (legPtrAt fData j).toNat = fData.toNat + 144 + j.toNat * 104 :=
              legPtrAt_toNat hVpf (UInt64.lt_iff_toNat_lt.mpr hj8)
            have hL0S := inFieldSpans_inSpan (legSpanValid hVpf (by decide : (0 : UInt64) < MAX_LEGS))
              (by decide) hL0
            have h0N : (0 : UInt64).toNat = 0 := rfl
            have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
            have hLeg : Leg.size.toNat = 104 := by decide
            unfold inSpan at hL0S
            have h0 : Leg.activeOff = 0 := rfl
            rw [h0, UInt64.add_zero] at hL0S
            omega)
    have hJ : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have hPreJ := hRdL0 j.toNat hj8
    rw [hJ] at hPreJ
    rw [hEqJ, hPreJ]
    have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
    have hIdx : j.toNat = (j.toNat - 1) + 1 := by omega
    rw [hIdx]
    exact hLTail ⟨j.toNat - 1, by omega⟩
  have hVer0 := verifyLegFresh_std_fwd (p := fData) (mkt := b.slotPtr 1) (pidPtr := b.progIdPtr) (fc := fc)
    (s := sFc) (rl := false) (rawB := 2_000_000) (expMm := 1_000_000) (expIm := 2_000_000)
    hStF'.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.2.1 hStF'.2.2.2.2.2.2.2.2.2
    (fun e => by
      have := (b.slot_info (i := ⟨1, by decide⟩) rfl).1
      have : (0 : UInt64).toNat = 0 := rfl
      have : 0 < ACC_MEM_LO.toNat := by decide
      rw [e] at *
      omega)
    (by rw [hMktKeyFc]
        change liqMktK = (Leg.read sFc (legPtrAt fData 0)).market
        rw [hCtxFc.rl, hL1Mkt])
    hMktOwnFc hMktLenFc
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMMag)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hLast)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hKL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hOiL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hRawL)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMark)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMmB)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hImB)
    (by rw [hmPtrEq, hCtxFc.rm]
        exact hMinMm)
    (by rw [hCtxFc.rl]
        exact hL1Side)
    (by rw [hCtxFc.rl]
        exact hL1Ek)
    (by rw [hCtxFc.rl]
        exact hL1Bk)
    (by rw [hCtxFc.rl]
        exact hL1Raw)
    (by rw [hCtxFc.rl]
        exact hL1Mm)
    (by rw [hCtxFc.rl]
        exact hL1Im)
    (.inl ⟨rfl, rfl, rfl⟩)
  have hSlotFc : (Leg.read sFc (legPtrAt fData 0)).lastRefreshSlot = 2 := by
    rw [hCtxFc.rl]
    exact hL1Slot
  have hFresh := freshLoop_one_fresh_fwd hStF'.2.2.2.1 hSlotFc
    (fun h => by cases h) hVer0 hTailInactive
  have hStoreMkt : storeU64 mktArr 0 (b.slotPtr 1) { sSet with stackSp := mktArr } = .ok () sFc1 := by
    unfold storeU64 rawStoreU64
    rw [UInt64.add_zero, hFc1Def]
  have hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 b.progIdPtr
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) sFc2 = k sFc := by
    intro α k
    have hW0 : storeU64 fc 0 b.progIdPtr sFc2 = .ok () (sFc2.writeU64 (fc + 0) b.progIdPtr) := rfl
    have hW1 : storeU64 fc 8 mktArr (sFc2.writeU64 (fc + 0) b.progIdPtr) =
        .ok () ((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) := rfl
    have hW2 : storeU64 fc 16 1 ((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr) =
        .ok () (((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) := rfl
    have hW3 : storeU64 fc 24 0
        (((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64 (fc + 16) 1) =
        .ok () ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) := rfl
    have hW4 : storeU64 fc 32 0
        ((((sFc2.writeU64 (fc + 0) b.progIdPtr).writeU64 (fc + 8) mktArr).writeU64
          (fc + 16) 1).writeU64 (fc + 24) 0) = .ok () sFc := by
      unfold storeU64 rawStoreU64
      exact congrArg (SvmStep.ok ()) hFcDef
    rw [bind_ok hW0, bind_ok hW1, bind_ok hW2, bind_ok hW3, bind_ok hW4]
  exact ⟨sFc1, sFc, hStF'.1, hStoreMkt, hStF'.2.1, hStore5, hFresh, hCtxFc, hStF'.2.2.1⟩

private theorem liq0_stage3_close
    (S : LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid)
    {sSet sFc : SvmState}
    (hSpSet : sSet.stackSp.toNat ≥ 600 ∧ sSet.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpFc : sFc.stackSp = (sSet.stackSp - 8) - 40)
    (hCtxFc :
      let b := S.slots
      let D0 := Dex.readBytes liq0DexAcct.data
      let M0 := Market.readBytes mkLiqMktAcct.data
      let H0 := PortfolioHeader.readBytes liq0PflAcct.data
      let L0 := legAt liq0PflAcct.data 0
      let M1 : Market := { M0 with status := STATUS_WINDDOWN }
      let L1 : Leg := { L0 with entryK := K_ZERO }
      Ctx b.sPre sFc (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
        D0 M1 (refHdr H0 L1 M1) (refLeg H0 L1 M1 2)) :
    let b := S.slots
    let mData := b.dataPtr 1
    let fData := b.dataPtr 2
    ∃ sCl sDeb sPost,
      closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff
        2_000_000 true sFc = .ok () sCl ∧
      debitLegRaw mData fData 0 2_000_000 2 sCl = .ok () sDeb ∧
      freeLegIfEmpty fData 0 sDeb = .ok () sPost ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      (Market.read sPost mData).oiLong = 0 ∧
      (Leg.read sPost (legPtrAt fData 0)).rawBasis = 0 := by
  let b := S.slots
  obtain ⟨hSzD, hSzM, hSzP, _, _, _, _, _, _, _, _, _, _, _, _, _, hOiL, _, hRawL, _, _, _,
    _, _, hActL, _⟩ := liq0_data_props
  obtain ⟨_, hFit2, _, _, _, _, _, _, _, _, _, _, _, hDebRaw0⟩ := liq0_sync_fits
  have hPf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
    bundle_pframe b (by decide) rfl rfl rfl hSzD hSzM hSzP
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let M0 := Market.readBytes mkLiqMktAcct.data
  let mktArr := sSet.stackSp - 8
  let fc := mktArr - 40
  have hWallSub (x : Ptr) (hx : Wall dData mData fData (legPtrAt fData 0) x) :
      b.inDirtyDataSlots [0, 1, 2] x :=
    wall_sub_dirty b (by decide) rfl rfl rfl hSzD hSzM hSzP hPf
      (dirty := [0, 1, 2]) (by simp) (by simp) (by simp) hx
  obtain ⟨sCl, hCl, hSpCl, hCtxCl⟩ := closeSingleLegSide_mode0_fwd hPf hCtxFc hOiL hRawL
  have hRoomCl : StackRoom sCl 40 := by
    unfold StackRoom
    rw [hSpCl, hSpFc]
    change 40 ≤ fc.toNat ∧ fc.toNat ≤ STACK_MEM_HI.toNat
    have hFcNat : fc.toNat = sSet.stackSp.toNat - 48 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hMA : mktArr.toNat = sSet.stackSp.toNat - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMA, h40]
      omega
    exact ⟨by omega, by omega⟩
  obtain ⟨sDeb, hDeb, _, hCtxDeb⟩ := debitLegRaw_fwd hPf (i := 0) (by decide) 2 2_000_000 hCtxCl hRoomCl
    (fun _ => by
      change 1 ≤ M0.activeLegs.toNat
      rw [hActL]
      decide) hFit2
  obtain ⟨sPost, hFree, hRel⟩ := freeLegIfEmpty_fwd hPf 0 (by decide) sDeb
  have hRawPost : (Leg.read sPost (legPtrAt fData 0)).rawBasis = 0 := by
    by_cases hr : Kernels.Specs.releasable (Leg.read sDeb (legPtrAt fData 0))
    · rw [hRel.clear hr]
      rfl
    · rw [hRel.keep hr, hCtxDeb.rl]
      exact hDebRaw0
  have hPostMso : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) := by
    have hDebMso : MemStackOr b.sPre sDeb (b.inDirtyDataSlots [0, 1, 2]) :=
      hCtxDeb.w.weaken fun _ hx => hWallSub _ hx
    have hRelMso : MemStackOr sDeb sPost (b.inDirtyDataSlots [0, 1, 2]) := fun x hx =>
      hRel.memory x fun hInL => hx (.inr ⟨⟨2, by decide⟩, by simp, rfl, by
        have hInP : inSpan fData PflOff.size x := leg_in_pfl hPf (by decide) hInL
        unfold inSpan at hInP
        unfold inSpanNat
        change fData.toNat ≤ x.toNat ∧
          x.toNat < fData.toNat + (liq0PflAcct.data.size + ABI.maxPermittedDataIncrease.toNat)
        rw [hSzP]
        omega⟩)
    exact hDebMso.trans_same hRelMso
  have hOiPost : (Market.read sPost mData).oiLong = 0 := by
    have hSpOi := sub_span_valid hPf.vm (off := Market.oiLongOff) (len := 8) (by decide)
    have hEqOi : sPost.readU64 (mData + Market.oiLongOff) = sDeb.readU64 (mData + Market.oiLongOff) :=
      readU64_eq_of_mem_agree (Nat.le_of_lt hSpOi.2) fun x hx =>
        hRel.memory x fun hInL => by
          have hInM : inSpan mData Market.size x := by
            have h2 : mData.toNat + Market.size.toNat < 2 ^ 64 := hPf.vm.2
            have hFit : Market.oiLongOff.toNat + 8 ≤ Market.size.toNat := by decide
            have hA : (mData + Market.oiLongOff).toNat = mData.toNat + Market.oiLongOff.toNat :=
              u64_add_toNat_noWrap (by omega)
            unfold inSpanNat at hx
            unfold inSpan
            omega
          exact not_inSpan_of_spansDisjoint hPf.mp (leg_in_pfl hPf (by decide) hInL) hInM
    change sPost.readU64 (mData + Market.oiLongOff) = 0
    rw [hEqOi]
    change (Market.read sDeb mData).oiLong = 0
    exact (congrArg Market.oiLong hCtxDeb.rm).trans
      ((debitMkt_oiLong _ _ _).trans (mk_oiLong_eq _ _ _ _))
  exact ⟨sCl, sDeb, sPost, hCl, hDeb, hFree, hPostMso, hOiPost, hRawPost⟩

private theorem handleLiquidateDsl_mode0_fwd
    {input dex mkt pfl liqTok mint vault tokProg pid mktArr fc : Ptr} {ix : LeanSVM.ByteSlice}
    {sPre sClk sSet sFc1 sFc sCl sDeb sPost : SvmState}
    (hUnp : unpackLiq7Flat input sPre = .ok (dex, mkt, pfl, liqTok, mint, vault, tokProg, ix, pid) sPre)
    (hNum : Input.numAccounts input sPre = .ok 7 sPre)
    (hMode : loadOptU8 ix.ptr ix.len 1 sPre = .ok 0 sPre)
    (hReqQ : loadOptU64 ix.ptr ix.len 2 sPre = .ok 0 sPre)
    (hStDsl : checkLiqStateDsl dex mkt pfl pid sPre = .ok 0 sPre)
    (hCust : checkLiqCustodyDsl dex liqTok mint vault tokProg sPre = .ok () sPre)
    (hClk : Kernels.getClockSlot sPre = .ok 2 sClk)
    (hOrac : checkOracleFresh (AccountView.dataPtr mkt) 2 sClk = .ok () sClk)
    (hFind0 : findLegLoop (AccountView.dataPtr pfl) 0 0 sClk = .ok 0 sClk)
    (hReqMkt : Leg.require_market (legPtrAt (AccountView.dataPtr pfl) 0)
      (AccountView.keyPtr mkt) PErr.marketMismatch sClk = .ok () sClk)
    (gSide0 : Leg.get_side (legPtrAt (AccountView.dataPtr pfl) 0) sClk = .ok SIDE_LONG sClk)
    (gRaw0 : Leg.get_rawBasis (legPtrAt (AccountView.dataPtr pfl) 0) sClk = .ok 2_000_000 sClk)
    (gOi0 : loadU64 (AccountView.dataPtr mkt)
      (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sClk =
      .ok 2_000_000 sClk)
    (hSet : settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr pfl) 0 2 ((0 : UInt8) == 0) sClk = .ok 200_000 sSet)
    (gCap1 : PortfolioHeader.get_capital (AccountView.dataPtr pfl) sSet = .ok 0 sSet)
    (gLk1 : Leg.get_lockedMm (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 0 sSet)
    (gMm1 : Leg.get_cachedMm (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 1_000_000 sSet)
    (gPnl1 : Leg.get_posPnl (legPtrAt (AccountView.dataPtr pfl) 0) sSet = .ok 0 sSet)
    (hAlloc8 : stackAlloc 8 sSet = .ok mktArr { sSet with stackSp := mktArr })
    (hStoreMkt : storeU64 mktArr 0 mkt { sSet with stackSp := mktArr } = .ok () sFc1)
    (hAlloc40 : stackAlloc 40 sFc1 = .ok fc { sFc1 with stackSp := fc })
    (hStore5 : ∀ {α : Type} (k : SolanaM α),
      (do
        storeU64 fc 0 pid
        storeU64 fc 8 mktArr
        storeU64 fc 16 1
        storeU64 fc 24 0
        storeU64 fc 32 0
        k) { sFc1 with stackSp := fc } = k sFc)
    (hFresh : checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc 2 0 false sFc = .ok () sFc)
    (hAdd1 : checkedAdd64 0 0 sFc = .ok 0 sFc)
    (gMarkF : Market.get_markPrice (AccountView.dataPtr mkt) sFc = .ok 10_000_000 sFc)
    (gEffF : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc)
    (gNotF : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc)
    (gFeeF : Market.get_liqFeeBps (AccountView.dataPtr mkt) sFc = .ok 0 sFc)
    (gMaxF : Math.mulDiv64 20_000_000 0 BPS_DEN sFc = .ok 0 sFc)
    (gStF : Market.get_status (AccountView.dataPtr mkt) sFc = .ok STATUS_WINDDOWN sFc)
    (hCl : closeSingleLegSide (AccountView.dataPtr mkt) Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff 2_000_000 true sFc = .ok () sCl)
    (hDeb : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 2_000_000 2 sCl =
      .ok () sDeb)
    (hFree : freeLegIfEmpty (AccountView.dataPtr pfl) 0 sDeb = .ok () sPost) :
    handleLiquidateDsl input sPre = .ok () sPost := by
  unfold handleLiquidateDsl
  apply step_ok hUnp
  dsimp (config := { zeta := false }) only
  apply step_ok hNum
  apply step_ok hMode
  apply step_ok (require_succeeds _ _ sPre (by decide))
  apply step_ok hReqQ
  apply step_ok hStDsl
  apply step_ok hCust
  apply step_ok hClk
  apply step_ok hOrac
  apply step_ok hFind0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok hReqMkt
  apply step_ok gSide0
  apply step_ok gRaw0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok gOi0
  apply step_ok (require_succeeds _ _ sClk (by decide))
  apply step_ok hSet
  apply step_ok gCap1
  apply step_ok gLk1
  apply step_ok gMm1
  apply step_ok gPnl1
  apply step_ok hAlloc8
  apply step_ok hStoreMkt
  apply if_false_ok (by decide)
  apply if_neg_ok (by decide)
  apply step_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) sFc1 = .ok 0 sFc1)
  apply step_ok (rfl : (Pure.pure ((0 : UInt64), (0 : UInt64)) : SolanaM (UInt64 × UInt64)) sFc1 =
    .ok (0, 0) sFc1)
  dsimp (config := { zeta := false }) only
  apply step_ok hAlloc40
  refine (hStore5 _).trans ?_
  apply step_ok hFresh
  apply step_ok hAdd1
  apply step_ok hAdd1
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok (require_succeeds _ _ sFc (by decide))
  apply step_ok gMarkF
  have hRc : (if (decide ((200000 : UInt64) > 0) || ((0 : UInt64) == 0 && (0 : UInt64) == 0) ||
      (0 : UInt64) == 0 || decide ((0 : UInt64) ≥ 2000000)) = true then (2000000 : UInt64) else 0) =
      2_000_000 := by decide
  have gEffF' : sideEffQty (AccountView.dataPtr mkt) SIDE_LONG _ sFc = .ok 2_000_000 sFc :=
    hRc.symm ▸ gEffF
  apply step_ok gEffF'
  apply step_ok gNotF
  apply step_ok gFeeF
  apply step_ok gMaxF
  apply if_neg_ok (by decide)
  apply if_neg_ok (by decide)
  apply if_false_ok (by decide)
  apply step_ok gStF
  apply if_true_ok (by decide)
  apply if_true_ok (by decide)
  have hCl' : closeSingleLegSide (AccountView.dataPtr mkt) Market.oiLongOff Market.rawBasisLongOff
      Market.adlLongOff _ true sFc = .ok () sCl := hRc.symm ▸ hCl
  have hDeb' : debitLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) 0 _ 2 sCl =
      .ok () sDeb := hRc.symm ▸ hDeb
  apply step_ok hCl'
  apply step_ok hDeb'
  exact hFree

theorem route_op12 (s : SvmState) :
    Percolator.Verify.TypedChainComposition.route IxOp.liquidate ACC_MEM_LO s =
      handleLiquidateDsl ACC_MEM_LO s := rfl

private theorem liq0_exec
    (S : LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid) :
    let b := S.slots
    ∃ sPost,
      Percolator.Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) ∧
      (Market.read sPost (b.dataPtr 1)).oiLong = 0 ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis = 0 := by
  let b := S.slots
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMark, _, _, _, _, hFeeB, hOiL, _, hRawL, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hLSide, _, _, _, hLRaw, _⟩ := liq0_data_props
  obtain ⟨_, _, _, _, _, _, hL1Mm, _, _, hL1Lock, hL1Pnl, _, hH1Cap, _⟩ := liq0_sync_fits
  let dData := b.dataPtr 0
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  let M0 := Market.readBytes mkLiqMktAcct.data
  obtain ⟨sClk, sSet, hStDsl, hCust, hClk, hOrac, hFind0, hReqMkt, hSet, hCtxClk, hCtxSet, hSpSet⟩ :=
    liq0_stage1_settle S
  obtain ⟨sFc1, sFc, hAlloc8, hStoreMkt, hAlloc40, hStore5, hFresh, hCtxFc, hSpFc⟩ :=
    liq0_stage2_fresh S hCtxSet hSpSet
  obtain ⟨sCl, sDeb, sPost, hCl, hDeb, hFree, hPostMso, hOiPost, hRawPost⟩ :=
    liq0_stage3_close S hSpSet hSpFc hCtxFc
  refine ⟨sPost, ?_, hPostMso, hOiPost, hRawPost⟩
  have hOp12 : byteArrayRead (liquidateIx 0 0) 0 = IxOp.liquidate := by decide
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO b.sPre = handleLiquidateDsl ACC_MEM_LO b.sPre := by
    have hR := dispatch_route S (by decide)
    rw [hOp12] at hR
    exact hR.trans (route_op12 _)
  rw [hDisp]
  have hUnp := unpackLiq7Flat_fwd S (by decide)
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok 7 b.sPre :=
    (rawLoadU64_ok_iff ..).mpr ⟨b.validInput.numAccsEq.symm, rfl⟩
  have hMode : loadOptU8 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 1 b.sPre = .ok 0 b.sPre :=
    loadOptU8_1_fwd S (by decide)
  have hReqQ : loadOptU64 (TxBuilderAuto.ixSlice b).ptr (TxBuilderAuto.ixSlice b).len 2 b.sPre = .ok 0 b.sPre :=
    loadOptU64_2_fwd S (by decide)
  have gSide0 : Leg.get_side (legPtrAt fData 0) sClk = .ok SIDE_LONG sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).side sClk = _
    rw [hCtxClk.rl, hLSide]
  have gRaw0 : Leg.get_rawBasis (legPtrAt fData 0) sClk = .ok 2_000_000 sClk := by
    change SvmStep.ok (Leg.read sClk (legPtrAt fData 0)).rawBasis sClk = _
    rw [hCtxClk.rl, hLRaw]
  have gOi0 : loadU64 mData (if (SIDE_LONG == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) sClk =
      .ok 2_000_000 sClk := by
    rw [ite_eq_left (by decide)]
    change SvmStep.ok (Market.read sClk mData).oiLong sClk = _
    rw [hCtxClk.rm, hOiL]
  have hSet' : settleAndRefreshLeg dData mData fData 0 2 ((0 : UInt8) == 0) sClk = .ok 200_000 sSet := hSet
  have gCap1 : PortfolioHeader.get_capital fData sSet = .ok 0 sSet := by
    change SvmStep.ok (PortfolioHeader.read sSet fData).capital sSet = _
    rw [hCtxSet.rh, hH1Cap]
  have gLk1 : Leg.get_lockedMm (legPtrAt fData 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).lockedMm sSet = _
    rw [hCtxSet.rl, hL1Lock]
  have gMm1 : Leg.get_cachedMm (legPtrAt fData 0) sSet = .ok 1_000_000 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).cachedMm sSet = _
    rw [hCtxSet.rl, hL1Mm]
  have gPnl1 : Leg.get_posPnl (legPtrAt fData 0) sSet = .ok 0 sSet := by
    change SvmStep.ok (Leg.read sSet (legPtrAt fData 0)).posPnl sSet = _
    rw [hCtxSet.rl, hL1Pnl]
  have hAdd1 : checkedAdd64 0 0 sFc = .ok 0 sFc := checkedAdd64_succeeds 0 0 sFc (by decide)
  have gMarkF : Market.get_markPrice mData sFc = .ok 10_000_000 sFc := by
    change SvmStep.ok (Market.read sFc mData).markPrice sFc = _
    rw [hCtxFc.rm, hMark]
  have gFeeF : Market.get_liqFeeBps mData sFc = .ok 0 sFc := by
    change SvmStep.ok (Market.read sFc mData).liqFeeBps sFc = _
    rw [hCtxFc.rm, hFeeB]
  have gEffF : sideEffQty mData SIDE_LONG 2_000_000 sFc = .ok 2_000_000 sFc := by
    unfold sideEffQty
    have gOi : loadU64 mData Market.oiLongOff sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).oiLong sFc = _
      rw [hCtxFc.rm, hOiL]
    have gR : loadU64 mData Market.rawBasisLongOff sFc = .ok 2_000_000 sFc := by
      change SvmStep.ok (Market.read sFc mData).rawBasisLong sFc = _
      rw [hCtxFc.rm, hRawL]
    rw [ite_eq_left (by decide), bind_ok gOi, ite_eq_left (by decide), bind_ok gR]
    rfl
  have gNotF : Math.mulDiv64Ceil 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc := by
    unfold Math.mulDiv64Ceil
    have hMd : Math.mulDiv64 2_000_000 10_000_000 POS_SCALE sFc = .ok 20_000_000 sFc :=
      (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
    rw [bind_ok (require_succeeds _ _ sFc (by decide)), ite_eq_right (by decide),
      bind_ok hMd, ite_eq_left (by decide), ite_eq_left (by decide)]
    rfl
  have gMaxF : Math.mulDiv64 20_000_000 0 BPS_DEN sFc = .ok 0 sFc :=
    (Math.mulDiv64_ok_iff ..).mpr ⟨by decide, by decide, rfl⟩
  have gStF : Market.get_status mData sFc = .ok STATUS_WINDDOWN sFc :=
    market_get_status_eq mData sFc STATUS_WINDDOWN
      ((congrArg Market.status hCtxFc.rm).trans (mk_status_eq M0 STATUS_WINDDOWN))
  exact handleLiquidateDsl_mode0_fwd hUnp hNum hMode hReqQ hStDsl hCust hClk hOrac hFind0 hReqMkt
    gSide0 gRaw0 gOi0 hSet' gCap1 gLk1 gMm1 gPnl1 hAlloc8 hStoreMkt hAlloc40 hStore5 hFresh
    hAdd1 gMarkF gEffF gNotF gFeeF gMaxF gStF hCl hDeb hFree

private theorem liq0_run_fwd
    (S : LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid) :
    ∃ d' m' p',
      coreOk liq0Chain liqPid liq0Metas [] (liquidateIx 0 0) = true ∧
      (runCore liq0Chain liqPid liq0Metas [] (liquidateIx 0 0)).accts liqDexK = some d' ∧
      (runCore liq0Chain liqPid liq0Metas [] (liquidateIx 0 0)).accts liqMktK = some m' ∧
      (runCore liq0Chain liqPid liq0Metas [] (liquidateIx 0 0)).accts liqPflK = some p' ∧
      (Market.readBytes m'.data).oiLong < (Market.readBytes mkLiqMktAcct.data).oiLong ∧
      (legAt p'.data 0).rawBasis = 0 := by
  let b := S.slots
  let mData := b.dataPtr 1
  let fData := b.dataPtr 2
  obtain ⟨hSzD, hSzM, hSzP, _, _, _, _, _, _, _, _, _, _, _, _, _, hOiL, _⟩ := liq0_data_props
  obtain ⟨sPost, hRun, hMso, hOiPost, hRawPost⟩ := liq0_exec S
  have hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ b.inDirtyDataSlots [0, 1, 2] x → ¬ b.inDirtySlots [5, 3] x → sPost.mem x = b.sPre.mem x :=
    fun x hLo hN012 _ => hMso x fun hW => hW.elim
      (fun hSt => by
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega)
      hN012
  obtain ⟨d', hD'Acc, _, _, _, _, _, _⟩ :=
    commit_slot_readback b (j := ⟨0, by decide⟩) rfl (by decide) (S.metaWritable ⟨0, by decide⟩ rfl)
      liq0_vaultLive.1 (by change 0 < liq0DexAcct.data.size
                           rw [hSzD]
                           decide) hFr
  obtain ⟨m', hM'Acc, hM'Sz, _, _, _, hM'8, _⟩ :=
    commit_slot_readback b (j := ⟨1, by decide⟩) rfl (by decide) (S.metaWritable ⟨1, by decide⟩ rfl)
      liq0_vaultLive.1 (by change 0 < mkLiqMktAcct.data.size
                           rw [hSzM]
                           decide) hFr
  obtain ⟨p', hP'Acc, hP'Sz, _, _, _, hP'8, _⟩ :=
    commit_slot_readback b (j := ⟨2, by decide⟩) rfl (by decide) (S.metaWritable ⟨2, by decide⟩ rfl)
      liq0_vaultLive.1 (by change 0 < liq0PflAcct.data.size
                           rw [hSzP]
                           decide) hFr
  have hOk : coreOk liq0Chain liqPid liq0Metas [] (liquidateIx 0 0) = true :=
    coreOk_true_iff_op12.mpr ⟨sPost, hRun⟩
  have hCommit : runCore liq0Chain liqPid liq0Metas [] (liquidateIx 0 0) = commitTx liq0Chain liq0Metas [] sPost := by
    have hRun' : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid) = .ok () sPost := hRun
    unfold runCore executeChainTxn
    dsimp only
    rw [hRun']
  have hOiLt : (Market.readBytes m'.data).oiLong < (Market.readBytes mkLiqMktAcct.data).oiLong := by
    change byteArrayReadU64 m'.data 208 < (Market.readBytes mkLiqMktAcct.data).oiLong
    rw [hM'8 208 (by change 208 + 8 ≤ mkLiqMktAcct.data.size
                     rw [hSzM]
                     decide)]
    change (Market.read sPost mData).oiLong < (Market.readBytes mkLiqMktAcct.data).oiLong
    rw [hOiPost, hOiL]
    decide
  have hLeg0Zero : (legAt p'.data 0).rawBasis = 0 := by
    rw [legAt0_rawBasis_eq, hP'8 192 (by change 192 + 8 ≤ liq0PflAcct.data.size
                                         rw [hSzP]
                                         decide)]
    have hPtr192 : b.dataPtr 2 + UInt64.ofNat 192 = legPtrAt fData 0 + Leg.rawBasisOff := by
      change fData + (192 : UInt64) = fData + 144 + 0 * 104 + 48
      rw [UInt64.zero_mul, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [hPtr192]
    exact hRawPost
  exact ⟨d', m', p', hOk, hCommit ▸ hD'Acc, hCommit ▸ hM'Acc, hCommit ▸ hP'Acc, hOiLt, hLeg0Zero⟩

theorem liquidateMode0BankruptcySafetyNV_proved : LiquidateMode0BankruptcySafetyNV := by
  obtain ⟨d', m', p', hOk, hD', hM', hP', hOiLt, hLeg0Zero⟩ := liq0_run_fwd liq0_setup
  exact ⟨liq0Chain, liqPid, liqDexK, liqMktK, liqPflK, liqDestK, liqMintK, liqVaultK,
    liq0DexAcct, mkLiqMktAcct, d', m', p',
    liq0_setup, liq0_vaultLive, by decide, rfl, rfl, liq0_sol0,
    hOk, hD', hM', hP', hOiLt, hLeg0Zero⟩


end Percolator.Core.Proofs
