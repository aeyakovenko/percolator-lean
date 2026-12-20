import Percolator.Core.Proofs.LiquidateHelpers

/-!
# Percolator.Core.Proofs.LiquidateBody

Core body extraction (`liq_body_core`), Promise 11 (`liquidateRequiresUnderMarginAndFresh_proved`),
and shared post-commit contract (`LiqCommitOut`) for Op 12 (`IxOp.liquidate`).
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

theorem liq_body_core {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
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
  intro c pid ms sg ix hB hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  rw [dispatch_op12_eq hB hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, i, G, _⟩ := liq_body_core hB hDisp
  match ms, hB, hDisp, b, nd, B, G with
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

theorem dexTrace_buffer_eq {D D' : Dex} (h : DexTrace (fun k => k = .pnl ∨ k = .loser) D D') :
    D'.totalBuffer = D.totalBuffer := by
  induction h with
  | refl => rfl
  | snoc _ s ih =>
    obtain ⟨_, rfl | rfl, hst⟩ := s
    all_goals cases hst
    all_goals exact ih

theorem dm_kept_fields {ok : DexOp → Prop} {bad buf : Bool} {D D' : Dex} {M M' : Market}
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

abbrev LiqCommitOut (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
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


end Percolator.Core.Proofs
