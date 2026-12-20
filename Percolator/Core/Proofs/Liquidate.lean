import Percolator.Core.Proofs.LiquidateBody

/-!
# Percolator.Core.Proofs.Liquidate

Commit extraction and remaining universal promises for REAL compiled `Percolator.Core.dispatch`
Op 12 (`IxOp.liquidate`):
- `liquidateMode1AuthAndBoundary_proved` (Promise 12),
- `liquidateBooksAndCustody_proved` (Promise 13),
- `liquidateRejectsInvalid_proved` (Promise 14),
- `liquidateBankruptSolvencyAndAdlBound_proved` (Promise 15).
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
    (hB : AgaveTxBounds c ms sg ix)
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
  exact (liq_takeover_pid hB b nd B R.leg hHdr0 hHdr2 hStill
    hActM (R.room.mono (by omega)) tk).2

private theorem liq_commit_m1_zero {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost sM : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms)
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
  obtain ⟨b9, l, T⟩ := liq_m1_zero_takeover hB B R tk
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
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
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
  obtain ⟨_, b9, l, T⟩ := liq_takeover_pid hB b nd B R.leg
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
    (hB : AgaveTxBounds c ms sg ix) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    ∃ (b : TxSlotBundle c ms sg ix pid 7) (nd : ∀ i, b.nonDup i = true)
      (d m p : ChainAcct) (B : LiqBase c ms sg ix pid b nd d m p),
      c.accts (b.key 2) = some p ∧ LiqCommitOut c ms sg ix pid sPost b nd d m p B := by
  obtain ⟨b, nd, d, m, p, B, i, G, out⟩ := liq_body_core hB hRun
  generalize hM1 : (byteArrayRead ix 1 == 1) = m1 at out
  rcases out with ⟨sM, D, M, H, L, R⟩ | ⟨fee, dec, bump, sF, sC, D, M, H, L, R⟩
  · rcases R.tail with ⟨rfl, ⟨sK, M', H', L', cK, dmK, hpK, _, _, hFree⟩, hAdl⟩ | ⟨rfl, _, _, _, _, _, _, tk⟩
    · exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m0 B hLive G.mActive hM1 R cK dmK hpK hFree hAdl⟩
    · exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m1_zero hB hLive B G.mActive hM1 R tk⟩
  · have hT := R.isMode1
    subst hT
    exact ⟨b, nd, d, m, p, B, B.hp, liq_commit_m1_fee hB hLive hNe22 B hM1 R⟩

/-! ### 5. Promises 12–14 (`LiquidateMode1AuthAndBoundary`, `LiquidateBooksAndCustody`, `LiquidateRejectsInvalid`) -/

theorem liquidateMode1AuthAndBoundary_proved : LiquidateMode1AuthAndBoundary := by
  intro c pid ms sg ix hB hLive hNe22 hPos hOp hM1 hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq hB hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', p', fee, hd', hm', hp', hDMag, hDMint, hDPda, _, _, _, hBuck,
    hMMag, hMDex, _, hMPx, hMSl, hMKL, hMKS, _, _, hMode1, _, _, _, _⟩ :=
    liq_commit_both hB hLive hNe22 hDisp
  obtain ⟨b9, lp0, lp', hWr7, hNeV, hLp0, hIsLp, hLDex, hLOwn, hLSig, hLp', hMSt, hMBuf, hMBad, hDBuf, hDRew⟩ :=
    hMode1 hM1
  rw [hRunCore]
  match ms, hB, hLive, hDisp, b, nd, B, hd', hm', hp', b9, hWr7, hNeV, hLp0, hLDex, hLOwn, hLSig, hLp' with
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
  intro c pid ms sg ix hB hLive hNe22 hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq hB hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', p', fee, hd', hm', hp', hDMag, hDMint, hDPda, hFeeLe, hDVb, hM0Fee, hBuck,
    hMMag, hMDex, hMSt, hMPx, hMSl, hMKL, hMKS, hPMag, hPDex, _, hOthSome, hOthNone, hSpl, _⟩ :=
    liq_commit_both hB hLive hNe22 hDisp
  rw [hRunCore]
  match ms, hB, hLive, hDisp, b, nd, B, hd', hm', hp', hPDex, hOthSome, hOthNone, hSpl with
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
  intro c pid dex mkt pfl liqTok mint vault tok rest sg ix ms m0 hB hLive hNe22 hPos hOp hBad
  have hFalse : coreOk c pid ms sg ix = false := by
    cases hOk : coreOk c pid ms sg ix with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨d', m', p', lt', mn', v', tk', r', i, hMs, hModeLe,
        _, _, _, _, _, _, _, hNeLV, hAct, hFresh, hi, _, _, _, _, _, _, hGate⟩ :=
        liquidateRequiresUnderMarginAndFresh_proved c pid ms sg ix hB hPos hOp hOk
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
          liquidateMode1AuthAndBoundary_proved c pid ms sg ix hB hLive hNe22 hPos hOp hM1 hOk
        simp only [ms, List.cons.injEq] at hMs9
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hMs9
        exact hNoSig liqPfl liqOwner rest' rfl hSig
  exact ⟨hFalse, runCore_fail_accts hFalse⟩

/-! ### 6. Promise 15: `LiquidateBankruptSolvencyAndAdlBound` (Op 12) -/

theorem liquidateBankruptSolvencyAndAdlBound_proved : LiquidateBankruptSolvencyAndAdlBound := by
  intro c pid ms sg ix hB hLive hNe22 hPos hOp hOk
  obtain ⟨sPost, hDisp⟩ := coreOk_eq_true_iff.mp hOk
  have hRunCore := runCore_eq_commitTx hDisp
  rw [dispatch_op12_eq hB hPos hOp] at hDisp
  obtain ⟨b, nd, d, m, p, B, _, d', m', _, _, hd', hm', _, _, _, _, _, _, _, hBuck,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    hBufLe, hBadEq, hBufAuth, hInsSum, hInsCap, hFrontBps, hInsAuth,
    hSol, hAdlCap, hM1OiAdl, hM0Adl⟩ :=
    liq_commit_both hB hLive hNe22 hDisp
  rw [hRunCore]
  match ms, hB, hLive, hDisp, b, nd, B, hd', hm' with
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
