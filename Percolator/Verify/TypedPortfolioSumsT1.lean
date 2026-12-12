import Percolator.Verify.TypedChainSums
namespace Percolator.Verify.TypedPortfolioSumsT1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport TypedTradeWire1 AgaveAuto TxCommitFrame
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs
open Classical
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}
theorem dmp_portfolioSums (u : DMPCtx c metas signers ix w.progId)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (delta : w.dexKey = u.b.key 0 → CreditDelta u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 2)) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) :=
    (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have dp := d.readStruct (svm_codec Dex) (by
    rw [oldD, u.szD]
    exact Nat.le_refl _)
  change dexOf _ = Dex.read sPost (u.b.dataPtr 0) at dp
  have pp := p.readStruct (svm_codec PortfolioHeader) (by rw [oldP, u.szP]
                                                          decide)
  change pflOf _ = PortfolioHeader.read sPost (u.b.dataPtr 2) at pp
  have fr := avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with h | h
        · exact Or.inl (congrArg u.b.key (Fin.ext h))
        rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext h)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp h)))))
  have other (k : Pubkey) (ne : k ≠ u.b.key 2) :
      KeyPres w.progId w.dexKey c (commitTx c metas signers sPost) k := by
    by_cases hd : k = u.b.key 0
    · subst k
      exact sized u.hD d.lookup u.szD (d.data_size_eq.trans (oldD ▸ u.szD)) sz_dp
    by_cases hm : k = u.b.key 1
    · subst k
      exact sized u.hM m.lookup u.szM (m.data_size_eq.trans (oldM ▸ u.szM)) sz_mp
    exact framed fr (not_or.mpr ⟨hd, not_or.mpr ⟨hm, ne⟩⟩)
  apply sums.of_single_update (key := u.b.key 2)
  · intro k a live
    by_cases eq : k = u.b.key 2
    · exact Or.inl eq
    · exact Or.inr ((other k eq).2 a live)
  · exact fun k ne => (other k ne).1
  · have pre : IsPflAcct w.progId u.oP := ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩
    have post : IsPflAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 2)) := by
      refine ⟨p.owner_eq.trans (oldP ▸ u.ownP), ?_, ?_⟩
      · exact p.data_size_eq.trans (oldP ▸ pre.2.1)
      · change (pflOf _).magic = _
        rw [pp, ident.2.2.2.1, ← u.rdP]
        exact u.magP
    have link : (pflOf u.oP).dex = u.b.key 0 := (congrArg PortfolioHeader.dex u.rdP).trans u.pflDex
    rw [credit_lookup u.hP, credit_lookup p.lookup]
    have linkPost : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 2))).dex = u.b.key 0 :=
      (congrArg PortfolioHeader.dex pp).trans (ident.2.2.2.2.trans u.pflDex)
    simp only [pre, post, true_and, linkPost, link]
    by_cases eq : w.dexKey = u.b.key 0
    · have balance := delta eq
      simp only [CreditDelta, ← u.rdD, ← u.rdP] at balance
      simp only [eq, ite_true]
      rw [dp]
      rw [show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      simp only [portfolioCredit, pp]
      change _ = (dexOf u.oD).totalCapital.toNat + _
      change _ = _ at balance
      simp only [pflOf, dexOf] at *
      omega
    · have neM := key_ne_dex u.b 1 inv u.hM (u.szM ▸ sz_dm.symm)
      have neP := key_ne_dex u.b 2 inv u.hP (u.szP ▸ by decide)
      obtain ⟨dex, _, hdex, _⟩ := inv
      obtain ⟨a, ha, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨neM, neP⟩⟩)
        hdex
      simp only [Ne.symm eq, ite_false, Nat.add_zero, Chain.acctOrEmpty, ha, hdex, dexOf, bytes]
theorem pre_credit {hCpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    (inv : w.Inv c) (h : PortfolioSums w.progId c w.dexKey) (eq : w.dexKey = u.b.key 0) :
    ((PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2)).capital.toNat +
      (PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2)).totalLockedMm.toNat ≤
      (Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0)).totalCapital.toNat) ∧
    GSum (u.b.sPreCpi hCpi) (u.b.dataPtr 2) := by
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  have ag : TypedKernelInvPfl.DataAgrees (u.b.sPreCpi hCpi) (u.b.dataPtr 2) u.oP :=
    fun off fit => (u.agP off fit).trans (congrFun hs _).symm
  have hp := TypedKernelInvPfl.chain_hdr_eq_read u.pf.vp ag
  have hd := u.rdD.trans (dmp_dex_mem hs _).symm
  change dexOf u.oD = Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0) at hd
  have live : IsPflAcct w.progId u.oP := ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩
  have link : (pflOf u.oP).dex = w.dexKey :=
    ((congrArg PortfolioHeader.dex u.rdP).trans u.pflDex).trans eq.symm
  have bound := h.portfolio_le_totalCapital ⟨u.hP, live, link⟩
  rw [show c.acctOrEmpty w.dexKey = u.oD from eq.symm ▸ dmp_acctOrEmpty u.hD] at bound
  refine ⟨?_, ?_⟩
  · unfold portfolioCredit at bound
    rw [hp, hd] at bound
    exact bound
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, exactMm⟩ := inv
    exact dmp_gsum_of_pflMmExact hp
      (fun j hj => TypedKernelInvPfl.chain_leg_eq_read u.pf.vp ag hj) (exactMm _ _ u.hP live link)
set_option hygiene false in
local macro "credit_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf))
def Trade1Credit (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix → w.Inv c →
    PortfolioSums w.progId c w.dexKey →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ u0 : DMPCtx c metas signers ix w.progId, w.dexKey = u0.b.key 0 →
      CreditDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 2)
theorem claimResolved_credit : Trade1Credit w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  credit_prefix Core.TradeAndLiqOps.handleClaimResolved
  generalize hs0 : serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, _⟩ := TypedKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl find
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_all h
  subst hs0
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · svm_peel_step h
    exact claim_tail_credit pf hi _ _ h
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
      (k := 8) (by decide)
    exact (stack_credit pf (mulDiv64_step room hp).2.2.2.1).trans (claim_tail_credit pf hi _ _ h)
theorem refreshLeg_credit : Trade1Credit w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  credit_prefix Core.TradeAndLiqOps.handleRefreshLeg
  obtain ⟨backed, gs⟩ := pre_credit (hCpi := hCpi) u inv sums eq
  svm_peel_step h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  have c := (Ctx.init : Ctx _ _ _ _ _ (legPtrAt (u.b.dataPtr 2) 0) _ _ _ _).stackOnly
    (pf.leg (i := 0) (by decide)) step.1
  dsimp only [TxSlotBundle.sPreCpi] at backed
  rw [← c.rd, ← c.rh] at backed
  have gsC := (o13_stack_cert pf step.1).2.2.2 gs
  apply (stack_credit pf step.1).trans
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  svm_peel_step h
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
        svm_peel_all h
        exact probe_credit pf hi _ stepM.2.1 ((storeU8_ok_iff ..).mpr rfl) h
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      have le := TypedTradeWire3.activeLockedSum_ge sC (u.b.dataPtr 2) hi (o10_first hFirst hi)
      have locked := Nat.le_trans le (Nat.le_of_eq gsC.symm)
      exact (settle_credit pf hi sr backed locked settle).trans (free_credit pf hi free)
theorem clearDeadLeg_credit : Trade1Credit w .clearDeadLeg := by
  intro c metas signers ix hCpi sPost bounds inv sums run u0 eq
  credit_prefix Core.TradeAndLiqOps.handleClearDeadLeg
  obtain ⟨backed, gs⟩ := pre_credit (hCpi := hCpi) u inv sums eq
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  bdn slot sC clock
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  svm_peel_step h
  bdn idx sF find
  obtain ⟨rfl, hFirst⟩ := findLegLoop_spec (h := find)
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  iterate 2 svm_peel_step h
  bdn sf mid settle
  have active := o10_first hFirst hi
  have sr := o13_room room clockStep (show 56 + 40 ≤ 2048 from by decide)
  have c := (Ctx.init : Ctx _ _ _ _ _ (legPtrAt (u.b.dataPtr 2) idx) _ _ _ _).stackOnly (pf.leg hi) clockMem
  dsimp only [TxSlotBundle.sPreCpi] at backed
  rw [← c.rd, ← c.rh] at backed
  have gsC := (o13_stack_cert pf clockMem).2.2.2 gs
  have le := TypedTradeWire3.activeLockedSum_ge _ (u.b.dataPtr 2) hi active
  have locked := Nat.le_trans le (Nat.le_of_eq gsC.symm)
  have balance := settle_credit pf hi sr backed locked settle
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi sr active settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room room (clockStep.trans stack) (by decide)) h
  exact (stack_credit pf clockMem).trans (balance.trans ((stack_credit pf freshMem).trans
    (clear_rest_credit pf hi slot _ _ _
      (o13_room room ((clockStep.trans stack).trans freshStep) (by decide)) rest)))
/-- All three trade-wire-one operations, including the refresh bankruptcy probe, preserve portfolio sums. -/
theorem trade1_preserves_portfolioSums {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .claimResolved, .clearDeadLeg])
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (bounds : AgaveTxBounds c metas signers ix) (_policy : CpiPolicyAgave w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    PortfolioSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have certificate : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    cases o
    all_goals simp at scope
    case refreshLeg => exact handleRefreshLeg_cert w bounds run
    case claimResolved => exact handleClaimResolved_cert w bounds run
    case clearDeadLeg =>
      obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
  obtain ⟨u0, cert⟩ := certificate
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  apply dmp_portfolioSums u0 inv sums
    (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro eq
    suffices delta : CreditDelta (u0.b.sPreCpi hCpi) sPost (u0.b.dataPtr 0) (u0.b.dataPtr 2) by
      exact (CreditDelta.of_reads (dmp_dex_mem hs _) (dmp_hdr_mem hs _)).trans delta
    cases o
    all_goals simp at scope
    case claimResolved => exact claimResolved_credit bounds inv sums run u0 eq
    case refreshLeg => exact refreshLeg_credit bounds inv sums run u0 eq
    case clearDeadLeg => exact clearDeadLeg_credit bounds inv sums run u0 eq
end Percolator.Verify.TypedPortfolioSumsT1
open Lean Elab Command in
local elab "#audit_namespace " ns:str : command => liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace ns.getString
#audit_namespace "Percolator.Verify.TypedPortfolioSumsT1."
