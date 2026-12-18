import Percolator.Verify.AbstractVaultSpecsFinalize
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem deposit_unified {fr : SvmState} {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (funds : ExitViewAuto.TransferFunds c metas)
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (withFrame fr (b.sPreCpi hCpi)) (b.dataPtr 0)).decimals
      (withFrame fr (b.sPreCpi hCpi)) = .ok () t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    ((b.acct 1).data.size = portfolioLayout.totalSize.toNat → ∀ j : Nat, j < 8 →
      Leg.read t (b.dataPtr 1 + 144 + UInt64.ofNat j * 104) =
        Leg.read b.sPre (b.dataPtr 1 + 144 + UInt64.ofNat j * 104)) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user b nd hTok hPol hXfer
    obtain ⟨frameAll, sameS, sameD⟩ := deposit_frame b nd eff tail sub
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth, preD, preA,
      finalizeGen codec b nd d a funds hTok eff (by decide) (by decide) frameAll sameS sameD
        (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD),
      fun hsz => legs_of_slots_transfer nd (Nat.le_of_eq hsz.symm) (eff_frame_slots nd eff)⟩
  · have tk : accKey (withFrame fr (b.sPreCpi hCpi)) (b.slotPtr 6) = splToken2022ProgId := by
      unfold accKey
      rw [frameKey]
      exact (keyAt b 6 (nd 6)).trans hTok22
    obtain ⟨frSlots, hFr, preD, preA, hRes⟩ := deposit_tok22_common codec b nd funds.existing d a (du := du) (au := au)
      (s := withFrame fr (b.sPreCpi hCpi)) hTok22 hPol hNe22 rfl rfl rfl rfl
      tk hXfer tail sub hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), preD, preA, hRes,
      fun hsz => legs_of_slots_transfer (s := b.sPre) (t := t) (src := 3) (dst := 5) nd
        (Nat.le_of_eq hsz.symm) hFr (by decide) (by decide)⟩
private theorem legs_of_hdr_write {b : Slots c metas signers ix pid}
    {aFull : StateSlot b 1 portfolioLayout.totalSize} {s t : SvmState} {off : UInt64}
    (hOff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : SameLegs b s t := fun _ hj =>
  legLens.readElem_eq_of_hdr_structWrites aFull.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ hOff) hw
variable (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi)
  (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
  (funds : ExitViewAuto.TransferFunds c metas)
include hB hPol hNe22 funds
theorem marketTransfers (ctx : SvmState := .empty) :
    MarketTransferSpecs c metas signers ix pid hCpi post ctx := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  all_goals
    intro run
    simp only [handleDepositInsurance, handleDepositBuffer, handleWithdrawInsurance, handleWithdrawBuffer,
      handleClaimReward, VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
    simp only [frameKey] at hlink
  case' creditInsurance | creditBuffer =>
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    replace run := HandlerStepAuto.step_get (Market.get_status_ok_iff (b.dataPtr 1)) run
    obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
    let amt := byteArrayReadU64 ix 1
  case' creditInsurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + amt, totalInsurance := d.totalInsurance + amt}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance + amt}
    have marketWrite := Market.read_after_add_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_add_totalInsurance (b.dataPtr 0)
  case' creditBuffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + amt, totalBuffer := d.totalBuffer + amt}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer + amt}
    have marketWrite := Market.read_after_add_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_add_totalBuffer (b.dataPtr 0)
  case' creditInsurance | creditBuffer =>
    obtain ⟨_, _, ma, ovM, fm, _, _, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _, _, run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ v _ t d.span)
    obtain ⟨_, _, va, ovV, fv, _, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    have fdv := fd'.trans_same fv
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read t (b.dataPtr 0) := d.keep (svm_codec Dex) (nd 0) fm (by decide)
    have postM := a.keep (svm_codec Market) (nd 1) fdv (by decide)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    obtain ⟨_, hAuth, preD, preM, hRes, _⟩ := deposit_unified (svm_codec Market) b nd d a (du := dNew) (au := mNew)
      funds auth hPol hNe22 hXfer (writes_join fm fdv) (by decide) (by rw [va, da, midD]) (postM.trans ma)
      (fun hPreD hCon => by grind [Conserves])
    have hRd : Market.readBytes (b.acct 1).data = Market.read t (b.dataPtr 1) := hPre.stRead.trans preM.symm
    have hRdD : Dex.readBytes (b.acct 0).data = Dex.read t (b.dataPtr 0) := hPre.dexRead.trans preD.symm
    refine ⟨b, auth, hpos, linkKey Market.read Market.dex (j := 1) (nd 0) hlink,
      ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp, hAuth, hPre, hRes.1,
      by rwa [hRd], ?_⟩
    rw [hRdD]
    simpa only [congrArg Dex.vaultBalance da, midD] using ovV
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [frameKey, b.sPreCpi_readPubkey] at hnon
    simp only [frameKey] at hauth
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [frameMarket, readCpi Market.read b] at hfund
    let sl := vaultSlots
    let amt := byteArrayReadU64 ix 1
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [frameKey, b.sPreCpi_readPubkey] at hnon
    simp only [frameKey] at hauth
    replace run := SvmPeel.bind_loadU64_ok run
    rw [frameWord, amount_read b (of_decide_eq_true len)] at run
    svm_step_one run
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    have hP1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
    simp only [hP1, frameMarket, readCpi Market.read b] at hpos hfund run
    let sl := rewardSlots
    let amt := if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
      else byteArrayReadU64 ix 1
  case' insurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalInsurance := d.totalInsurance - amt}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance - amt}
    have marketWrite := Market.read_after_sub_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalInsurance (b.dataPtr 0)
  case' buffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalBuffer := d.totalBuffer - amt}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer - amt}
    have marketWrite := Market.read_after_sub_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalBuffer (b.dataPtr 0)
  case' reward =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt}
    let mNew : Market → Market := fun m => {m with rewardAccrued := m.rewardAccrued - amt}
    have marketWrite := Market.read_after_sub_rewardAccrued (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalRewards (b.dataPtr 0)
  all_goals
    have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens
        (withFrame ctx (b.sPreCpi hCpi)) :=
      ⟨hPol, rfl, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    obtain ⟨_, _, ma, _, fm, _, wm, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ _ v _ t a.span)
    obtain ⟨_, _, da, leD, fd', _, wd', run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ _ v _ t d.span)
    obtain ⟨_, _, va, leV, fv, _, wv, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
    rw [frameMarket] at ma
    have signer := ((signer.sub wm).sub wd').sub wv
    svm_peel_body run
    have fdv := fd'.trans_same fv
    have fwCpi : MemStackOr (withFrame ctx (b.sPreCpi hCpi)) _ (TxCommitFrame.dirtyData b [1, 0]) := writes_join fm fdv
    have fw : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [1, 0]) :=
      fun x hnot => (fwCpi x hnot).trans (congrFun (b.sPreCpi_mem hCpi) x)
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm (by decide)).trans ((frameDex ..).trans (readCpi Dex.read b _))
    have midM := a.keep (svm_codec Market) (nd 1) fdv (by decide)
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := hPre.dexRead ▸ midD ▸ da ▸ leV
    have hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (dNew (Dex.read b.sPre (b.dataPtr 0))) := by
      simp only [da, midD, Conserves, dNew, amt] at leV leD ⊢
      rw [u64_sub_toNat_noWrap leV, u64_sub_toNat_noWrap leD]
      omega
    suffices key : _ ∧ VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amt dNew mNew hCpi post from
      ⟨b, auth, linkKey Market.read Market.dex (j := 1) (nd 0) hlink, hnon,
        linkKey Market.read _ (j := 1) (nd 2) hauth, hpos, of_decide_eq_true hfund, key.1, hleV', hPre,
        by first | exact key.2.1 | exact key.2⟩
    rcases auth.tokenProgram with hTok | hTok22
    · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
        (mint := sl.mint) (auth := sl.vault) (by decide) hTok fw (by decide) (by decide) signer run
      have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
      have postM := xfer_keeps_state (svm_codec Market) nd eff a (by decide) (by decide)
      dsimp only [Fin.val_zero, Fin.val_one] at postD
      exact ⟨pda_from_dex_key (nd 0) fw hpda, finalizeGen (svm_codec Market) b nd d a funds hTok eff (by decide)
        (by decide) (withdraw_frame b eff fw (by decide)) (fun _ _ => rfl) (fun _ _ => rfl)
        (by rw [postD, va, da, midD])
        (postM.trans (midM.trans (ma.trans (congrArg mNew (readCpi Market.read b (b.dataPtr 1)))))) hCon⟩
    · exact marketWithdraw_tok22_res (sl := sl) b nd funds.existing d a hTok22 hPol hNe22 (by decide) (by decide)
        signer fw midD midM
        (by rw [va, da]) ma hCon run
theorem handleDepositInsurance_gen_noWrap
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditInsurance h) :=
      (marketTransfers hB hPol hNe22 funds).creditInsurance h
theorem handleWithdrawInsurance_gen
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).insurance h) := (marketTransfers hB hPol hNe22 funds).insurance h
theorem handleDepositBuffer_gen_noWrap
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).creditBuffer h) :=
      (marketTransfers hB hPol hNe22 funds).creditBuffer h
theorem handleDepositBuffer_gen
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) hCpi post) := by
  obtain ⟨b, auth, pos, link, status, signer, pre, result, -, -⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, status, signer, pre, result⟩
theorem handleWithdrawBuffer_gen
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).buffer h) := (marketTransfers hB hPol hNe22 funds).buffer h
theorem handleClaimReward_complete
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22 funds).reward h) := (marketTransfers hB hPol hNe22 funds).reward h
theorem handleDepositCollateral_complete_noWrap
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + amount.toNat < 2 ^ 64 ∧
      (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amount.toNat < 2 ^ 64 := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix (ctx := .empty) (pid := pid) (hCpi := hCpi) hB h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags (ctx := .empty) (hCpi := hCpi) b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  svm_step_one h
  obtain ⟨⟨⟩, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, vd, ovV, fv, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, cd, ovC, fc, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, pd, ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have fdc := fv.trans_same fc
  have postD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdc (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at postD midP vd cd pd ovV ovC ovP
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨frSlots, hAuth, preD, preP, hRes, hLegs⟩ := deposit_unified (fr := .empty)
    (svm_codec PortfolioHeader) b nd d a
    (du := fun d => {d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
                            totalCapital := d.totalCapital + byteArrayReadU64 ix 1})
    (au := fun p => {p with capital := p.capital + byteArrayReadU64 ix 1}) funds auth hPol hNe22
    hXfer (writes_join fdc fp) (by decide) (by rw [postD, cd, vd])
    (pd.trans (by rw [midP])) (fun hPreD hCon => by grind [Conserves])
  refine ⟨b, auth, hpos, linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hlink,
    hAuth, hPre, hRes, ?_, ?_, ?_⟩
  · refine commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) wa
      (funds.existing _ wa _ a.present)) (Nat.le_of_eq hPre.stSize.symm)
      fun j hj => (legs_of_hdr_write (aFull := aFull) (by decide) hwp j hj).trans
        ((legs_of_clean (nd 1) (Nat.le_of_eq hPre.stSize.symm) fdc (by decide) j hj).trans (hLegs hPre.stSize j hj))
  · rwa [show PortfolioHeader.readBytes (b.acct 1).data = PortfolioHeader.read t (b.dataPtr 1) from
      hPre.stRead.trans preP.symm, ← midP]
  · rwa [show Dex.readBytes (b.acct 0).data = Dex.read t (b.dataPtr 0) from hPre.dexRead.trans preD.symm]
theorem handleDepositCollateral_complete
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨b, auth, pos, link, authority, pre, post, legs, -, -⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link, authority, pre, post, legs⟩
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol hNe22 funds h
  exact ⟨b, auth, pos, link,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.destination.1)⟩
theorem handleWithdrawCollateral_complete (ctx : SvmState)
    (h : handleWithdrawCollateral ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) hCpi post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi))
      (progId := pid) hB rfl hp
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags (ctx := ctx) (hCpi := hCpi) b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  rw [frameKey, frameKey] at hLink hOwner
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hLensF, hfresh, h⟩ :=
    withdraw_fresh ctx (hCpi := hCpi) aFull.span h
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens fresh :=
    ⟨hPol, hCpiF, hCalF, hPrivF, hLensF, hSpLo, hSpHi⟩
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := preP ▸ UInt64.le_iff_toNat_le.mpr hsub
  have hmargin := preP ▸ subNat ▸ addNat ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  obtain ⟨_, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hpPost, hpWrite⟩ := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  replace signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sp :=
    (storeU64_ok_iff ..).mp hset ▸ signer
  have fp : MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpWrite
  obtain ⟨_, sc, ca, leD, fd', _, wc, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, va, leV, fv, _, wv, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := (signer.sub wc).sub wv
  have fdv := fd'.trans_same fv
  svm_peel_body h
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp fdv x hnot).trans (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have midD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at midD midP hpPost
  have hleV' := hPre.dexRead ▸ preD ▸ midD ▸ ca ▸ leV
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsPre : SameLegs b b.sPre s4 := fun j hj => (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
    ((legs_of_hdr_write (aFull := aFull) (by decide) hpWrite j hj).trans
      (legs_of_clean (nd 1) fit prep (by decide) j hj))
  suffices key : _ ∧ _ ∧ _ from ⟨b, auth, hpos, hcap, key.1, hleV', hPre, key.2.1, key.2.2,
    linkKey (hCpi := hCpi) PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hLink,
    linkKey (hCpi := hCpi) PortfolioHeader.read PortfolioHeader.owner (j := 1) (nd 2) hOwner, hmargin, hfresh⟩
  rcases auth.tokenProgram with hTok | hTok22
  · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
      hTok fw (by decide) (by decide) signer h
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at postD postP
    have frameAll := withdraw_frame b eff fw (by decide)
    exact ⟨pda_from_dex_key (nd 0) fw hpda,
      finalizeGen (svm_codec PortfolioHeader) b nd d a funds hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (by rw [postD, va, ca, midD, preD])
        (postP.trans (midP.trans (hpPost.trans (by rw [preP])))) (fun hCon => by grind [Conserves]),
      commit_legs (core_readback_slots b nd (frameGen_to_slots b nd frameAll) (by decide) (by decide) a.writable
        (funds.existing _ a.writable _ a.present)) fit fun j hj =>
        (legs_of_slots_transfer nd fit (eff_frame_slots nd eff) (by decide) (by decide) j hj).trans
          (hLegsPre j hj)⟩
  · exact withdrawCollateral_tok22_res b nd funds.existing d a hTok22 hPol hNe22 signer fw
      preD preP (midP.trans hpPost) (by rw [va, ca, midD]) (fun hCon => by grind [Conserves]) fit hLegsPre h
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 funds .empty h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.source.1)⟩
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
