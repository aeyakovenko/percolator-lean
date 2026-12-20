import Percolator.Core.Audit.Withdraw
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.PromiseCoreWaveHandlersLiq

/-!
# Percolator.Core.Proofs.Withdraw

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch` Op 7
(`IxOp.withdrawCollateral`, `VaultOps.handleWithdrawCollateral`):
1. `VerifiedCpiHandler2` exact `eval` characterization (`withdrawCollateral_eval_ok_iff`).
2. Direct refinement `withdrawCollateral_handler_refines_dispatch` connecting
   `Percolator.Core.Impl.withdrawCollateralHandler` to REAL `Percolator.Core.dispatch` with
   the pre-CPI state pinned explicitly to `withdrawCollateralHandler.toCpiUpdate2.midState`.
3. Proofs of `WithdrawCollateralBooksAndOwner`, `WithdrawCollateralIMAtCurrentMarks`,
   and `WithdrawCollateralRejectsUnsigned` routed through `withdrawCollateralHandler`.
4. Concrete outer-existential non-vacuity witnesses for all 3 Op 7 promises (including an
   active 1-leg portfolio witness at `mmBps = 2800 ≥ 2800`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.VaultOps
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedChainComposition

/-! ### 1. `VerifiedCpiHandler2` Exact `eval` Characterization -/

private theorem withdrawCollateral_eval_ok_iff (x : Query.Inputs (Fin 7)) (slot : UInt64)
    (r : WithdrawRead) (res : UInt64 × UInt64 × UInt64) (fs₁ fs₂ : Contract.Words) :
    withdrawCollateralHandler.eval x slot = .ok (r, res, fs₁, fs₂) ↔
      9 ≤ x.ix.size ∧
      x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Dex.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_DEX ∧
      x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧
      UInt64.ofNat (x.acct 1).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 1).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 2 = true ∧
      x.key 0 ≠ x.key 1 ∧ x.key 3 ≠ x.key 5 ∧
      byteArrayReadPubkey (x.acct 1).data PortfolioHeader.dexOff.toNat = x.key 0 ∧
      byteArrayReadPubkey (x.acct 1).data PortfolioHeader.ownerOff.toNat = x.key 2 ∧
      byteArrayReadPubkey (x.acct 0).data Dex.quoteMintOff.toNat = x.key 4 ∧
      byteArrayReadPubkey (x.acct 0).data Dex.vaultPdaOff.toNat = x.key 5 ∧
      r = ⟨ byteArrayReadU64 x.ix 1
          , byteArrayReadU64 (x.acct 1).data PortfolioHeader.capitalOff.toNat
          , byteArrayReadU64 (x.acct 1).data PortfolioHeader.totalLockedMmOff.toNat
          , byteArrayReadU64 (x.acct 1).data PortfolioHeader.totalImOff.toNat
          , byteArrayReadU64 (x.acct 0).data Dex.totalCapitalOff.toNat
          , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
          , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat
          , byteArrayRead (x.acct 0).data Dex.vaultBumpOff.toNat ⟩ ∧
      0 < r.amount ∧ r.amount ≤ r.freeCap ∧
      (r.freeCap - r.amount).toNat + r.lockedMm.toNat < 2 ^ 64 ∧
      r.totalIm ≤ (r.freeCap - r.amount) + r.lockedMm ∧
      r.amount ≤ r.totCap ∧ r.amount ≤ r.vaultBal ∧
      res = (r.freeCap - r.amount, r.totCap - r.amount, r.vaultBal - r.amount) ∧
      fs₁ = [(PortfolioHeader.capitalOff, res.1)] ∧
      fs₂ = [(Dex.totalCapitalOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] := by
  unfold VerifiedCpiHandler2.eval
  rw [Query.CpiUpdate2.eval_ok]
  simp only [VerifiedCpiHandler2.toCpiUpdate2, guardedRead_eval_ok_iff, withdrawCollateralHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  constructor
  · rintro ⟨hIx, ⟨⟨hS0, hS1, hS2⟩, ⟨hD01, hD35⟩, hRead⟩, hComp, rfl, rfl⟩
    svm_query_ok [Scalar.eval_ok_require] at hRead hComp
    obtain ⟨hSz0, hSz1, hDex, hOwn, hMint, hVault, hr⟩ := hRead
    obtain ⟨hPos, hLeCap, remFree, ⟨_, hSubCap⟩, effCap, hAddCap, hMarg, newTc, ⟨hTcLe, hTcEq⟩,
      newVb, ⟨hVbLe, hVbEq⟩, hRes⟩ := hComp
    simp only [Scalar.add] at hAddCap
    split at hAddCap
    · rename_i hAddFit
      cases hAddCap
      subst hSubCap hTcEq hVbEq
      refine ⟨hIx, hS0.writable rfl, hS0.owner, hSz0, hS0.tag 0 MAGIC_DEX rfl,
        hS1.writable rfl, hS1.owner, hSz1, hS1.tag 0 MAGIC_PORTFOLIO rfl,
        hS2.1.signer rfl, hD01, hD35, of_decide_eq_true hDex, of_decide_eq_true hOwn,
        of_decide_eq_true hMint, of_decide_eq_true hVault, hr.symm,
        hPos, hLeCap, hAddFit, hMarg, hTcLe, hVbLe, hRes.symm, rfl, rfl⟩
    · cases hAddCap
  · rintro ⟨hIx, hW0, hO0, hSz0, hM0, hW1, hO1, hSz1, hM1, hSg2, hD01, hD35,
      hDex, hOwn, hMint, hVault, rfl, hPos, hLeCap, hAddFit, hMarg, hSubTc, hSubVb, rfl, rfl, rfl⟩
    refine ⟨hIx, ⟨⟨?_, ?_, ?_⟩, ⟨hD01, hD35⟩, ?_⟩, ?_, rfl, rfl⟩
    · exact
        { writable := fun _ => hW0
          signer   := fun h => by cases h
          owner    := hO0
          minSize  := fun _ => by
            rw [hSz0]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [dexSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM0 }
    · exact
        { writable := fun _ => hW1
          signer   := fun h => by cases h
          owner    := hO1
          minSize  := fun _ => by
            rw [hSz1]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [portfolioSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hM1 }
    · exact ⟨
        { writable := fun h => by cases h
          signer   := fun _ => hSg2
          owner    := trivial
          minSize  := fun h => by simp [signerSpec] at h
          magic    := fun _ _ h => by cases h
          tag      := fun _ _ h => by cases h }, fun _ => trivial⟩
    · svm_query_ok [Dex.magicOff, PortfolioHeader.magicOff]
      exact ⟨hSz0, hSz1, decide_eq_true hDex, decide_eq_true hOwn,
        decide_eq_true hMint, decide_eq_true hVault, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      refine ⟨hPos, hLeCap, _, ⟨hLeCap, rfl⟩, _, ?_, hMarg, _, ⟨hSubTc, rfl⟩, _, ⟨hSubVb, rfl⟩, rfl⟩
      simp [Scalar.add, hAddFit]

/-! ### 2. `withdrawCollateralHandler` Refinement to REAL `Percolator.Core.dispatch` (Op 7) -/

private theorem dispatch_op7_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleWithdrawCollateral ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  have hR := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hPos
  change Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
    Percolator.Verify.TypedChainComposition.route (byteArrayRead ix 0) ACC_MEM_LO (serializeTx c ms sg ix pid) at hR
  rw [hR, hOp]
  rfl

private theorem withFrame_empty_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem writeU8_mem_congr {s₁ s₂ : SvmState} {p x : Ptr} {v : UInt8}
    (h : s₁.mem x = s₂.mem x) : (s₁.writeU8 p v).mem x = (s₂.writeU8 p v).mem x := by
  simp only [SvmState.writeU8]
  split
  · rfl
  · exact h

private theorem writeU64_mem_congr {s₁ s₂ : SvmState} {p x v : Ptr}
    (h : s₁.mem x = s₂.mem x) : (s₁.writeU64 p v).mem x = (s₂.writeU64 p v).mem x := by
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16]
  exact writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr
    (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr (writeU8_mem_congr h)))))))

private theorem withdraw_prefix_extract {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : TxSlotBundle c ms sg ix pid 7,
      9 ≤ ix.size ∧ b.key 2 ∈ sg ∧
      metaIsWritable ms (b.key 0) = true ∧ metaIsWritable ms (b.key 1) = true ∧
      (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX ∧
      (b.acct 1).data.size = PflOff.size.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = MAGIC_PORTFOLIO ∧
      b.key 0 ≠ b.key 1 ∧ b.key 3 ≠ b.key 5 ∧
      let amt := byteArrayReadU64 ix 1
      let d0 := Dex.readBytes (b.acct 0).data
      let p0 := PortfolioHeader.readBytes (b.acct 1).data
      let sMid := withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, p0.capital - amt)]
        [(Dex.totalCapitalOff, d0.totalCapital - amt), (Dex.vaultBalanceOff, d0.vaultBalance - amt)]
      p0.dex = b.key 0 ∧ p0.owner = b.key 2 ∧
      d0.quoteMint = b.key 4 ∧ d0.vaultPda = b.key 5 ∧
      0 < amt ∧ amt ≤ p0.capital ∧
      (p0.capital - amt).toNat + p0.totalLockedMm.toNat < 2 ^ 64 ∧
      p0.totalIm ≤ (p0.capital - amt) + p0.totalLockedMm ∧
      amt ≤ d0.totalCapital ∧ amt ≤ d0.vaultBalance ∧
      ∃ sCpi : SvmState,
        (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sCpi.mem x = sMid.mem x) ∧
        sCpi.cpiHandler = sMid.cpiHandler ∧
        sCpi.callerProgramId = sMid.callerProgramId ∧
        sCpi.callerSlotPrivileges = sMid.callerSlotPrivileges ∧
        sCpi.callerSlotOrigDataLens = sMid.callerSlotOrigDataLens ∧
        CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
          amt d0.decimals TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) d0.vaultBump sCpi =
          .ok () post := by
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  unfold handleWithdrawCollateral at hH
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler))
      (progId := pid) S.bounds rfl hp
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  have hLenNat : 9 ≤ ix.size := by
    have h9 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true len)
    dsimp only at h9
    have hIxFit : ix.size < UInt64.size := by
      have := S.bounds.2.2
      change ix.size < 2 ^ 64
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxFit] at h9
    exact h9
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
  obtain ⟨d, fd, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨aFull, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨hOwner, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  rw [frameKey, frameKey] at hLink hOwner
  obtain ⟨auth, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  obtain ⟨hpos, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  obtain ⟨fresh, prep, _, _, _, hCpiEq, hProgEq, hPrivEq, hLensEq, _, hH⟩ :=
    withdraw_fresh .empty (hCpi := defaultCpiHandler) aFull.span hH
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  replace hH := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) hH
  obtain ⟨hsub, subNat, hH⟩ := HandlerStepAuto.step_sub hH
  replace hH := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) hH
  obtain ⟨haddFit, addNat, hH⟩ := HandlerStepAuto.step_add hH
  replace hH := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) hH
  obtain ⟨hreq, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨_, sp, hset, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨_, hpWrite⟩ := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  have fp : MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpWrite
  obtain ⟨_, sc, ca, leTc, fd', _, hSubTc, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, sv, va, leVb, _, _, hSubVb, hH⟩ := fieldStep (nd 0) d hH
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  svm_peel_body hH
  have midD := d.keep (svm_codec Dex) (nd 0) fp (by decide)
  dsimp only [Fin.val_zero, Fin.val_one] at midD
  have hRdD : Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct 0).data := hPre.dexRead.symm
  have hRdP : PortfolioHeader.read b.sPre (b.dataPtr 1) = PortfolioHeader.readBytes (b.acct 1).data :=
    hPre.stRead.symm
  have hD01 : b.key 0 ≠ b.key 1 := b.key_ne (by decide) (nd 0) (nd 1)
  have hD35 : b.key 3 ≠ b.key 5 := auth.distinctTokenAccounts
  have hLinkEq : (PortfolioHeader.readBytes (b.acct 1).data).dex = b.key 0 := by
    rw [← hRdP]
    have hk0 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).trans (b.slot_info (nd 0)).2.2.2.1
    have hDexR : readPubkey (b.sPreCpi defaultCpiHandler) (PortfolioHeader.ptr_dex (b.dataPtr 1)) =
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex :=
      b.sPreCpi_readPubkey defaultCpiHandler _
    exact (hDexR.symm.trans hLink.symm).trans hk0
  have hOwnEq : (PortfolioHeader.readBytes (b.acct 1).data).owner = b.key 2 := by
    rw [← hRdP]
    have hk2 : readPubkey (b.sPreCpi defaultCpiHandler) (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 :=
      (b.sPreCpi_readPubkey defaultCpiHandler _).trans (b.slot_info (nd 2)).2.2.2.1
    have hOwnR : readPubkey (b.sPreCpi defaultCpiHandler) (PortfolioHeader.ptr_owner (b.dataPtr 1)) =
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner :=
      b.sPreCpi_readPubkey defaultCpiHandler _
    exact (hOwnR.symm.trans hOwner.symm).trans hk2
  have hMintEq : (Dex.readBytes (b.acct 0).data).quoteMint = b.key 4 := hRdD ▸ auth.quoteMint.symm
  have hVaultEq : (Dex.readBytes (b.acct 0).data).vaultPda = b.key 5 := hRdD ▸ auth.vault.symm
  have hCapLe : byteArrayReadU64 ix 1 ≤ (PortfolioHeader.readBytes (b.acct 1).data).capital :=
    hRdP ▸ preP ▸ UInt64.le_iff_toNat_le.mpr hsub
  have hAddFit' :
      ((PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1).toNat +
        (PortfolioHeader.readBytes (b.acct 1).data).totalLockedMm.toNat < 2 ^ 64 := by
    rw [← hRdP, ← preP]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)]
    simpa only [subNat] using haddFit
  have hMarg' :
      (PortfolioHeader.readBytes (b.acct 1).data).totalIm ≤
        ((PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1) +
          (PortfolioHeader.readBytes (b.acct 1).data).totalLockedMm := by
    rw [← hRdP, ← preP]
    have hReqNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
    rw [addNat, subNat] at hReqNat
    apply UInt64.le_iff_toNat_le.mpr
    rw [u64_add_toNat_noWrap (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)]
      simpa only [subNat] using haddFit)]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)]
    exact hReqNat
  have hTcLe : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (b.acct 0).data).totalCapital := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [← hRdD, ← preD, ← midD]
    exact leTc
  have hVbLe : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (b.acct 0).data).vaultBalance := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [← hRdD, ← preD, ← midD]
    have hVbEq : (Dex.read sc (b.dataPtr 0)).vaultBalance = (Dex.read sp (b.dataPtr 0)).vaultBalance := by
      rw [ca]
    rwa [← hVbEq]
  have hDecEq : (Dex.read sv (b.dataPtr 0)).decimals = (Dex.readBytes (b.acct 0).data).decimals := by
    rw [va, ca, midD, preD, hRdD]
  have hBumpEq : (Dex.read sv (b.dataPtr 0)).vaultBump = (Dex.readBytes (b.acct 0).data).vaultBump := by
    rw [va, ca, midD, preD, hRdD]
  have hAfter :
      CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
        (byteArrayReadU64 ix 1) (Dex.readBytes (b.acct 0).data).decimals TAG_DEX_VAULT
        (AccountView.keyPtr (b.slotPtr 0)) (Dex.readBytes (b.acct 0).data).vaultBump sv = .ok () post := by
    rw [← hDecEq, ← hBumpEq]
    exact hH
  have hSpEq : sp = fresh.writeU64 (b.dataPtr 1 + PortfolioHeader.capitalOff)
      ((PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1) := by
    unfold PortfolioHeader.set_capital at hset
    have h1 := (storeU64_ok_iff ..).mp hset
    have hSubEq : (PortfolioHeader.read fresh (b.dataPtr 1)).capital - byteArrayReadU64 ix 1 =
        (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1 := by
      rw [← hRdP, ← preP]
    have hRemEq : _ = (PortfolioHeader.read fresh (b.dataPtr 1)).capital - byteArrayReadU64 ix 1 :=
      UInt64.toNat_inj.mp (subNat.trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)).symm)
    rw [h1, hRemEq, hSubEq]
    rfl
  have hScEq : sc = sp.writeU64 (b.dataPtr 0 + Dex.totalCapitalOff)
      ((Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1) := by
    unfold Dex.sub_totalCapital at hSubTc
    replace hSubTc := HandlerStepAuto.step_get (Dex.get_totalCapital_ok_iff (b.dataPtr 0)) hSubTc
    obtain ⟨hLe, hSN, hSubTc⟩ := HandlerStepAuto.step_sub hSubTc
    obtain ⟨_, _, hSt, hP⟩ := (bind_ok_iff ..).mp hSubTc
    have h1 := (storeU64_ok_iff ..).mp hSt
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
    have hRemEq : _ = (Dex.read sp (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 :=
      UInt64.toNat_inj.mp (hSN.trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)).symm)
    rw [h1, hRemEq, ← hRdD, ← preD, ← midD]
    rfl
  have hSvEq : sv = sc.writeU64 (b.dataPtr 0 + Dex.vaultBalanceOff)
      ((Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1) := by
    unfold Dex.sub_vaultBalance at hSubVb
    replace hSubVb := HandlerStepAuto.step_get (Dex.get_vaultBalance_ok_iff (b.dataPtr 0)) hSubVb
    obtain ⟨hLe, hSN, hSubVb⟩ := HandlerStepAuto.step_sub hSubVb
    obtain ⟨_, _, hSt, hP⟩ := (bind_ok_iff ..).mp hSubVb
    have h1 := (storeU64_ok_iff ..).mp hSt
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
    have hRemEq : _ = (Dex.read sc (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1 :=
      UInt64.toNat_inj.mp (hSN.trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)).symm)
    have hVbS : (Dex.read sc (b.dataPtr 0)).vaultBalance = (Dex.readBytes (b.acct 0).data).vaultBalance := by
      rw [ca, midD, preD, hRdD]
    rw [h1, hRemEq, hVbS]
    rfl
  have hSvMem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      sv.mem x = (withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1)]
        [(Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1),
         (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1)]).mem x := by
    intro x hx
    have hFr : fresh.mem x = (serializeTx c ms sg ix pid).mem x := by
      have hOut : ¬ stackOrRegion (TxCommitFrame.dirtyData b []) x := by
        intro hIn
        rcases hIn with hLt | hDirty
        · omega
        · obtain ⟨_, hMem, _⟩ := hDirty
          exact List.not_mem_nil hMem
      exact prep x hOut
    have hD0Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 0) = b.dataPtr 0 := rfl
    have hD1Eq : S.slots.dataPtr (prefixIndex 7 b.hLen 1) = b.dataPtr 1 := rfl
    simp only [Query.CpiUpdate2.midState, VerifiedCpiHandler2.toCpiUpdate2, withdrawCollateralHandler,
      Contract.writeWords, hD0Eq, hD1Eq]
    rw [hSvEq, hScEq, hSpEq]
    exact writeU64_mem_congr (writeU64_mem_congr (writeU64_mem_congr hFr))
  have hSvCpi : sv.cpiHandler =
      (withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1)]
        [(Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1),
         (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1)]
      ).cpiHandler := by
    rw [hSvEq, hScEq, hSpEq]
    exact hCpiEq
  have hSvProg : sv.callerProgramId =
      (withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1)]
        [(Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1),
         (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1)]
      ).callerProgramId := by
    rw [hSvEq, hScEq, hSpEq]
    exact hProgEq
  have hSvPriv : sv.callerSlotPrivileges =
      (withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1)]
        [(Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1),
         (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1)]
      ).callerSlotPrivileges := by
    rw [hSvEq, hScEq, hSpEq]
    exact hPrivEq
  have hSvLens : sv.callerSlotOrigDataLens =
      (withdrawCollateralHandler.toCpiUpdate2.midState S.slots (prefixIndex 7 b.hLen)
        (serializeTx c ms sg ix pid)
        [(PortfolioHeader.capitalOff, (PortfolioHeader.readBytes (b.acct 1).data).capital - byteArrayReadU64 ix 1)]
        [(Dex.totalCapitalOff, (Dex.readBytes (b.acct 0).data).totalCapital - byteArrayReadU64 ix 1),
         (Dex.vaultBalanceOff, (Dex.readBytes (b.acct 0).data).vaultBalance - byteArrayReadU64 ix 1)]
      ).callerSlotOrigDataLens := by
    rw [hSvEq, hScEq, hSpEq]
    exact hLensEq
  exact ⟨b, hLenNat, sig, wd, wa, fd.1, fd.2.1, fd.2.2, fa.1, fa.2.1, fa.2.2,
    hD01, hD35, hLinkEq, hOwnEq, hMintEq, hVaultEq, hpos, hCapLe, hAddFit', hMarg', hTcLe, hVbLe,
    sv, hSvMem, hSvCpi, hSvProg, hSvPriv, hSvLens, hAfter⟩

/-- **True `VerifiedCpiHandler2` Refinement to REAL `Percolator.Core.dispatch` (Op 7):**
    Every successful execution of REAL `Percolator.Core.dispatch` on Op 7 (`IxOp.withdrawCollateral`)
    satisfies `withdrawCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂)` on the 7-account
    prefix `x = Query.inputs c ms sg ix pid (prefixIndex 7 hLen)`, executes the exact SPL CPI
    continuation `withdrawCollateralHandler.after r c.slot res cur sCpi = .ok () post` from a state
    `sCpi` agreeing byte-for-byte on all non-stack memory (`≥ STACK_MEM_HI`) and CPI runtime context
    with `sMid = withdrawCollateralHandler.toCpiUpdate2.midState S.slots idx (serializeTx c ms sg ix pid) fs₁ fs₂`,
    and commits the exact `Dex`, `Portfolio`, and SPL Token v1 (`debit`/`credit`/`untouched`) post-states. -/
theorem withdrawCollateral_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLive : VaultLive c ms) (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ (hLen : 7 ≤ ms.length) (r : WithdrawRead) (res : UInt64 × UInt64 × UInt64)
      (fs₁ fs₂ : Contract.Words) (d' p' : ChainAcct) (sCpi : SvmState),
      let idx := prefixIndex 7 hLen
      let x := Query.inputs c ms sg ix pid idx
      let cur : Query.Cursor (Fin 7) := ⟨fun i => S.slots.slotPtr i.val, S.slots.ixSlice, S.slots.progIdPtr⟩
      let sMid := withdrawCollateralHandler.toCpiUpdate2.midState S.slots idx (serializeTx c ms sg ix pid) fs₁ fs₂
      withdrawCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) ∧
      fs₁ = [(PortfolioHeader.capitalOff, res.1)] ∧
      fs₂ = [(Dex.totalCapitalOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)] ∧
      (∀ a : Ptr, STACK_MEM_HI.toNat ≤ a.toNat → sCpi.mem a = sMid.mem a) ∧
      sCpi.cpiHandler = sMid.cpiHandler ∧
      sCpi.callerProgramId = sMid.callerProgramId ∧
      sCpi.callerSlotPrivileges = sMid.callerSlotPrivileges ∧
      sCpi.callerSlotOrigDataLens = sMid.callerSlotOrigDataLens ∧
      withdrawCollateralHandler.after r c.slot res cur sCpi = .ok () post ∧
      (commitTx c ms sg post).accts (x.key 0) = some d' ∧
      Dex.readBytes d'.data =
        { Dex.readBytes (x.acct 0).data with vaultBalance := res.2.2, totalCapital := res.2.1 } ∧
      (commitTx c ms sg post).accts (x.key 1) = some p' ∧
      PortfolioHeader.readBytes p'.data =
        { PortfolioHeader.readBytes (x.acct 1).data with capital := res.1 } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = legAt (x.acct 1).data j) ∧
      (∀ k a, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 5 → k ≠ x.key 3 → c.accts k = some a →
        ∃ a', (commitTx c ms sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
      (∀ k, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 5 → k ≠ x.key 3 → c.accts k = none →
        ∀ a', (commitTx c ms sg post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) ∧
      (x.key 6 = splTokenProgId →
        (∃ v', (commitTx c ms sg post).accts (x.key 5) = some v' ∧
          r.amount.toNat ≤ (x.acct 5).splAmount.toNat ∧
          v'.splAmount = (x.acct 5).splAmount - r.amount) ∧
        (∃ dst', (commitTx c ms sg post).accts (x.key 3) = some dst' ∧
          (x.acct 3).splAmount.toNat + r.amount.toNat < 2 ^ 64 ∧
          dst'.splAmount = (x.acct 3).splAmount + r.amount) ∧
        (∀ k a, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 5 → k ≠ x.key 3 →
          c.accts k = some a → (commitTx c ms sg post).accts k = some a)) := by
  obtain ⟨b, hLenIx, hSig, hW0, hW1, hSz0, hO0, hM0, hSz1, hO1, hM1,
    hD01, hD35, hLink, hOwn, hMint, hVault, hPosAmt, hCapLe, hAddFit, hMarg, hTcLe, hVbLe,
    sCpi, hCpiMem, hCpiH, hCpiProg, hCpiPriv, hCpiLens, hAfter⟩ :=
    withdraw_prefix_extract S hPos hOp hRun
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  obtain ⟨b', _, _, _, _, _, _, hRes, hLegs, _, _, _, _⟩ :=
    handleWithdrawCollateral_complete S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) .empty hH
  have hLen : 7 ≤ ms.length := b.hLen
  let idx := prefixIndex 7 hLen
  let x := Query.inputs c ms sg ix pid idx
  have hKeyEq (i : Fin 7) : x.key i = b.key i := rfl
  have hKeyEq' (i : Fin 7) : x.key i = b'.key i := rfl
  have hAcctEq (i : Fin 7) : x.acct i = b.acct i := rfl
  have hAcctEq' (i : Fin 7) : x.acct i = b'.acct i := rfl
  have hSz0U : UInt64.ofNat (x.acct 0).data.size = Dex.size := by
    rw [hAcctEq 0, hSz0]
    rfl
  have hSz1U : UInt64.ofNat (x.acct 1).data.size = PflOff.size := by
    rw [hAcctEq 1, hSz1]
    rfl
  have hWr0 : x.writable 0 = true := hW0
  have hWr1 : x.writable 1 = true := hW1
  have hSg2 : x.signer 2 = true := decide_eq_true hSig
  let r : WithdrawRead :=
    ⟨ byteArrayReadU64 x.ix 1
    , byteArrayReadU64 (x.acct 1).data PortfolioHeader.capitalOff.toNat
    , byteArrayReadU64 (x.acct 1).data PortfolioHeader.totalLockedMmOff.toNat
    , byteArrayReadU64 (x.acct 1).data PortfolioHeader.totalImOff.toNat
    , byteArrayReadU64 (x.acct 0).data Dex.totalCapitalOff.toNat
    , byteArrayReadU64 (x.acct 0).data Dex.vaultBalanceOff.toNat
    , byteArrayRead (x.acct 0).data Dex.decimalsOff.toNat
    , byteArrayRead (x.acct 0).data Dex.vaultBumpOff.toNat ⟩
  let res : UInt64 × UInt64 × UInt64 :=
    (r.freeCap - r.amount, r.totCap - r.amount, r.vaultBal - r.amount)
  let fs₁ : Contract.Words := [(PortfolioHeader.capitalOff, res.1)]
  let fs₂ : Contract.Words := [(Dex.totalCapitalOff, res.2.1), (Dex.vaultBalanceOff, res.2.2)]
  have hEval : withdrawCollateralHandler.eval x c.slot = .ok (r, res, fs₁, fs₂) := by
    rw [withdrawCollateral_eval_ok_iff]
    exact ⟨hLenIx, hWr0, hO0, hSz0U, hM0, hWr1, hO1, hSz1U, hM1, hSg2, hD01, hD35,
      hLink, hOwn, hMint, hVault, rfl, hPosAmt, hCapLe, hAddFit, hMarg, hTcLe, hVbLe,
      rfl, rfl, rfl⟩
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hRes.1.dexCommit
  obtain ⟨p', hpFound, _, _, hpRead⟩ := hRes.1.stateCommit
  obtain ⟨p'', hpFound'', hLegsEq⟩ := hLegs
  rw [← hKeyEq' 1] at hpFound hpFound''
  rw [hpFound] at hpFound''
  cases hpFound''
  refine ⟨hLen, r, res, fs₁, fs₂, d', p', sCpi, hEval, rfl, rfl,
    hCpiMem, hCpiH, hCpiProg, hCpiPriv, hCpiLens,
    by exact hAfter,
    by simpa only [← hKeyEq' 0] using hdFound,
    by
      rw [← hAcctEq' 0] at hdRead
      exact hdRead,
    hpFound,
    by
      rw [← hAcctEq' 1] at hpRead
      exact hpRead,
    fun j hj => by simpa only [legAt, ← hAcctEq' 1] using hLegsEq j hj,
    hRes.1.others,
    hRes.1.othersNone,
    fun hTok =>
      let hVp := hRes.2 hTok
      ⟨hVp.debit, hVp.credit, hVp.untouched⟩⟩

/-! ### 3. Promise 5 (`WithdrawCollateralBooksAndOwner`) & Promise 7 (`WithdrawCollateralRejectsUnsigned`) -/

private theorem dexSolvent_sub_capital {d : Dex} {amt : UInt64}
    (hTc : amt ≤ d.totalCapital) (hVb : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalCapital := d.totalCapital - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hTc, UInt64.toNat_sub_of_le _ _ hVb]
  have hTcN := UInt64.le_iff_toNat_le.mp hTc
  have hVbN := UInt64.le_iff_toNat_le.mp hVb
  omega

theorem withdrawCollateralBooksAndOwner_proved : WithdrawCollateralBooksAndOwner := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  obtain ⟨hLen, r, res, fs₁, fs₂, d', p', _, hEval, _, _, _, _, _, _, _, _,
    hdFound, hdRead, hpFound, hpRead, hLegs, hOthers, hOthersNone, hSpl⟩ :=
    withdrawCollateral_handler_refines_dispatch S hLive hNe22 hPos hOp hRun
  have hEv := (withdrawCollateral_eval_ok_iff _ _ _ _ _ _).mp hEval
  obtain ⟨_, _, _, _, _, _, _, _, _, hSg2, _, _, _, hOwn, hMint, hVault, hrEq,
    hPosAmt, hCapLe, hAddFit, hMarg, hTcLe, hVbLe, hResEq, _, _⟩ := hEv
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, _ | ⟨destTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | (simp at hLen)
    | skip
  have hExec : runCore c pid (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix =
      commitTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  have hSgMem : owner.key ∈ sg := of_decide_eq_true hSg2
  have hPosAmt' : 0 < byteArrayReadU64 ix 1 := by
    rw [hrEq] at hPosAmt
    exact hPosAmt
  have hCapLe' : byteArrayReadU64 ix 1 ≤ (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital := by
    rw [hrEq] at hCapLe
    exact hCapLe
  have hTcLe' : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).totalCapital := by
    rw [hrEq] at hTcLe
    exact hTcLe
  have hVbLe' : byteArrayReadU64 ix 1 ≤ (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance := by
    rw [hrEq] at hVbLe
    exact hVbLe
  have hMargNat :
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).totalIm.toNat ≤
        ((PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital - byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).totalLockedMm.toNat := by
    have hM := UInt64.le_iff_toNat_le.mp hMarg
    rw [u64_add_toNat_noWrap hAddFit] at hM
    rw [hrEq] at hM
    exact hM
  have hdEq : Dex.readBytes d'.data =
      { Dex.readBytes (c.acctOrEmpty dex.key).data with
        vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance - byteArrayReadU64 ix 1,
        totalCapital := (Dex.readBytes (c.acctOrEmpty dex.key).data).totalCapital - byteArrayReadU64 ix 1 } := by
    rw [hdRead, hResEq, hrEq]
    rfl
  have hpEq : PortfolioHeader.readBytes p'.data =
      { PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data with
        capital := (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).capital - byteArrayReadU64 ix 1 } := by
    rw [hpRead, hResEq, hrEq]
    rfl
  refine ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, d', p', rfl,
    hPosAmt', hOwn, hSgMem, hVault.symm, hMint.symm, hCapLe', hTcLe', hVbLe', hMargNat,
    hExec ▸ hdFound, hdEq,
    fun hSol => by
      rw [hdEq]
      exact dexSolvent_sub_capital hTcLe' hVbLe' hSol,
    hExec ▸ hpFound, hpEq, hLegs,
    hExec ▸ hOthers,
    hExec ▸ hOthersNone,
    fun hTok => by
      rw [hExec]
      rw [hrEq] at hSpl
      exact hSpl hTok⟩

theorem withdrawCollateralRejectsUnsigned_proved : WithdrawCollateralRejectsUnsigned := by
  intro c pid dex pfl owner destTok mint vault tok rest sg ix ms S hPos hOp hBad
  have hFail : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post := by
    intro post hRun
    obtain ⟨b, hLenIx, hSig, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hPosAmt, hCapLe, hAddFit, hMarg, _, _, _, _⟩ := withdraw_prefix_extract S hPos hOp hRun
    have hKey2 : b.key 2 = owner.key := rfl
    have hAcct1 : b.acct 1 = c.acctOrEmpty pfl.key := rfl
    rw [hKey2] at hSig
    rw [hAcct1] at hCapLe hAddFit hMarg
    rcases hBad with hNoSig | ⟨_, hZero | hShort | hMargShort⟩
    · exact hNoSig hSig
    · rw [hZero] at hPosAmt
      exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
    · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hCapLe) (UInt64.lt_iff_toNat_lt.mp hShort)
    · have hM := UInt64.le_iff_toNat_le.mp hMarg
      rw [u64_add_toNat_noWrap hAddFit] at hM
      omega
  cases hRes : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hRes (hFail post)
  | err e post =>
    refine ⟨by simp [coreOk, Contract.succeeded, hRes], by simp [runCore, executeChainTxn, hRes]⟩

/-! ### 4. Promise 6 (`WithdrawCollateralIMAtCurrentMarks`) -/

private theorem ceilDiv_eq_nat (a d : Nat) (hd : 0 < d) :
    Impl.ceilDiv a d = (a + d - 1) / d := by
  unfold Impl.ceilDiv
  by_cases ha : a = 0
  · subst ha
    simp only [true_or, ↓reduceIte, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hNe : ¬ (a = 0 ∨ d = 0) := by omega
    rw [ite_eq_right hNe]

private theorem mulDiv64Ceil_eq_ceilDiv {a b d q : UInt64} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q t) :
    q.toNat = Impl.ceilDiv (a.toNat * b.toNat) d.toNat ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) := by
  obtain ⟨hdPos, hEq, hSp', hMem⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d q s t hSp h
  exact ⟨hEq.trans (ceilDiv_eq_nat (a.toNat * b.toNat) d.toNat hdPos).symm, hSp', hMem⟩

private theorem effQtyCeil_eq_legEffQtyNat {L : Leg} {M : Market} {eff : UInt64} {s t : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat)
    (h : effQtyCeil L.rawBasis (legOi L M) (legRaw L M) s = .ok eff t) :
    eff.toNat = legEffQtyNat L M ∧
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) := by
  unfold effQtyCeil at h
  unfold legEffQtyNat
  dsimp only
  split at h
  · rename_i hRaw0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨by simp [hRaw0], Or.inl rfl, fun _ _ => rfl⟩
  · split at h
    · rename_i hRawNe hGe
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨by simp [hRawNe, hGe], Or.inl rfl, fun _ _ => rfl⟩
    · rename_i hRawNe hLt
      obtain ⟨hEq, hSp', hMem⟩ := mulDiv64Ceil_eq_ceilDiv hSp h
      exact ⟨by simp [hRawNe, hLt, hEq], hSp', hMem⟩

private theorem sp_sub8_toNat {sp : UInt64} (h : 8 ≤ sp.toNat) : (sp - 8).toNat = sp.toNat - 8 :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

private theorem computeMarginWithAdlFloor_eq {L : Leg} {M : Market} {eff bps exp0 : UInt64}
    {s t : SvmState} (hSp : 16 ≤ s.stackSp.toNat) (hEff : eff.toNat = legEffQtyNat L M)
    (h : computeMarginWithAdlFloor eff (legOi L M) (legRaw L M) M.markPrice bps M.minMm s = .ok exp0 t) :
    exp0.toNat =
      (let e := legEffQtyNat L M
       let raw0 :=
         if e = 0 then 0
         else Impl.ceilDiv (Impl.ceilDiv (e * M.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
           legAdlDustNat e (legOi L M) (legRaw L M)
       if e = 0 then 0 else if raw0 < M.minMm.toNat then M.minMm.toNat else raw0) ∧
    s.stackSp.toNat - 16 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
    (∀ x : UInt64, s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeMarginWithAdlFloor at h
  by_cases hEz : eff = 0
  · subst hEz
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    have hE0 : legEffQtyNat L M = 0 := hEff.symm
    exact ⟨by simp [hE0], Nat.sub_le _ _, Nat.le_refl _, fun _ _ => rfl⟩
  · have hEbe : (eff == 0) = false := beq_false_of_ne hEz
    have hEnz : legEffQtyNat L M ≠ 0 := by
      intro hz
      exact hEz (UInt64.toNat_inj.mp (hEff.trans hz))
    simp only [hEbe, Bool.false_eq_true, ↓reduceIte] at h
    unfold computeMarginReq at h
    simp only [hEbe, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, s2, hReq, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨q1, s1, h1, h2⟩ := (bind_ok_iff ..).mp hReq
    obtain ⟨hQ1, hSp1, hMem1⟩ := mulDiv64Ceil_eq_ceilDiv (by omega) h1
    have hSp1Lo : 8 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
      rcases hSp1 with e | e
      · rw [e]
        omega
      · rw [e, sp_sub8_toNat (by omega)]
        omega
    obtain ⟨hR0, hSp2, hMem2⟩ := mulDiv64Ceil_eq_ceilDiv hSp1Lo.1 h2
    obtain ⟨r, s3, hAdd, hP⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hFit, hR, _, rfl⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    have hDust : (adlDustMargin eff (legOi L M) (legRaw L M)).toNat =
        legAdlDustNat (legEffQtyNat L M) (legOi L M) (legRaw L M) := by
      simp [legAdlDustNat, ← hEff]
    have hRNat : r.toNat =
        Impl.ceilDiv (Impl.ceilDiv (legEffQtyNat L M * M.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat +
          legAdlDustNat (legEffQtyNat L M) (legOi L M) (legRaw L M) := by
      rw [hR, u64_add_toNat_noWrap hFit, hR0, hQ1, hEff, hDust]
    have hSp2Lo : s.stackSp.toNat - 16 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
      rcases hSp1 with e1 | e1
      · rcases hSp2 with e2 | e2
        · rw [e2, e1]
          omega
        · rw [e2, sp_sub8_toNat hSp1Lo.1, e1]
          omega
      · rcases hSp2 with e2 | e2
        · rw [e2, e1, sp_sub8_toNat (by omega)]
          omega
        · rw [e2, sp_sub8_toNat hSp1Lo.1, e1, sp_sub8_toNat (by omega)]
          omega
    refine ⟨?_, hSp2Lo.1, hSp2Lo.2, fun x hx => ?_⟩
    · simp only [hEnz, ↓reduceIte]
      split
      · rename_i hLt
        have hLtN : r.toNat < M.minMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        rw [ite_eq_left (hRNat ▸ hLtN)]
      · rename_i hGe
        have hGeN : ¬ r.toNat < M.minMm.toNat := fun hlt => hGe (UInt64.lt_iff_toNat_lt.mpr hlt)
        rw [ite_eq_right (hRNat ▸ hGeN), hRNat]
    · have hx1 : s1.stackSp ≤ x :=
        UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp1Lo.2 (UInt64.le_iff_toNat_le.mp hx))
      exact (hMem2 x (Or.inr hx1)).trans (hMem1 x (Or.inr hx))

private theorem verifyLegFresh_cachedIm_eq_legExpIm {pfl lp mkt progId cur : UInt64} {s t : SvmState}
    (hSp : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLp : SpanValid lp Leg.size)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur true s = .ok () t) :
    (Leg.read s lp).cachedIm.toNat =
      legExpIm (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt)) := by
  have hSpec := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec pfl lp mkt progId cur true s t h
  obtain ⟨_, _, _, s1, effRaw, s2, expMm0, hEff, hMm, _, hIm⟩ :=
    hSpec.resolve_right fun bad => Bool.noConfusion bad.2.1
  obtain ⟨hEffNat, hSp1, hMem1⟩ := effQtyCeil_eq_legEffQtyNat (by omega) hEff
  have hSp1B : 32 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ s.stackSp.toNat := by
    rcases hSp1 with e | e
    · rw [e]
      omega
    · rw [e, sp_sub8_toNat (by omega)]
      omega
  obtain ⟨_, hSp2Lo, hSp2Hi, hMem2⟩ := computeMarginWithAdlFloor_eq (by omega) hEffNat hMm
  obtain ⟨s3, expIm0, hImRun, hCached⟩ := hIm rfl
  obtain ⟨hExpIm0, _, _, hMem3⟩ := computeMarginWithAdlFloor_eq (by omega) hEffNat hImRun
  have hLpEq : Leg.read s3 lp = Leg.read s lp := by
    refine Leg.read_eq_of_mem_agree hLp fun x hx => ?_
    have hAcc : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (by decide) (Nat.le_trans hLp.1 hx.1)
    have hxS : s.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSpHi hAcc)
    have hx1 : s1.stackSp ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp1B.2 (Nat.le_trans hSpHi hAcc))
    have hx2 : s2.stackSp ≤ x :=
      UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp2Hi (Nat.le_trans hSp1B.2 (Nat.le_trans hSpHi hAcc)))
    exact ((hMem3 x hx2).trans ((hMem2 x hx1).trans (hMem1 x (Or.inr hxS)))).symm
  rw [hLpEq] at hCached
  rw [hCached]
  unfold legExpIm legMarginNat
  dsimp only at hExpIm0 ⊢
  by_cases hCond : ((Leg.read s lp).rawBasis > 0 && expIm0 < (Market.read s (AccountView.dataPtr mkt)).minMm) = true
  · have ⟨hRawPos, hLtMin⟩ := (Bool.and_eq_true ..).mp hCond
    have hRawPosN : 0 < (Leg.read s lp).rawBasis.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hRawPos)
    have hLtMinN : expIm0.toNat < (Market.read s (AccountView.dataPtr mkt)).minMm.toNat :=
      UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtMin)
    rw [ite_eq_left hCond, ite_eq_left ⟨hRawPosN, hExpIm0 ▸ hLtMinN⟩]
  · have hNot : ¬ (0 < (Leg.read s lp).rawBasis.toNat ∧
        expIm0.toNat < (Market.read s (AccountView.dataPtr mkt)).minMm.toNat) := by
      rintro ⟨h1, h2⟩
      apply hCond
      exact (Bool.and_eq_true ..).mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h1),
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h2)⟩
    rw [ite_eq_right hCond, ite_eq_right (hExpIm0 ▸ hNot), hExpIm0]

private theorem u64_ofNat_small (n : Nat) (hn : n ≤ 255) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    change n < 2 ^ 64
    omega)]

private theorem nonDup_slot_header_nw {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) {k : Nat}
    (hk : k < ms.length) :
    STACK_MEM_HI.toNat ≤ (S.slots.slotPtr k).toNat ∧ (S.slots.slotPtr k).toNat + 88 < 2 ^ 64 := by
  have hInf := S.slots.slot_info (i := ⟨k, hk⟩) (S.nonDup ⟨k, hk⟩)
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  change STACK_MEM_HI.toNat ≤ (S.slots.slotPtr (⟨k, hk⟩ : Fin ms.length).val).toNat ∧
    (S.slots.slotPtr (⟨k, hk⟩ : Fin ms.length).val).toNat + 88 < 2 ^ 64
  exact ⟨Nat.le_trans hS hInf.1, by omega⟩

private theorem findMktInTrailLoop_slot_idx {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (S : LocalTxSetup c ms sg ix pid)
    (b : TxSlotBundle c ms sg ix pid 7)
    {key m : Ptr} (hBound : b.specs.length ≤ 255)
    (hAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (n k : Nat) (hEq : b.specs.length - k = n) (hk : k ≤ b.specs.length)
    (hRun : findMktInTrailLoop (if UInt64.ofNat n > 0 then nthCursorAt ACC_MEM_LO b.specs k else 0)
      key (UInt64.ofNat n) s = .ok m s) (hm : m ≠ 0) :
    ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
      (b.specs[r.val]).isDup = false := by
  induction n generalizing k with
  | zero =>
    rw [findMktInTrailLoop] at hRun
    have hNotPos : ¬ (UInt64.ofNat 0 > 0) := by decide
    rw [dite_eq_right hNotPos] at hRun
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
    exact absurd rfl hm
  | succ n' ih =>
    have hkLt : k < b.specs.length := by omega
    have hkMs : k < ms.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length] using hkLt
    have hPos : UInt64.ofNat (n' + 1) > 0 := by
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [u64_ofNat_small (n' + 1) (by omega)]
      change 0 < n' + 1
      omega
    simp only [hPos, ↓reduceIte] at hRun
    rw [findMktInTrailLoop, dite_eq_left hPos] at hRun
    obtain ⟨b0, s1, hLd, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hb0 : b0 = s.mem (nthCursorAt ACC_MEM_LO b.specs k) ∧ s = s1 := by
      unfold rawLoadU8 at hLd
      cases hLd
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hS1Eq⟩ := hb0
    rw [← hS1Eq] at hRun
    have hCurLo : STACK_MEM_HI.toNat ≤ (nthCursorAt ACC_MEM_LO b.specs k).toNat := by
      have hToNat := b.validInput.accPtr_toNat (Nat.le_of_lt hkLt)
      have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      change STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO b.specs k).toNat
      rw [hToNat]
      omega
    have hStepNext :
        (do
          let nxt ← AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k)
          findMktInTrailLoop nxt key (UInt64.ofNat (n' + 1) - 1)) s = .ok m s →
        ∃ r : Fin b.specs.length, k ≤ r.val ∧ m = nthCursorAt ACC_MEM_LO b.specs r.val ∧
          (b.specs[r.val]).isDup = false := by
      intro hCont
      obtain ⟨nxt, s3, hSkip, hCont⟩ := (bind_ok_iff ..).mp hCont
      have hPreSkip : AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k) b.sPre =
          .ok (nthCursorAt ACC_MEM_LO b.specs (k + 1)) b.sPre := b.validInput.nextCursor_at hkLt
      have hSkipEq : AccountView.nextCursor (nthCursorAt ACC_MEM_LO b.specs k) s =
          .ok (nthCursorAt ACC_MEM_LO b.specs (k + 1)) s := by
        have hB0 : s.mem (nthCursorAt ACC_MEM_LO b.specs k) = b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) :=
          hAgree _ hCurLo
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hPreSkip ⊢
        simp only [bind_ok_iff, SvmState.readU8] at hPreSkip ⊢
        obtain ⟨a, st1, h1, h2⟩ := hPreSkip
        cases h1
        refine ⟨b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k), s, by rw [hB0], ?_⟩
        by_cases hNd : (b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
        · have hNW : (nthCursorAt ACC_MEM_LO b.specs k).toNat + 88 < 2 ^ 64 :=
            (nonDup_slot_header_nw S hkMs).2
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have hAdd80 : (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset).toNat =
              (nthCursorAt ACC_MEM_LO b.specs k).toNat + 80 := u64_add_toNat_noWrap (by omega)
          have hLenEq : s.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) =
              b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset) := by
            refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
            obtain ⟨hxLo, _⟩ := hx
            exact hAgree x (by omega)
          simp only [hNd, ↓reduceIte, bind_ok_iff] at h2 ⊢
          obtain ⟨dlen, st2, h3, h4⟩ := h2
          cases h3
          exact ⟨b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs k + ABI.accDataLenOffset), s,
            by rw [hLenEq], by simpa [pure_ok_iff] using h4⟩
        · simp only [hNd, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          simpa [pure_ok_iff] using h2
      rw [hSkipEq] at hSkip
      cases hSkip
      have hSub : UInt64.ofNat (n' + 1) - 1 = UInt64.ofNat n' := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [u64_ofNat_small (n' + 1) (by omega)]
          change 1 ≤ n' + 1
          omega))]
        rw [u64_ofNat_small (n' + 1) (by omega), u64_ofNat_small n' (by omega)]
        change n' + 1 - 1 = n'
        omega
      rw [hSub] at hCont
      by_cases hn0 : n' = 0
      · subst hn0
        rw [findMktInTrailLoop] at hCont
        have hNotPos0 : ¬ (UInt64.ofNat 0 > 0) := by decide
        rw [dite_eq_right hNotPos0] at hCont
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hCont
        exact absurd rfl hm
      · have hPos' : UInt64.ofNat n' > 0 := by
          apply UInt64.lt_iff_toNat_lt.mpr
          rw [u64_ofNat_small n' (by omega)]
          change 0 < n'
          omega
        have hRun' : findMktInTrailLoop
            (if UInt64.ofNat n' > 0 then nthCursorAt ACC_MEM_LO b.specs (k + 1) else 0)
            key (UInt64.ofNat n') s = .ok m s := by
          simpa only [hPos', ↓reduceIte] using hCont
        obtain ⟨r, hrGe, hmEq, hNd⟩ := ih (k + 1) (by omega) (by omega) hRun'
        exact ⟨r, by omega, hmEq, hNd⟩
    by_cases hHit : (s.mem (nthCursorAt ACC_MEM_LO b.specs k) == ABI.nonDupMarker) = true
    · rw [ite_eq_left hHit] at hRun
      obtain ⟨eqK, s2, hEqK, hRun⟩ := (bind_ok_iff ..).mp hRun
      have hs2 : s2 = s := (pubkeyEq_ok_iff ..).mp hEqK |>.2
      subst hs2
      by_cases hEqB : eqK = true
      · rw [ite_eq_left hEqB] at hRun
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hRun
        have hMarkPre : b.sPre.mem (nthCursorAt ACC_MEM_LO b.specs k) = ABI.nonDupMarker :=
          (hAgree _ hCurLo).symm.trans (beq_iff_eq.mp hHit)
        exact ⟨⟨k, hkLt⟩, Nat.le_refl _, rfl, nonDup_of_marker_on_validInput b.validInput hkLt hMarkPre⟩
      · rw [ite_eq_right hEqB] at hRun
        exact hStepNext hRun
    · rw [ite_eq_right hHit] at hRun
      exact hStepNext hRun

private theorem checkAllLegsFreshLoop_expIm {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (b : TxSlotBundle c ms sg ix pid 7)
    {fc cur i : Ptr} {s t : SvmState}
    (hf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (hFcNe : fc ≠ 0)
    (hAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (hNoArr : s.readU64 (fc + 16) = 0)
    (hStart : s.readU64 (fc + 24) =
      if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0)
    (hCnt : s.readU64 (fc + 32) = UInt64.ofNat (b.specs.length - 7))
    (hCtxLo : s.stackSp.toNat ≤ fc.toNat) (hCtxHi : fc.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (MAX_LEGS.toNat - i.toNat) * 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : checkAllLegsFreshLoop (b.dataPtr 1) fc cur i true s = .ok () t) :
    ∀ j : UInt64, i ≤ j → j < MAX_LEGS →
      let L := Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)
      isOpenLeg L = true →
      L.cachedIm.toNat = legExpIm L (Market.readBytes (c.acctOrEmpty L.market).data) := by
  by_cases stop : i ≥ MAX_LEGS
  · intro j hji hj
    have := UInt64.le_iff_toNat_le.mp stop
    have := UInt64.le_iff_toNat_le.mp hji
    have := UInt64.lt_iff_toNat_lt.mp hj
    omega
  have hLt : i < MAX_LEGS := UInt64.not_le.mp stop
  have hIn : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt
  have hSucc : (i + 1).toNat = i.toNat + 1 := LoopAuto.idx_succ_toNat hLt
  have hLpSpan : SpanValid (legPtrAt (b.dataPtr 1) i) Leg.size :=
    portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hIn
  have hLegEq : Leg.read s (legPtrAt (b.dataPtr 1) i) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) i) :=
    Leg.read_eq_of_mem_agree hLpSpan fun x hx =>
      (hAgree x (Nat.le_trans hLpSpan.1 hx.1)).symm
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at hRun
  have hStep : ∃ mid, (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → mid.mem x = s.mem x) ∧
      s.stackSp.toNat - 48 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ s.stackSp.toNat ∧
      (isOpenLeg (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)) = true →
        (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)).cachedIm.toNat =
          legExpIm (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i))
            (Market.readBytes (c.acctOrEmpty (Leg.read b.sPre (legPtrAt (b.dataPtr 1) i)).market).data)) ∧
      checkAllLegsFreshLoop (b.dataPtr 1) fc cur (i + 1) true mid = .ok () t := by
    obtain ⟨act, s1, hAct, hRun⟩ := (bind_ok_iff ..).mp hRun
    have hActEq : act = (Leg.read s (legPtrAt (b.dataPtr 1) i)).active ∧ s = s1 := by
      cases hAct
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hS1Eq⟩ := hActEq
    rw [← hS1Eq] at hRun
    by_cases hActNz : ((Leg.read s (legPtrAt (b.dataPtr 1) i)).active != 0) = true
    · rw [ite_eq_left hActNz] at hRun
      obtain ⟨side, s2, hSide, hRun⟩ := (bind_ok_iff ..).mp hRun
      have hSideEq : side = (Leg.read s (legPtrAt (b.dataPtr 1) i)).side ∧ s = s2 := by
        cases hSide
        exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hS2Eq⟩ := hSideEq
      rw [← hS2Eq] at hRun
      by_cases hSideNf : ((Leg.read s (legPtrAt (b.dataPtr 1) i)).side != SIDE_FLAT) = true
      · rw [ite_eq_left hSideNf] at hRun
        obtain ⟨_, s3, hSlot, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hSlot
        obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
        simp only [↓reduceIte] at hRun
        obtain ⟨_, s4, hBk, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hBk
        obtain ⟨_, s5, hLm, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hLm
        obtain ⟨_, s6, hCm, hRun⟩ := (bind_ok_iff ..).mp hRun
        cases hCm
        obtain ⟨_, hRun⟩ := SvmPeel.bind_require_ok hRun
        have hFcNz : (fc != 0) = true := bne_iff_ne.mpr hFcNe
        rw [ite_eq_left hFcNz] at hRun
        obtain ⟨⟨⟩, mid, hVmf, hNext⟩ := (bind_ok_iff ..).mp hRun
        have hFoot := Percolator.Verify.PromiseCoreKernelFootprints.verifyLegMktFresh_foot (by omega) hVmf
        have hMidMem : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → mid.mem x = s.mem x := fun x hx =>
          hFoot.1.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)
        refine ⟨mid, hMidMem, hFoot.2.1, hFoot.2.2, fun _ => ?_, hNext⟩
        unfold verifyLegMktFresh at hVmf
        obtain ⟨pidPtr, sA, hPid, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hPid
        obtain ⟨mktArr, sB, hArr, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hArr
        obtain ⟨nArr, sC, hNArr, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hNArr
        obtain ⟨trSt, sD, hTrSt, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hTrSt
        obtain ⟨trCnt, sE, hTrCnt, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        cases hTrCnt
        have hNArr0 : s.readU64 (fc + FreshCtx.nArrOff) = 0 := hNoArr
        have hTrStEq : s.readU64 (fc + FreshCtx.trailStartOff) =
            if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0 := hStart
        have hTrCntEq : s.readU64 (fc + FreshCtx.trailCntOff) = UInt64.ofNat (b.specs.length - 7) := hCnt
        simp only [hNArr0, hTrStEq, hTrCntEq] at hVmf
        have hNotZ : ¬ ((0 : UInt64) > 0) := by decide
        rw [ite_eq_right hNotZ] at hVmf
        obtain ⟨m0, s0, hM0, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        obtain ⟨rfl, hS0Eq⟩ := (pure_ok_iff ..).mp hM0
        rw [hS0Eq] at hVmf
        have hNotNz0 : ¬ (((0 : UInt64) != 0) = true) := by decide
        rw [ite_eq_right hNotNz0] at hVmf
        have hTrPos : UInt64.ofNat (b.specs.length - 7) > 0 :=
          Classical.byContradiction fun hNotPos => by
            rw [ite_eq_right hNotPos] at hVmf
            obtain ⟨m0', s0', hM0', hVmf⟩ := (bind_ok_iff ..).mp hVmf
            obtain ⟨rfl, hS0'⟩ := (pure_ok_iff ..).mp hM0'
            obtain ⟨hBad, _⟩ := SvmPeel.bind_require_ok hVmf
            exact (by decide : ((0 : UInt64) != 0) ≠ true) hBad
        rw [ite_eq_left hTrPos] at hVmf
        obtain ⟨mFound, sF, hFind, hVmf⟩ := (bind_ok_iff ..).mp hVmf
        obtain ⟨hNe0, hVmf⟩ := SvmPeel.bind_require_ok hVmf
        have hmNe0 : mFound ≠ 0 := by simpa [bne_iff_ne] using hNe0
        obtain ⟨hSfEq, hFindRd⟩ := Percolator.Verify.AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback hFind
        rw [hSfEq] at hFind hVmf
        obtain ⟨hKeyEq, _⟩ := hFindRd hmNe0
        have hBnd : b.specs.length ≤ 255 := by
          simpa only [TxSlotBundle.specs, txAccSpecs_length] using S.bounds.1
        obtain ⟨r, _, rfl, hNdR⟩ :=
          findMktInTrailLoop_slot_idx S b hBnd hAgree (b.specs.length - 7) 7 rfl
            (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen) hFind hmNe0
        have hImEq := verifyLegFresh_cachedIm_eq_legExpIm (by omega) hSpHi hLpSpan hVmf
        have hLenM : s.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) = Market.size := by
          unfold verifyLegFreshAgainstMkt at hVmf
          obtain ⟨_, hVmf⟩ := PeelFrameAuto.bind_requireKeyEq_ok hVmf
          obtain ⟨dLen, _, hDL, hVmf⟩ := (bind_ok_iff ..).mp hVmf
          cases hDL
          obtain ⟨hEqSz, _⟩ := SvmPeel.bind_require_ok hVmf
          exact beq_iff_eq.mp hEqSz
        have hrMs : r.val < ms.length := by
          simpa only [TxSlotBundle.specs, txAccSpecs_length] using r.isLt
        have hFacts := ConstructiveChainAuto.slotFacts S.slots hrMs (S.nonDup ⟨r.val, hrMs⟩)
        have hPtrEq : nthCursorAt ACC_MEM_LO b.specs r.val = S.slots.slotPtr r.val := rfl
        have ⟨hLoR, hNWR⟩ := nonDup_slot_header_nw S hrMs
        rw [← hPtrEq] at hLoR hNWR
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hAdd80 : (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset).toNat =
            (nthCursorAt ACC_MEM_LO b.specs r.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
        have hDataLenPre : b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) =
            Market.size := by
          rw [← hLenM]
          refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact (hAgree x (by omega)).symm
        have hSzEq : (S.slots.acct ⟨r.val, hrMs⟩).data.size = Market.size.toNat := by
          have hDL : b.sPre.readU64 (nthCursorAt ACC_MEM_LO b.specs r.val + ABI.accDataLenOffset) =
              UInt64.ofNat (S.slots.acct ⟨r.val, hrMs⟩).data.size := hFacts.dataLen
          rw [hDataLenPre] at hDL
          have hFit : (S.slots.acct ⟨r.val, hrMs⟩).data.size < UInt64.size := by
            have := S.bounds.2.1 (ms[r.val]'hrMs) (List.getElem_mem ..)
            change (c.acctOrEmpty (ms[r.val]'hrMs).key).data.size < 2 ^ 64
            omega
          have hN := congrArg UInt64.toNat hDL
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFit] at hN
          exact hN.symm
        have hSpanM : SpanValid (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) Market.size :=
          hFacts.spanValid (Nat.le_of_eq hSzEq.symm)
        have hMktAgree : Market.read s (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) =
            Market.read b.sPre (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) :=
          Market.read_eq_of_mem_agree hSpanM fun x hx =>
            (hAgree x (Nat.le_trans hSpanM.1 hx.1)).symm
        have hMktBytes : Market.read b.sPre (AccountView.dataPtr (nthCursorAt ACC_MEM_LO b.specs r.val)) =
            Market.readBytes (c.acctOrEmpty (S.slots.key ⟨r.val, hrMs⟩)).data :=
          hFacts.readStruct (svm_codec Market) (Nat.le_of_eq hSzEq.symm)
        have hKeySpec : accKey s (nthCursorAt ACC_MEM_LO b.specs r.val) = S.slots.key ⟨r.val, hrMs⟩ := by
          have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd8 : (AccountView.keyPtr (nthCursorAt ACC_MEM_LO b.specs r.val)).toNat =
              (nthCursorAt ACC_MEM_LO b.specs r.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hAccK : accKey s (nthCursorAt ACC_MEM_LO b.specs r.val) =
              accKey b.sPre (nthCursorAt ACC_MEM_LO b.specs r.val) := by
            unfold accKey
            refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
            obtain ⟨hxLo, _⟩ := hx
            exact hAgree x (by omega)
          exact hAccK.trans hFacts.key
        have hLegMkt : (Leg.read s (legPtrAt (b.dataPtr 1) i)).market = S.slots.key ⟨r.val, hrMs⟩ := by
          have hRdMkt : readPubkey s (legPtrAt (b.dataPtr 1) i + LegOff.market) =
              (Leg.read s (legPtrAt (b.dataPtr 1) i)).market := rfl
          exact hRdMkt.symm.trans (hKeyEq.symm.trans hKeySpec)
        rw [hMktAgree, hMktBytes, ← hLegMkt, hLegEq] at hImEq
        exact hImEq
      · rw [ite_eq_right hSideNf] at hRun
        refine ⟨s, fun _ _ => rfl, Nat.sub_le _ _, Nat.le_refl _, fun hOpen => ?_, hRun⟩
        rw [← hLegEq] at hOpen
        have hS := (Bool.and_eq_true ..).mp hOpen
        exact absurd hS.2 hSideNf
    · rw [ite_eq_right hActNz] at hRun
      refine ⟨s, fun _ _ => rfl, Nat.sub_le _ _, Nat.le_refl _, fun hOpen => ?_, hRun⟩
      rw [← hLegEq] at hOpen
      have hA := (Bool.and_eq_true ..).mp hOpen
      exact absurd hA.1 hActNz
  obtain ⟨mid, hMidMem, hMidLo, hMidHi, hHere, hNext⟩ := hStep
  have hMidAgree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → mid.mem x = b.sPre.mem x := fun x hx =>
    (hMidMem x (Nat.le_trans hSpHi hx)).trans (hAgree x hx)
  have hRdCtx (o : Ptr) (ho : o.toNat + 8 ≤ 40) : mid.readU64 (fc + o) = s.readU64 (fc + o) := by
    have hNW : fc.toNat + o.toNat < 2 ^ 64 := by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    have hAddO : (fc + o).toNat = fc.toNat + o.toNat := u64_add_toNat_noWrap hNW
    refine readU64_eq_of_memEqRange (by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega) fun x hx => ?_
    obtain ⟨hxLo, _⟩ := hx
    exact hMidMem x (by omega)
  have hTail := checkAllLegsFreshLoop_expIm S b (fc := fc) (cur := cur) (i := i + 1)
    hf hFcNe hMidAgree ((hRdCtx 16 (by decide)).trans hNoArr) ((hRdCtx 24 (by decide)).trans hStart)
    ((hRdCtx 32 (by decide)).trans hCnt) (Nat.le_trans hMidHi hCtxLo) hCtxHi (by omega)
    (Nat.le_trans hMidHi hSpHi) hNext
  intro j hji hj
  by_cases hEq : j = i
  · subst hEq
    exact hHere
  · exact hTail j (by
      apply UInt64.le_iff_toNat_le.mpr
      have := UInt64.le_iff_toNat_le.mp hji
      have hNe : j.toNat ≠ i.toNat := fun he => hEq (UInt64.toNat_inj.mp he)
      omega) hj
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega

private theorem foldl_ite_congr (l : List Nat) (p : Nat → Bool) (f g : Nat → Nat) (init : Nat)
    (h : ∀ j ∈ l, p j = true → f j = g j) :
    l.foldl (fun acc j => if p j then acc + f j else acc) init =
    l.foldl (fun acc j => if p j then acc + g j else acc) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases hp : p a = true
    · rw [ite_eq_left hp, ite_eq_left hp, h a (List.mem_cons_self ..) hp]
      exact ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)
    · rw [ite_eq_right hp, ite_eq_right hp]
      exact ih _ fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem sumOpenExpIm_eq_sumOpenCachedIm (c : Chain) (d : ByteArray)
    (h : ∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt d j) = true →
      (legAt d j).cachedIm.toNat =
        legExpIm (legAt d j) (Market.readBytes (c.acctOrEmpty (legAt d j).market).data)) :
    sumOpenExpIm c d = sumOpenCachedIm d :=
  foldl_ite_congr (List.range MAX_LEGS.toNat) (fun j => isOpenLeg (legAt d j))
    (fun j => legExpIm (legAt d j) (Market.readBytes (c.acctOrEmpty (legAt d j).market).data))
    (fun j => (legAt d j).cachedIm.toNat) 0
    fun j hj hO => (h j (List.mem_range.mp hj) hO).symm

private theorem legAt_eq_read_pre {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid 7)
    (hNd1 : b.nonDup 1 = true) (hFit : PflOff.size.toNat ≤ (b.acct 1).data.size)
    (j : Nat) (hj : j < MAX_LEGS.toNat) :
    legAt (b.acct 1).data j = Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) :=
  (portfolioLayout.readBytes_pre b (i := 1) hNd1 hFit).2.1 j hj

theorem withdrawCollateralIMAtCurrentMarks_proved : WithdrawCollateralIMAtCurrentMarks := by
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, d', p', hMs,
    _, _, _, _, _, _, _, _, hMargNat, _, _, _, _, _, _⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms sg ix S hLive hNe22 hPos hOp hOk
  subst hMs
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid) = .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix pid) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  have hH : handleWithdrawCollateral ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
        sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← dispatch_op7_eq S hPos hOp]
    exact hRun
  unfold handleWithdrawCollateral at hH
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := withFrame .empty
      (serializeTxWithCpi c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
        sg ix pid defaultCpiHandler)) (progId := pid) S.bounds rfl hp
  obtain ⟨len, hH⟩ := SvmPeel.bind_require_ok hH
  obtain ⟨sig, wd, wa, hH⟩ := vaultFlags (ctx := .empty) (hCpi := defaultCpiHandler) b nd hH
  obtain ⟨_, _, hH⟩ := checkedStateSlot (nd 0) wd (by decide) hH
  obtain ⟨aFull, fa, hH⟩ := checkedStateSlot (nd 1) wa (by decide) hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨_, hH⟩ := PeelFrameAuto.bind_requireKeyEq_ok hH
  obtain ⟨_, hH⟩ := checkedTransfer nd vaultSlots sig (by decide) hH
  obtain ⟨_, hH⟩ := checkedAmount b (of_decide_eq_true len) hH
  obtain ⟨curSlot, clk, hClk, hH⟩ := (bind_ok_iff ..).mp hH
  have hReset := serializeTx_resets_runtime c (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest)
    sg ix pid
  have hSp0 : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp = STACK_MEM_HI := hReset.1
  have top0 : (withFrame .empty (b.sPreCpi defaultCpiHandler)).stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    Nat.le_of_eq (congrArg _ hSp0)
  obtain ⟨tClk, hGet, hClkFr, hClkSp, _⟩ := SlotFrameAuto.getClockSlot_succeeds
    (withFrame .empty (b.sPreCpi defaultCpiHandler)) ⟨hSp0 ▸ by decide, top0⟩ (hSp0 ▸ by decide)
  cases ((kernel_getClock_iff ..).mp hClk).symm.trans hGet
  have hClkSp' : clk.stackSp = STACK_MEM_HI - 40 :=
    UInt64.toNat_inj.mp (hClkSp.trans (congrArg (·.toNat - 40) hSp0))
  obtain ⟨fc, _, hAlloc, hH⟩ := (bind_ok_iff ..).mp hH
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  have hFcEq : fc = STACK_MEM_HI - 80 := by
    have : fc = clk.stackSp - (FreshCtx.size + 7 &&& 18446744073709551608) := hfc
    rw [this, hClkSp']
    decide
  subst hFcEq
  iterate 5 svm_peel hH
  obtain ⟨⟨⟩, _, hLoop, _⟩ := (bind_ok_iff ..).mp hH
  let stStart := ((((({ clk with stackSp := STACK_MEM_HI - 80 }).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.progIdOff) b.progIdPtr).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.mktArrOff) 0).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.nArrOff) 0).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.trailStartOff)
    (if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0)).writeU64
    (STACK_MEM_HI - 80 + FreshCtx.trailCntOff) (UInt64.ofNat (b.specs.length - 7))
  have hS5Agree : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → stStart.mem x = b.sPre.mem x := by
    intro x hx
    have kp (st : SvmState) (o v : Ptr) (ho : o.toNat + 8 ≤ 40) :
        (st.writeU64 (STACK_MEM_HI - 80 + o) v).mem x = st.mem x := by
      refine SplTokenSpecs.writeU64_mem_outside_buf st (STACK_MEM_HI - 80) o v x 40 (by decide) ho ?_
      rintro ⟨_, hHi⟩
      have hTop : (STACK_MEM_HI - 80).toNat + 40 ≤ STACK_MEM_HI.toNat := by decide
      omega
    refine Eq.trans ?_ (hClkFr.memEq x (hSp0 ▸ hx) id)
    simp (disch := decide) only [stStart, kp]
  have hWrOther (st : SvmState) (p q v : Ptr)
      (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint q 8 p 8) :
      (st.writeU64 q v).readU64 p = st.readU64 p := by
    change memReadU64 (st.writeU64 q v).mem p = memReadU64 st.mem p
    rw [← memWriteU64_eq_writeU64_fun]
    exact memReadU64_writeU64_disjoint st.mem q p v hq hp hd
  have hRd16 : stStart.readU64 (STACK_MEM_HI - 80 + 16) = 0 := by
    simp only [stStart]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hRd24 : stStart.readU64 (STACK_MEM_HI - 80 + 24) =
      if UInt64.ofNat (b.specs.length - 7) > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0 := by
    simp only [stStart]
    rw [hWrOther _ _ _ _ (by decide) (by decide) (by
      unfold spansDisjoint
      decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  have hRd32 : stStart.readU64 (STACK_MEM_HI - 80 + 32) = UInt64.ofNat (b.specs.length - 7) := by
    simp only [stStart]
    exact SvmState.readU64_writeU64_same _ _ _
  have hSpSt : stStart.stackSp = STACK_MEM_HI - 80 := rfl
  have hLegsIm := checkAllLegsFreshLoop_expIm S b (fc := STACK_MEM_HI - 80) (cur := c.slot) (i := 0)
    aFull.span (by decide) hS5Agree hRd16 hRd24 hRd32
    (by
      rw [hSpSt]
      exact Nat.le_refl _)
    (by decide)
    (by
      rw [hSpSt]
      decide)
    (by
      rw [hSpSt]
      decide)
    hLoop
  have hLegEqBytes : ∀ j : Nat, j < MAX_LEGS.toNat →
      legAt (c.acctOrEmpty pfl.key).data j = Leg.read b.sPre (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) :=
    fun j hj => legAt_eq_read_pre b (nd 1) (Nat.le_of_eq fa.1.symm) j hj
  have hOpenIm : ∀ j : Nat, j < MAX_LEGS.toNat →
      isOpenLeg (legAt (c.acctOrEmpty pfl.key).data j) = true →
      (legAt (c.acctOrEmpty pfl.key).data j).cachedIm.toNat =
        legExpIm (legAt (c.acctOrEmpty pfl.key).data j)
          (Market.readBytes (c.acctOrEmpty (legAt (c.acctOrEmpty pfl.key).data j).market).data) := by
    intro j hj hOpen
    have hEqJ := hLegEqBytes j hj
    rw [hEqJ] at hOpen ⊢
    exact hLegsIm (UInt64.ofNat j) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      (UInt64.lt_iff_toNat_lt.mpr (by
        have h8 : MAX_LEGS.toNat = 8 := rfl
        rw [u64_ofNat_small j (by omega)]
        exact hj)) hOpen
  refine ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, rfl, hOpenIm, fun hSumLe => ?_⟩
  rw [sumOpenExpIm_eq_sumOpenCachedIm c (c.acctOrEmpty pfl.key).data hOpenIm]
  exact Nat.le_trans hSumLe hMargNat

/-! ### 5. Concrete Outer-Existential Non-Vacuity Witnesses (Op 7: Flat + Active 1-Leg + Unsigned) -/

private abbrev witPid7 : Pubkey := Core.Abi.abiVaultPid
private abbrev witDex7 : Pubkey := Core.Abi.abiDexKey
private abbrev witVault7 : Pubkey := Core.Abi.abiVaultKey
private abbrev witPfl7 : Pubkey := Core.Abi.abiWPflKey
private abbrev witOwner7 : Pubkey := Core.Abi.abiWOwnerKey
private abbrev witDest7 : Pubkey := Core.Abi.abiWDestKey
private abbrev witMint7 : Pubkey := Core.Abi.abiWMintKey
private abbrev witMkt7 : Pubkey := Core.Abi.abiWMktKey

private abbrev openDexAcct : ChainAcct := Core.Abi.openDexAcct
private abbrev openPflAcct : ChainAcct := Core.Abi.openPflAcct
private abbrev openMktAcct : ChainAcct := Core.Abi.mkOpenMktAcct
private abbrev openVaultAcct : ChainAcct := Core.Abi.openVaultAcct
private abbrev openDestAcct : ChainAcct := Core.Abi.openDestAcct
private abbrev openMintAcct : ChainAcct := Core.Abi.abiMintAcct

private def openChain : Chain := WitnessAuto.mkChain 1 Core.Abi.openWithdrawAccts

private def openMetas : List TxAccMeta :=
  Impl.withdrawMetas witDex7 witPfl7 witOwner7 witDest7 witMint7 witVault7 splTokenProgId [witMkt7]

private theorem open_lookups :
    openChain.accts witDex7 = some openDexAcct ∧
    openChain.accts witPfl7 = some openPflAcct ∧
    openChain.accts witMkt7 = some openMktAcct ∧
    openChain.accts witVault7 = some openVaultAcct ∧
    openChain.accts witDest7 = some openDestAcct ∧
    openChain.accts witMint7 = some openMintAcct :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem open_localSetup :
    LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7 :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem open_vaultLive : VaultLive openChain openMetas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : openVaultAcct.splIsNative = 0) hNat
    · exact absurd (by decide +kernel : openDestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

private theorem open_data_props :
    openDexAcct.data.size = Dex.size.toNat ∧
    openPflAcct.data.size = PflOff.size.toNat ∧
    openMktAcct.data.size = Market.size.toNat ∧
    (Dex.readBytes openDexAcct.data).magic = MAGIC_DEX ∧
    (Dex.readBytes openDexAcct.data).quoteMint = witMint7 ∧
    (Dex.readBytes openDexAcct.data).vaultPda = witVault7 ∧
    (Dex.readBytes openDexAcct.data).decimals = 6 ∧
    (Dex.readBytes openDexAcct.data).vaultBump = 255 ∧
    (Dex.readBytes openDexAcct.data).totalCapital = 1_000_000 ∧
    (Dex.readBytes openDexAcct.data).vaultBalance = 1_000_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes openPflAcct.data).dex = witDex7 ∧
    (PortfolioHeader.readBytes openPflAcct.data).owner = witOwner7 ∧
    (PortfolioHeader.readBytes openPflAcct.data).capital = 300_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalLockedMm = 280_000 ∧
    (PortfolioHeader.readBytes openPflAcct.data).totalIm = 500_000 ∧
    (Market.readBytes openMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes openMktAcct.data).markPrice = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes openMktAcct.data).imBps = 5000 ∧
    (Market.readBytes openMktAcct.data).mmBps = 2800 ∧
    (Market.readBytes openMktAcct.data).oiLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).rawBasisLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).kLong = 1_000_000 ∧
    (Market.readBytes openMktAcct.data).minMm = 100 ∧
    isOpenLeg (legAt openPflAcct.data 0) = true ∧
    (legAt openPflAcct.data 0).market = witMkt7 ∧
    (legAt openPflAcct.data 0).active = 1 ∧
    (legAt openPflAcct.data 0).side = SIDE_LONG ∧
    (legAt openPflAcct.data 0).bankruptMark = 0 ∧
    (legAt openPflAcct.data 0).postOracle = 1 ∧
    (legAt openPflAcct.data 0).rawBasis = 1_000_000 ∧
    (legAt openPflAcct.data 0).entryK = 1_000_000 ∧
    (legAt openPflAcct.data 0).cachedMm = 280_000 ∧
    (legAt openPflAcct.data 0).cachedIm = 500_000 ∧
    (legAt openPflAcct.data 0).lastRefreshSlot = 1 ∧
    (legAt openPflAcct.data 0).lockedMm = 280_000 ∧
    (∀ j : Fin 7, (legAt openPflAcct.data (j.val + 1)).active = 0) := by
  decide +kernel

private theorem open_im_props :
    sumOpenCachedIm openPflAcct.data = 500_000 ∧
    sumOpenExpIm openChain openPflAcct.data = 500_000 := by
  decide +kernel

private theorem open_mulDivCeil_small (a b d q : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNz : a ≠ 0 ∧ b ≠ 0) (hSmall : a ||| b ≤ 4294967295)
    (hMul : a.toNat * b.toNat = q.toNat * d.toNat) (hRem : a * b % d = 0) :
    LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s := by
  unfold LeanSVM.Math.mulDiv64Ceil
  have hdB : (d != 0) = true := bne_iff_ne.mpr hd
  rw [bind_ok (require_succeeds _ _ _ hdB)]
  have hZ : (a == 0 || b == 0) = false := by
    simp [beq_false_of_ne hNz.1, beq_false_of_ne hNz.2]
  rw [ite_eq_right (by simp [hZ])]
  have hDiv : a.toNat * b.toNat / d.toNat = q.toNat := by
    rw [hMul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz))]
  have hMd : LeanSVM.Math.mulDiv64 a b d s = .ok q s :=
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz), hDiv.symm, rfl⟩
  rw [bind_ok hMd, ite_eq_left hSmall, ite_eq_left (beq_iff_eq.mpr hRem)]
  rfl

private theorem open_checkFresh_ok
    (S : LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) :
    ∀ st : SvmState, MemStackOr S.slots.sPre st (fun _ => False) →
      st.readU64 (st.stackSp + FreshCtx.progIdOff) = afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9 →
      st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
        (if UInt64.ofNat (S.slots.specs.length - 7) > 0 then S.slots.slotPtr 7 else 0) →
      st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (S.slots.specs.length - 7) →
      checkAllLegsFreshLoop (AccountView.dataPtr (S.slots.slotPtr 1)) st.stackSp S.slots.sPre.slot 0 true st =
        .ok () st := by
  intro st hMem hPid hArr hNArr hTrSt hTrCnt
  have hF1 := S.facts 1 (by decide)
  have hF7 := S.facts 7 (by decide)
  have hP := open_data_props
  have hA1 : S.slots.acct ⟨1, by decide⟩ = openPflAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup open_lookups.2.1
  have hA7 : S.slots.acct ⟨7, by decide⟩ = openMktAcct :=
    AgaveAuto.acctOrEmpty_eq_of_lookup open_lookups.2.2.1
  have hFit1 : PflOff.size.toNat ≤ (S.slots.acct ⟨1, by decide⟩).data.size :=
    hA1 ▸ Nat.le_of_eq hP.2.1.symm
  have hFit7 : Market.size.toNat ≤ (S.slots.acct ⟨7, by decide⟩).data.size :=
    hA7 ▸ Nat.le_of_eq hP.2.2.1.symm
  have hSlot : S.slots.sPre.slot = 1 := rfl
  have hLen7 : S.slots.specs.length - 7 = 1 := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hLegRd (j : Nat) (hj : j < MAX_LEGS.toNat) :
      Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) = legAt openPflAcct.data j := by
    have hPre := (portfolioLayout.readBytes_pre S.slots (i := ⟨1, by decide⟩) (S.nonDup ⟨1, by decide⟩) hFit1).2.1 j hj
    have hSp := portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid (hF1.spanValid hFit1))
      (idx := UInt64.ofNat j) (by
        have hM : MAX_LEGS.toNat = 8 := rfl
        rw [u64_ofNat_small j (by omega)]
        exact hj)
    have hEqSt : Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) =
        Leg.read S.slots.sPre (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat j)) :=
      Leg.read_eq_of_mem_agree hSp fun x hx =>
        (hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSp.1 hx.1), id⟩)).symm
    exact hEqSt.trans (hA1 ▸ hPre.symm)
  have hMktRd : Market.read st (S.slots.dataPtr 7) = Market.readBytes openMktAcct.data := by
    have hSp := hF7.spanValid hFit7
    have hEqSt : Market.read st (S.slots.dataPtr 7) = Market.read S.slots.sPre (S.slots.dataPtr 7) :=
      Market.read_eq_of_mem_agree hSp fun x hx =>
        (hMem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hSp.1 hx.1), id⟩)).symm
    exact hEqSt.trans (hA7 ▸ hF7.readStruct (svm_codec Market) hFit7)
  have hIdleTail : ∀ j : UInt64, 1 ≤ j →
      checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp 1 j true st = .ok () st := by
    intro j hj
    have hGen : ∀ k : Nat, k ≤ 7 →
        checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp 1 (UInt64.ofNat (8 - k)) true st = .ok () st := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [checkAllLegsFreshLoop, dite_eq_left (by decide)]
        rfl
      | succ k' ih =>
        intro hk
        have hLt8 : 8 - (k' + 1) < 8 := by omega
        have hGe1 : 1 ≤ 8 - (k' + 1) := by omega
        have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
          intro h
          have := UInt64.le_iff_toNat_le.mp h
          rw [u64_ofNat_small _ (by omega)] at this
          have : MAX_LEGS.toNat = 8 := rfl
          omega
        rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
        have hAct0 : (Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1))))).active = 0 := by
          rw [hLegRd _ hLt8]
          have hIdx : 8 - (k' + 1) = (7 - k' - 1) + 1 := by omega
          rw [hIdx]
          exact hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨7 - k' - 1, by omega⟩
        have hGetAct : Leg.get_active (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1)))) st = .ok 0 st := by
          change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) (UInt64.ofNat (8 - (k' + 1))))).active st = _
          rw [hAct0]
        rw [bind_ok hGetAct, ite_eq_right (by decide)]
        have hNextIdx : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_toNat_noWrap (by
            rw [u64_ofNat_small _ (by omega)]
            change _ + 1 < 2 ^ 64
            omega)]
          rw [u64_ofNat_small _ (by omega), u64_ofNat_small _ (by omega)]
          change 8 - (k' + 1) + 1 = 8 - k'
          omega
        rw [hNextIdx]
        exact ih (by omega)
    by_cases hGe8 : j ≥ MAX_LEGS
    · rw [checkAllLegsFreshLoop, dite_eq_left hGe8]
      rfl
    · have hjLt : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGe8)
      have hjGe : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj
      have hEqJ : UInt64.ofNat (8 - (8 - j.toNat)) = j := by
        apply UInt64.toNat_inj.mp
        rw [u64_ofNat_small _ (by omega)]
        omega
      rw [← hEqJ]
      exact hGen (8 - j.toNat) (by omega)
  change checkAllLegsFreshLoop (S.slots.dataPtr 1) st.stackSp S.slots.sPre.slot 0 true st = .ok () st
  rw [hSlot, checkAllLegsFreshLoop, dite_eq_right (by decide)]
  have hLeg0 : Leg.read st (legPtrAt (S.slots.dataPtr 1) 0) = legAt openPflAcct.data 0 := hLegRd 0 (by decide)
  have hGetAct0 : Leg.get_active (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).active st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetSide0 : Leg.get_side (legPtrAt (S.slots.dataPtr 1) 0) st = .ok SIDE_LONG st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).side st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetSlot0 : Leg.get_lastRefreshSlot (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).lastRefreshSlot st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetBk0 : Leg.get_bankruptMark (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 0 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).bankruptMark st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetLm0 : Leg.get_lockedMm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 280_000 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).lockedMm st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hGetCm0 : Leg.get_cachedMm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 280_000 st := by
    change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).cachedMm st = _
    rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [bind_ok hGetAct0, ite_eq_left (by decide), bind_ok hGetSide0, ite_eq_left (by decide),
    bind_ok hGetSlot0, bind_ok (require_succeeds _ _ _ (by decide)), ite_eq_left rfl,
    bind_ok hGetBk0, bind_ok hGetLm0, bind_ok hGetCm0,
    bind_ok (require_succeeds _ _ _ (by decide))]
  by_cases hSpZ : (st.stackSp != 0) = true
  · rw [ite_eq_left hSpZ]
    have hVmf : verifyLegMktFresh (S.slots.dataPtr 1) (legPtrAt (S.slots.dataPtr 1) 0) st.stackSp 1 true st =
        .ok () st := by
      unfold verifyLegMktFresh
      have hG0 : FreshCtx.get_progId st.stackSp st = .ok (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.progIdOff)) st = _
        rw [hPid]
      have hG1 : FreshCtx.get_mktArr st.stackSp st = .ok 0 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.mktArrOff)) st = _
        rw [hArr]
      have hG2 : FreshCtx.get_nArr st.stackSp st = .ok 0 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.nArrOff)) st = _
        rw [hNArr]
      have hG3 : FreshCtx.get_trailStart st.stackSp st = .ok (S.slots.slotPtr 7) st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.trailStartOff)) st = _
        rw [hTrSt, hLen7]
        rfl
      have hG4 : FreshCtx.get_trailCnt st.stackSp st = .ok 1 st := by
        change SvmStep.ok (st.readU64 (st.stackSp + FreshCtx.trailCntOff)) st = _
        rw [hTrCnt, hLen7]
        rfl
      rw [bind_ok hG0, bind_ok hG1, bind_ok hG2, bind_ok hG3, bind_ok hG4,
        ite_eq_right (by decide), pure_bind]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hInf7 := S.slots.slot_info (i := ⟨7, by decide⟩) (S.nonDup ⟨7, by decide⟩)
      dsimp only at hInf7
      have hSt7Mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = S.slots.sPre.mem x := fun x hx =>
        hMem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)
      have hMark7 : st.readU8 (S.slots.slotPtr 7) = ABI.nonDupMarker := by
        have hLo : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 7).toNat :=
          Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hInf7.1
        change st.mem (S.slots.slotPtr 7) = _
        rw [hSt7Mem _ hLo]
        exact hF7.marker
      have hKey7 : accKey st (S.slots.slotPtr 7) = witMkt7 := by
        have hEqK : accKey st (S.slots.slotPtr 7) = accKey S.slots.sPre (S.slots.slotPtr 7) := by
          unfold accKey
          have hKeyOff : ABI.accKeyOffset.toNat = 8 := rfl
          have hAdd8 : (AccountView.keyPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 8 :=
            u64_add_toNat_noWrap (by omega)
          have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        exact hEqK.trans hF7.key
      have hLegMkt : readPubkey st (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) = witMkt7 := by
        change (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).market = witMkt7
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hFind7 : findMktInTrailLoop (S.slots.slotPtr 7) (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) 1 st =
          .ok (S.slots.slotPtr 7) st := by
        rw [findMktInTrailLoop, dite_eq_left (by decide)]
        have hLd : rawLoadU8 (S.slots.slotPtr 7) st = .ok ABI.nonDupMarker st := by
          change SvmStep.ok (st.readU8 (S.slots.slotPtr 7)) st = _
          rw [hMark7]
        have hPeq : pubkeyEq (AccountView.keyPtr (S.slots.slotPtr 7))
            (legPtrAt (S.slots.dataPtr 1) 0 + Leg.marketOff) st = .ok true st :=
          (pubkeyEq_ok_iff ..).mpr ⟨by
            have hK : readPubkey st (AccountView.keyPtr (S.slots.slotPtr 7)) = witMkt7 := hKey7
            rw [hK, hLegMkt]
            rfl, rfl⟩
        rw [bind_ok hLd, ite_eq_left (by decide), bind_ok hPeq, ite_eq_left rfl]
        rfl
      have hSlot7Ne0 : S.slots.slotPtr 7 ≠ 0 := by
        intro hz
        have h0 := hInf7.1
        rw [hz] at h0
        exact (by decide : ¬ ACC_MEM_LO.toNat ≤ (0 : UInt64).toNat) h0
      rw [bind_ok hFind7, bind_ok (require_succeeds _ _ _ (bne_iff_ne.mpr hSlot7Ne0))]
      unfold verifyLegFreshAgainstMkt
      have hOwn7 : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 7)) =
          readPubkey st (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) := by
        have hOwnOff : ABI.accOwnerOffset.toNat = 40 := rfl
        have hAdd40 : (AccountView.ownerPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 40 :=
          u64_add_toNat_noWrap (by omega)
        have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hEqO : readPubkey st (AccountView.ownerPtr (S.slots.slotPtr 7)) =
            readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 7)) := by
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        have hEqP : readPubkey st (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) =
            readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) := by
          have hProgNW := S.slots.validInput.noWrap
          have hAft : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
              ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs :=
            S.slots.validInput.accPtr_toNat (Nat.le_refl S.slots.specs.length)
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have h9 : (9 : UInt64).toNat = 9 := rfl
          have hIx9 : (UInt64.ofNat (withdrawIx 40_000).size).toNat = 9 := by decide
          have hAdd1 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8).toNat =
              (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 := u64_add_toNat_noWrap (by omega)
          have hAdd2 : (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9).toNat =
              (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 + 9 :=
            (u64_add_toNat_noWrap (by omega)).trans (by omega)
          refine readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        have hPidEq : readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = witPid7 :=
          S.slots.lift_progId
        exact (hEqO.trans (hF7.owner.trans (by
          rw [hA7]
          rfl))).trans (hPidEq.symm.trans hEqP.symm)
      have hDl7 : st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) = Market.size := by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hAdd80 : (S.slots.slotPtr 7 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 7).toNat + 80 :=
          u64_add_toNat_noWrap (by omega)
        have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hEqD : st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) := by
          refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
          obtain ⟨hxLo, _⟩ := hx
          exact hSt7Mem x (by omega)
        exact hEqD.trans (hF7.dataLen.trans (by
          rw [hA7, hP.2.2.1]
          rfl))
      have hMag7 : Market.get_magic (S.slots.dataPtr 7) st = .ok MAGIC_MARKET st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).magic st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hKLong7 : loadU64 (S.slots.dataPtr 7) Market.kLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).kLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hEntK0 : Leg.get_entryK (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1_000_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).entryK st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hLastOrac7 : Market.get_lastOracleSlot (S.slots.dataPtr 7) st = .ok 1 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).lastOracleSlot st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hPostOrac0 : Leg.get_postOracle (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).postOracle st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hRawB0 : Leg.get_rawBasis (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 1_000_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).rawBasis st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hOiL7 : loadU64 (S.slots.dataPtr 7) Market.oiLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).oiLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hRawL7 : loadU64 (S.slots.dataPtr 7) Market.rawBasisLongOff st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).rawBasisLong st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMarkP7 : Market.get_markPrice (S.slots.dataPtr 7) st = .ok 1_000_000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).markPrice st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMmBps7 : Market.get_mmBps (S.slots.dataPtr 7) st = .ok 2800 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).mmBps st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hMinMm7 : Market.get_minMm (S.slots.dataPtr 7) st = .ok 100 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).minMm st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hImBps7 : Market.get_imBps (S.slots.dataPtr 7) st = .ok 5000 st := by
        change SvmStep.ok (Market.read st (S.slots.dataPtr 7)).imBps st = _
        rw [hMktRd, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hGetCi0 : Leg.get_cachedIm (legPtrAt (S.slots.dataPtr 1) 0) st = .ok 500_000 st := by
        change SvmStep.ok (Leg.read st (legPtrAt (S.slots.dataPtr 1) 0)).cachedIm st = _
        rw [hLeg0, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hEff0 : effQtyCeil 1_000_000 1_000_000 1_000_000 st = .ok 1_000_000 st := by
        unfold effQtyCeil
        rfl
      have hMdNot : LeanSVM.Math.mulDiv64Ceil 1_000_000 1_000_000 POS_SCALE st = .ok 1_000_000 st :=
        open_mulDivCeil_small 1_000_000 1_000_000 POS_SCALE 1_000_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hMdMm : LeanSVM.Math.mulDiv64Ceil 1_000_000 2800 BPS_DEN st = .ok 280_000 st :=
        open_mulDivCeil_small 1_000_000 2800 BPS_DEN 280_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hMdIm : LeanSVM.Math.mulDiv64Ceil 1_000_000 5000 BPS_DEN st = .ok 500_000 st :=
        open_mulDivCeil_small 1_000_000 5000 BPS_DEN 500_000 st
          (by decide) ⟨by decide, by decide⟩ (by decide) (by decide) (by decide)
      have hCompMm : computeMarginWithAdlFloor 1_000_000 1_000_000 1_000_000 1_000_000 2800 100 st =
          .ok 280_000 st := by
        have hReq : computeMarginReq 1_000_000 1_000_000 2800 st = .ok 280_000 st := by
          unfold computeMarginReq
          rw [ite_eq_right (by decide), bind_ok hMdNot]
          exact hMdMm
        unfold computeMarginWithAdlFloor adlDustMargin
        rw [ite_eq_right (by decide), bind_ok hReq, ite_eq_left (by decide),
          bind_ok (checkedAdd64_succeeds _ _ st (by decide)), ite_eq_right (by decide)]
        rfl
      have hCompIm : computeMarginWithAdlFloor 1_000_000 1_000_000 1_000_000 1_000_000 5000 100 st =
          .ok 500_000 st := by
        have hReq : computeMarginReq 1_000_000 1_000_000 5000 st = .ok 500_000 st := by
          unfold computeMarginReq
          rw [ite_eq_right (by decide), bind_ok hMdNot]
          exact hMdIm
        unfold computeMarginWithAdlFloor adlDustMargin
        rw [ite_eq_right (by decide), bind_ok hReq, ite_eq_left (by decide),
          bind_ok (checkedAdd64_succeeds _ _ st (by decide)), ite_eq_right (by decide)]
        rfl
      have hData7 : AccountView.dataPtr (S.slots.slotPtr 7) = S.slots.dataPtr 7 := rfl
      rw [hData7, bind_ok (fwd_requireKeyEq _ _ _ _ hOwn7).run,
        bind_ok (show AccountView.dataLen (S.slots.slotPtr 7) st = .ok Market.size st from by
          change SvmStep.ok (st.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset)) st = _
          rw [hDl7]),
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hMag7, bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hGetSide0, ite_eq_left (by decide), bind_ok hKLong7, bind_ok hEntK0,
        bind_ok hGetBk0, ite_eq_left (by decide), bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hLastOrac7, bind_ok hPostOrac0,
        bind_ok (require_succeeds _ _ _ (by decide)),
        bind_ok hRawB0, ite_eq_left (by decide), bind_ok hOiL7, ite_eq_left (by decide), bind_ok hRawL7,
        bind_ok hMarkP7, bind_ok hMmBps7, bind_ok hMinMm7, bind_ok hImBps7,
        bind_ok hEff0, bind_ok hCompMm, bind_ok hGetCm0,
        bind_ok (require_succeeds _ _ _ (by decide)),
        ite_eq_left rfl, bind_ok hCompIm, bind_ok hGetCi0,
        require_succeeds _ _ _ (by decide)]
    dsimp only
    rw [bind_ok hVmf]
    exact hIdleTail 1 (by decide)
  · rw [ite_eq_right hSpZ]
    exact hIdleTail 1 (by decide)

private theorem open_dispatch_ok_of
    (S : LocalTxSetup openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := by
  have hP := open_data_props
  have hL := open_lookups
  have hA0 : S.slots.acct ⟨0, by decide⟩ = openDexAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.1
  have hA1 : S.slots.acct ⟨1, by decide⟩ = openPflAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.1
  have hA3 : S.slots.acct ⟨3, by decide⟩ = openDestAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.1
  have hA4 : S.slots.acct ⟨4, by decide⟩ = openMintAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.2.2
  have hA5 : S.slots.acct ⟨5, by decide⟩ = openVaultAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hL.2.2.2.1
  have hF0 := S.facts 0 (by decide)
  have hF1 := S.facts 1 (by decide)
  have hF2 := S.facts 2 (by decide)
  have hF3 := S.facts 3 (by decide)
  have hF4 := S.facts 4 (by decide)
  have hF5 := S.facts 5 (by decide)
  have hF6 := S.facts 6 (by decide)
  have hRdD : Dex.read S.slots.sPre (S.slots.dataPtr 0) = Dex.readBytes openDexAcct.data :=
    hA0 ▸ hF0.readStruct (svm_codec Dex) (hA0 ▸ Nat.le_of_eq hP.1.symm)
  have hRdP : PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1) = PortfolioHeader.readBytes openPflAcct.data :=
    hA1 ▸ hF1.readStruct (svm_codec PortfolioHeader) (hA1 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hP.2.1.symm))
  have hIxLen : (withdrawIx 40_000).size = 9 := rfl
  have hIxWord : S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) = 40_000 :=
    (S.ixWord 1 (by decide)).trans (by decide +kernel)
  have hIxTag : S.slots.sPre.readU8 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8) = IxOp.withdrawCollateral := by
    have hR := S.ixByte 0 (by decide)
    rw [u64_add_0] at hR
    exact hR.trans (by decide)
  have hChecks : Percolator.Verify.PromiseCoreDebitFwd.CollatChecks S.slots.sPre S.slots.specs :=
    { valid := by
        have hV := S.slots.validInput
        rw [hIxLen] at hV
        exact hV
      len := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        decide
      nd := fun j hj => by
        have hLen8 : openMetas.length = 8 := rfl
        exact S.slots.hNonDup ⟨j, by omega⟩ (S.nonDup ⟨j, by omega⟩)
      signer := hF2.signer_ne (List.mem_singleton_self _)
      writable := fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact hF0.writable_ne (S.metaWritable ⟨0, by decide⟩ rfl)
        · exact hF1.writable_ne (S.metaWritable ⟨1, by decide⟩ rfl)
      owned := fun j hj => by
        have hPid : readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 9) = witPid7 :=
          S.slots.lift_progId
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact (hF0.owner.trans (by
            rw [hA0]
            rfl)).trans hPid.symm
        · exact (hF1.owner.trans (by
            rw [hA1]
            rfl)).trans hPid.symm
      dexSize := hF0.dataLen.trans (by
        rw [hA0, hP.1]
        rfl)
      dexMagic := (congrArg Dex.magic hRdD).trans hP.2.2.2.1
      pflSize := hF1.dataLen.trans (by
        rw [hA1, hP.2.1]
        rfl)
      pflMagic := (congrArg _ (u64_add_0 _)).symm.trans
        ((congrArg PortfolioHeader.magic hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.1)
      dex := hF0.key.trans ((congrArg PortfolioHeader.dex hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.1).symm
      owner := hF2.key.trans ((congrArg PortfolioHeader.owner hRdP).trans hP.2.2.2.2.2.2.2.2.2.2.2.2.1).symm
      token := hF6.key
      mint := hF4.key.trans ((congrArg Dex.quoteMint hRdD).trans hP.2.2.2.2.1).symm
      vault := hF5.key.trans ((congrArg Dex.vaultPda hRdD).trans hP.2.2.2.2.2.1).symm
      mintOwner := hF4.owner.trans (by
        rw [hA4]
        rfl)
      vaultOwner := hF5.owner.trans (by
        rw [hA5]
        rfl)
      distinct := fun hEq => (by decide +kernel : witDest7 ≠ witVault7) ((hF3.key.symm.trans hEq).trans hF5.key)
      positive := by
        rw [hIxWord]
        decide
      capital := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      totCapFit := by
        change ((PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital -
          S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1)).toNat +
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalLockedMm.toNat < 2 ^ 64
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      margin := by
        change (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalIm ≤
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).capital -
            S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) +
          (PortfolioHeader.read S.slots.sPre (S.slots.dataPtr 1)).totalLockedMm
        rw [hIxWord, hRdP, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        decide
      totalCap := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (Dex.read S.slots.sPre (S.slots.dataPtr 0)).totalCapital
        rw [hIxWord, hRdD, hP.2.2.2.2.2.2.2.2.1]
        decide
      balance := by
        change S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + 1) ≤
          (Dex.read S.slots.sPre (S.slots.dataPtr 0)).vaultBalance
        rw [hIxWord, hRdD, hP.2.2.2.2.2.2.2.2.2.1]
        decide
      fresh := open_checkFresh_ok S }
  have hDisp := Percolator.Verify.PromiseCoreDebitFwd.dispatch_collat hChecks.valid hIxTag
  have hSp0 : S.slots.sPre.stackSp = STACK_MEM_HI := (serializeTx_resets_runtime ..).1
  obtain ⟨base, hBaseStack, hBasePlain, hBaseRoom, hReach⟩ :=
    Percolator.Verify.PromiseCoreDebitFwd.collat_reaches_transfer hChecks hSp0
  have hSplR : SplTransferFacts openVaultAcct openMintAcct openDestAcct witMint7 witVault7 40_000 6 := by
    constructor
    all_goals decide +kernel
  have hI := pdaTransferInputs S (tok := ⟨6, by decide⟩) (src := ⟨5, by decide⟩)
    (mint := ⟨4, by decide⟩) (dst := ⟨3, by decide⟩) (auth := ⟨5, by decide⟩)
    (by simp) (S.metaWritable ⟨5, by decide⟩ rfl) (S.metaWritable ⟨3, by decide⟩ rfl)
    (by
      rw [hA5, hA4, hA3]
      exact hSplR)
  have hStagedFrame : MemStackOr S.slots.sPre
      (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
    have hW1 : MemStackOr S.slots.sPre base (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
      hBaseStack.weaken fun _ h => False.elim h
    have own (k : Nat) (hk : k < openMetas.length)
        (hd : (⟨k, hk⟩ : Fin openMetas.length) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩])
        (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨k, hk⟩).data.size) (v : UInt64) {u : SvmState}
        (hu : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩])) :
        MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) v)
          (dirtyData S.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
      hu.trans_same ((memStackOr_writeU64 v ((S.facts k hk).field fit).2.1).weaken
        (fun _ hx => WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨k, hk⟩) hd rfl (off := off) (w := 8)
          (Nat.le_trans fit (Nat.le_add_right _ _)) hx))
    unfold Percolator.Verify.PromiseCoreDebitFwd.collatStaged
    exact own 0 (by decide) (by simp) Dex.vaultBalanceOff (by
      rw [hA0, hP.1]
      decide) _
      (own 0 (by decide) (by simp) Dex.totalCapitalOff (by
        rw [hA0, hP.1]
        decide) _
        (own 1 (by decide) (by simp) PortfolioHeader.capitalOff (by
          rw [hA1, hP.2.1]
          decide) _ hW1))
  have hStagedEq : Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs =
      { S.slots.sPre with
        mem := (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs).mem,
        stackSp := base.stackSp } := by
    unfold Percolator.Verify.PromiseCoreDebitFwd.collatStaged
    rw [hBasePlain]
    rfl
  have hJ := transferInputs_after S hI
    (by
      rw [hA5]
      rfl)
    (by
      rw [hA3]
      rfl) hStagedEq hStagedFrame (by simp)
  have hSeed : readPubkey (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (AccountView.keyPtr (S.slots.slotPtr 0)) = witDex7 :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots hStagedFrame (S.nonDup ⟨0, by decide⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, by decide⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans hF0.key
  have hAuth : accKey (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs)
      (S.slots.slotPtr 5) = witVault7 :=
    key_after S hStagedFrame (i := ⟨5, by decide⟩) (by simp)
  have hCaller : (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs).callerProgramId =
      pubkeyToBytes witPid7 := congrArg SvmState.callerProgramId hStagedEq
  have hRoomStaged : MathSpecs.StackRoom (Percolator.Verify.PromiseCoreDebitFwd.collatStaged base S.slots.specs) 449 :=
    hBaseRoom
  obtain ⟨⟨⟩, u, hCpiRun, _, _⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_DEX_VAULT) (bump := 255) hJ hRoomStaged (inAccMem_iff_spanValid.mpr hF0.keySpan)
    (hCaller ▸ (rfl : (pubkeyToBytes witPid7).length = 32))
    (by
      rw [hSeed, hCaller, hAuth]
      exact concreteTypedWorld.hVaultDerived)
    (hAuth.symm ▸ concreteTypedWorld.hVaultOff)
  have hDec : S.slots.sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.decimalsOff) = 6 := by
    have h1 := hF0.readU8 Dex.decimalsOff (by
      rw [hA0, hP.1]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  have hBump :
      S.slots.sPre.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO S.slots.specs 0) + Dex.vaultBumpOff) = 255 := by
    have h1 := hF0.readU8 Dex.vaultBumpOff (by
      rw [hA0, hP.1]
      decide)
    rw [hA0] at h1
    exact h1.trans (by decide +kernel)
  refine ⟨u, ?_⟩
  rw [hDisp, hReach, hIxWord, hDec, hBump]
  exact hCpiRun.run

private theorem open_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx openChain openMetas [witOwner7] (withdrawIx 40_000) witPid7) = .ok () t :=
  open_dispatch_ok_of open_localSetup

private theorem mk_im_nv {c : Chain} {pid dex pfl owner destTok mint vault mkt : Pubkey}
    {d0 p0 m0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt])
      [owner] (withdrawIx amt) pid)
    (hLive : VaultLive c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]))
    (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < (withdrawIx amt).size)
    (hOp : byteArrayRead (withdrawIx amt) 0 = IxOp.withdrawCollateral)
    (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLp : c.accts pfl = some p0) (hLm : c.accts mkt = some m0)
    (hMmGe : 2800 ≤ (Market.readBytes m0.data).mmBps.toNat)
    (hOpen0 : isOpenLeg (legAt p0.data 0) = true)
    (hMkt0 : (legAt p0.data 0).market = mkt)
    (hSumPos : 0 < sumOpenExpIm c p0.data)
    (hSumLe : sumOpenCachedIm p0.data ≤ (PortfolioHeader.readBytes p0.data).totalIm.toNat)
    (hFinalPre : sumOpenExpIm c p0.data ≤
      ((PortfolioHeader.readBytes p0.data).capital - amt).toNat +
      (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat)
    (hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt])
        [owner] (withdrawIx amt) pid) = .ok () t) :
    WithdrawCollateralIMAtCurrentMarksNV := by
  let ms := Impl.withdrawMetas dex pfl owner destTok mint vault splTokenProgId [mkt]
  let ix := withdrawIx amt
  obtain ⟨t, hEq⟩ := hDisp
  have hOk : coreOk c pid ms [owner] ix = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  obtain ⟨dex', pfl', owner', destTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, _, _, _, _, _, _, hpFound, hpRead, _⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms [owner] ix hS hLive hNe22 hPos hOp hOk
  have hMsEq : ms = ⟨dex, true⟩ :: ⟨pfl, true⟩ :: ⟨owner, false⟩ :: ⟨destTok, true⟩ ::
      ⟨mint, false⟩ :: ⟨vault, true⟩ :: ⟨splTokenProgId, false⟩ :: [⟨mkt, false⟩] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hPflEq : c.acctOrEmpty pfl = p0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLp
  have hFinal : sumOpenExpIm c p0.data ≤
      (PortfolioHeader.readBytes p'.data).capital.toNat +
      (PortfolioHeader.readBytes p0.data).totalLockedMm.toNat := by
    rw [hpRead, hPflEq, hAmtRead]
    exact hFinalPre
  exact ⟨c, pid, dex, pfl, owner, destTok, mint, vault, mkt, d0, p0, m0, p', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLp, hLm, hMmGe, hOpen0, hMkt0,
    hSumPos, hSumLe, hOk, hpFound, hFinal⟩

theorem withdrawCollateralIMAtCurrentMarksNV_proved : WithdrawCollateralIMAtCurrentMarksNV :=
  mk_im_nv open_localSetup open_vaultLive (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel) open_lookups.1 open_lookups.2.1 open_lookups.2.2.1
    (by
      rw [open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by
      rw [open_im_props.2]
      decide)
    (by
      rw [open_im_props.1, open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    (by
      rw [open_im_props.2, open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      decide)
    open_dispatch_ok

theorem withdrawCollateralRejectsUnsignedNV_proved : WithdrawCollateralRejectsUnsignedNV := by
  let ms := openMetas
  have hS : LocalTxSetup openChain ms [] (withdrawIx 40_000) witPid7 :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hPos : 0 < (withdrawIx 40_000).size := by decide
  have hOp : byteArrayRead (withdrawIx 40_000) 0 = IxOp.withdrawCollateral := by decide
  obtain ⟨hFail, hKeep⟩ := withdrawCollateralRejectsUnsigned_proved openChain witPid7
    ⟨witDex7, true⟩ ⟨witPfl7, true⟩ ⟨witOwner7, false⟩ ⟨witDest7, true⟩
    ⟨witMint7, false⟩ ⟨witVault7, true⟩ ⟨splTokenProgId, false⟩ [⟨witMkt7, false⟩] [] (withdrawIx 40_000)
    hS hPos hOp (Or.inl (by simp))
  have hSignedOk : coreOk openChain witPid7 ms [witOwner7] (withdrawIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := open_dispatch_ok
    unfold coreOk Contract.succeeded
    rw [hEq]
  exact ⟨openChain, witPid7, witDex7, witPfl7, witOwner7, witDest7, witMint7, witVault7, witMkt7,
    openPflAcct, 40_000, hS, hPos, hOp, open_lookups.2.1, open_data_props.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFail, hKeep, hSignedOk⟩

private theorem mk_books_nv {c : Chain} {pid dex pfl owner destTok mint vault : Pubkey}
    {d0 p0 v0 dst0 : ChainAcct} {amt : UInt64}
    (hS : LocalTxSetup c (Impl.withdrawMetas dex pfl owner destTok mint vault) [owner] (withdrawIx amt) pid)
    (hLive : VaultLive c (Impl.withdrawMetas dex pfl owner destTok mint vault))
    (hNe22 : pid ≠ splToken2022ProgId)
    (hPos : 0 < (withdrawIx amt).size)
    (hOp : byteArrayRead (withdrawIx amt) 0 = IxOp.withdrawCollateral)
    (hAmtPos : 0 < amt)
    (hAmtRead : byteArrayReadU64 (withdrawIx amt) 1 = amt)
    (hLd : c.accts dex = some d0) (hLp : c.accts pfl = some p0)
    (hLv : c.accts vault = some v0) (hLdst : c.accts destTok = some dst0)
    (hSol0 : dexSolvent (Dex.readBytes d0.data))
    (hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (Impl.withdrawMetas dex pfl owner destTok mint vault) [owner] (withdrawIx amt) pid) =
      .ok () t) :
    WithdrawCollateralBooksAndOwnerNV := by
  let ms := Impl.withdrawMetas dex pfl owner destTok mint vault
  let ix := withdrawIx amt
  obtain ⟨t, hEq⟩ := hDisp
  have hOk : coreOk c pid ms [owner] ix = true := by
    unfold coreOk Contract.succeeded
    rw [hEq]
  obtain ⟨dex', pfl', owner', destTok', mint', vault', tok', rest', d', p', hMs,
    _, _, _, _, _, _, _, _, _, hdFound, hdRead, hSolKeep, hpFound, hpRead, _, _, _, hSpl⟩ :=
    withdrawCollateralBooksAndOwner_proved c pid ms [owner] ix hS hLive hNe22 hPos hOp hOk
  have hMsEq : ms = ⟨dex, true⟩ :: ⟨pfl, true⟩ :: ⟨owner, false⟩ :: ⟨destTok, true⟩ ::
      ⟨mint, false⟩ :: ⟨vault, true⟩ :: ⟨splTokenProgId, false⟩ :: [] := rfl
  rw [hMsEq] at hMs
  simp only [List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  obtain ⟨⟨v', hvFound, _, hvAmt⟩, ⟨dst', hdstFound, _, hdstAmt⟩, _⟩ := hSpl rfl
  have hDexEq : c.acctOrEmpty dex = d0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLd
  have hPflEq : c.acctOrEmpty pfl = p0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLp
  have hVaultEq : c.acctOrEmpty vault = v0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLv
  have hDestEq : c.acctOrEmpty destTok = dst0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLdst
  refine ⟨c, pid, dex, pfl, owner, destTok, mint, vault, d0, p0, v0, dst0, d', p', v', dst', amt,
    hS, hLive, hNe22, hPos, hOp, hAmtPos, hLd, hLp, hLv, hLdst, hSol0, hOk,
    hdFound, hpFound, hvFound, hdstFound,
    by rw [hdRead, hAmtRead, hDexEq],
    by rw [hdRead, hAmtRead, hDexEq],
    by rw [hpRead, hAmtRead, hPflEq],
    by rw [hvAmt, hAmtRead, hVaultEq],
    by rw [hdstAmt, hAmtRead, hDestEq],
    hSolKeep (hDexEq.symm ▸ hSol0)⟩

theorem withdrawCollateralBooksAndOwnerNV_proved : WithdrawCollateralBooksAndOwnerNV := by
  let wC := Percolator.Verify.PromiseCoreFlatWithdrawFwd.wChain
  let ms := Impl.withdrawMetas witDex7 witPfl7 witOwner7 witDest7 witMint7 witVault7
  let ix := withdrawIx 40
  have hS : LocalTxSetup wC ms [witOwner7] ix witPid7 :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hLive : VaultLive wC ms := by
    refine ⟨?_, ?_⟩
    · intro k _ a ha
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel
    · intro k _ a ha hOwn hSz hNat
      have hMem := List.mem_of_find?_eq_some ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · exact absurd hOwn (by decide +kernel)
      · exact absurd hOwn (by decide +kernel)
      · exact absurd (by decide +kernel) hNat
      · exact absurd (by decide +kernel) hNat
      · exact absurd hSz (by decide +kernel)
  obtain ⟨d0, hDexSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witDex7).isSome = true)
  obtain ⟨p0, hPflSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witPfl7).isSome = true)
  obtain ⟨v0, hVaultSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witVault7).isSome = true)
  obtain ⟨dst0, hDestSome⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (wC.accts witDest7).isSome = true)
  have hDexEq : wC.acctOrEmpty witDex7 = d0 := AgaveAuto.acctOrEmpty_eq_of_lookup hDexSome
  have hSol0 : dexSolvent (Dex.readBytes d0.data) := by
    rw [← hDexEq]
    unfold dexSolvent
    decide +kernel
  have hDisp : ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx wC ms [witOwner7] ix witPid7) = .ok () t := by
    obtain ⟨t, hRun, _⟩ := Percolator.Verify.PromiseCoreFlatWithdrawFwd.op7_flat_withdraw_witness
    exact ⟨t, hRun⟩
  exact mk_books_nv hS hLive (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel)
    hDexSome hPflSome hVaultSome hDestSome hSol0 hDisp

/-! ### 5. `#245` Reachable-State Margin Exactness & Unconditional Withdraw IM at Current Marks -/

private theorem foldl_ite_add_eq_map_sum (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) (acc : Nat) :
    l.foldl (fun a j => if p j then a + f j else a) acc =
      acc + (l.map fun j => if p j then f j else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases p x
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      omega

/-- From `PflMarginExact a`, `sumOpenCachedIm a.data` equals `(pflOf a).totalIm.toNat` (exact equality,
    because `PflFlatZero a` guarantees every active flat leg has `cachedIm = 0`). -/
theorem sumOpenCachedIm_eq_totalIm_of_pflMarginExact {a : ChainAcct} (hM : PflMarginExact a) :
    sumOpenCachedIm a.data = (pflOf a).totalIm.toNat := by
  obtain ⟨_, hIm, hFz⟩ := hM
  rw [hIm]
  unfold sumOpenCachedIm legSum
  rw [foldl_ite_add_eq_map_sum, Nat.zero_add]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' : j < MAX_LEGS.toNat := List.mem_range.mp hj
  change (if isOpenLeg (legOf a j) then (legOf a j).cachedIm.toNat else 0) =
    if (legOf a j).active = 0 then 0 else (legOf a j).cachedIm.toNat
  by_cases ha : (legOf a j).active = 0
  · simp [isOpenLeg, ha]
  · by_cases hs : (legOf a j).side = SIDE_FLAT
    · have h0 := (hFz j hj' (.inr hs)).2.1
      simp [isOpenLeg, ha, hs, h0]
    · simp [isOpenLeg, ha, hs]

/-- **#245 Unconditional `WithdrawCollateral` IM Safety at Current Marks on Every Reachable Chain State.**
    Composes the 21-opcode + foreign-program chain-level invariant (`core_compiled_trace_pfl_margin_exact`)
    with `WithdrawCollateralIMAtCurrentMarks` (Promise 6): on ANY chain state `cN` reachable via
    `TypedChainTrace w log c0 cN` from an invariant state `w.Inv c0`, ANY passing real compiled
    `Percolator.Core.dispatch` Op 7 (`WithdrawCollateral`) on `w.dexKey` satisfies:
    1. `totalIm = Σ cachedIm`, `totalMm = Σ cachedMm`, `totalLockedMm = Σ lockedMm`, and `PflFlatZero pAcct`,
    2. every open leg has `cachedIm = legExpIm` at current marks, and
    3. unconditionally (with NO `sumOpenCachedIm ≤ totalIm` premise):
       `sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat`. -/
theorem core_compiled_trace_withdraw_im_at_current_marks
    {w : TypedWorld} {log : List StepRec} {c0 cN : Chain}
    (tr : TypedChainTrace w log c0 cN) (h0 : w.Inv c0)
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSetup : LocalTxSetup cN ms sg ix w.progId) (hLive : VaultLive cN ms)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawCollateral)
    (hOk : coreOk cN w.progId ms sg ix = true)
    (hDex : ∀ dex rest, ms = dex :: rest → dex.key = w.dexKey) :
    ∃ dex pfl owner destTok mint vault tok rest pAcct,
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      cN.accts pfl.key = some pAcct ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      p0.totalIm.toNat = legSum Leg.cachedIm pAcct ∧
      p0.totalMm.toNat = legSum Leg.cachedMm pAcct ∧
      p0.totalLockedMm.toNat = legSum Leg.lockedMm pAcct ∧
      PflFlatZero pAcct ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j) (Market.readBytes (cN.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat := by
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, hMs, hEach, hImBound⟩ :=
    withdrawCollateralIMAtCurrentMarks_proved cN w.progId ms sg ix hSetup hLive w.hProgNe2022 hPos hOp hOk
  subst hMs
  have hSuc : ∃ post, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cN (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix w.progId) =
      .ok () post := by
    unfold coreOk Contract.succeeded at hOk
    cases hR : Percolator.Core.dispatch ACC_MEM_LO
        (serializeTx cN (dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest) sg ix w.progId) with
    | err _ _ =>
      rw [hR] at hOk
      cases hOk
    | ok u post =>
      cases u
      exact ⟨post, rfl⟩
  obtain ⟨post, hRun⟩ := hSuc
  obtain ⟨_, _, _, _, _, _, _, _, hEval, _, _, _, _, _, _, _, _, _⟩ :=
    withdrawCollateral_handler_refines_dispatch hSetup hLive w.hProgNe2022 hPos hOp hRun
  have hEv := (withdrawCollateral_eval_ok_iff _ _ _ _ _ _).mp hEval
  obtain ⟨_, _, _, _, _, _, hO1, hSz1U, hM1, _, _, _, hLink, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hEv
  have hSz1 : (cN.acctOrEmpty pfl.key).data.size = portfolioLayout.totalSize.toNat := by
    have h1 : (UInt64.ofNat (cN.acctOrEmpty pfl.key).data.size).toNat = PflOff.size.toNat :=
      congrArg UInt64.toNat hSz1U
    have hBound : (cN.acctOrEmpty pfl.key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hSetup.bounds.2.1 pfl (by simp))
    rw [UInt64.toNat_ofNat_of_lt' hBound] at h1
    exact h1.trans (congrArg UInt64.toNat portfolioLayout_totalSize)
  have hLookup : ∃ pAcct, cN.accts pfl.key = some pAcct := by
    cases hL : cN.accts pfl.key with
    | none =>
      have hEmp : (cN.acctOrEmpty pfl.key).data.size = 0 := by simp [Chain.acctOrEmpty, hL]
      exact absurd (hEmp.symm.trans hSz1) (by decide)
    | some pAcct => exact ⟨pAcct, rfl⟩
  obtain ⟨pAcct, hpLookup⟩ := hLookup
  have hEqAcct : cN.acctOrEmpty pfl.key = pAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hpLookup
  have hIsPfl : IsPflAcct w.progId pAcct := ⟨hEqAcct ▸ hO1, hEqAcct ▸ hSz1, hEqAcct ▸ hM1⟩
  have hPflDex : (pflOf pAcct).dex = w.dexKey := by
    have h0 : (pflOf (cN.acctOrEmpty pfl.key)).dex = dex.key := hLink
    rw [hEqAcct, hDex dex _ rfl] at h0
    exact h0
  obtain ⟨hTotIm, hTotMm, hTotLk, hFlatZ⟩ :=
    Percolator.Verify.PromiseCoreWaveHandlersLiq.core_compiled_trace_pfl_margin_exact
      tr h0 pfl.key pAcct hpLookup hIsPfl hPflDex
  have hSumLe : sumOpenCachedIm (cN.acctOrEmpty pfl.key).data ≤
      (PortfolioHeader.readBytes (cN.acctOrEmpty pfl.key).data).totalIm.toNat := by
    rw [hEqAcct]
    exact Nat.le_of_eq (sumOpenCachedIm_eq_totalIm_of_pflMarginExact ⟨hTotMm, hTotIm, hFlatZ⟩)
  exact ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, rfl, hpLookup,
    hTotIm, hTotMm, hTotLk, hFlatZ,
    fun j hj hO => by simpa only [hEqAcct] using hEach j hj (by simpa only [hEqAcct] using hO),
    by simpa only [hEqAcct] using hImBound hSumLe⟩

/-- Concrete `concreteTypedWorld.Inv openChain` witness for the active 1-leg Op 7 chain fixture. -/
private theorem openChain_inv : concreteTypedWorld.Inv openChain := by
  have hPflFz : PflFlatZero openPflAcct := by
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      have : MAX_LEGS.toNat = 8 := rfl
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hOr
      exact hOr.elim (fun h => absurd h (by decide +kernel)) (fun h => absurd h (by decide +kernel))
    all_goals exact fun _ => ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hPflEx : PflMmExact openPflAcct ∧ PflMarginExact openPflAcct := by
    refine ⟨?_, ?_, ?_, hPflFz⟩
    · unfold PflMmExact legSum
      decide +kernel
    · unfold legSum
      decide +kernel
    · unfold legSum
      decide +kernel
  refine ⟨openDexAcct, openVaultAcct, open_lookups.1, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, open_lookups.2.2.2.1,
    ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · unfold DexBucketsConserved
    decide +kernel
  · intro k a ha hMkt hDexEq
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hDexEq (by decide +kernel)
  · intro k a ha hPfl _
    have hMem := List.mem_of_find?_eq_some ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact hPflEx
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.2.1 (by decide +kernel)

/-- **Concrete consumer of `core_compiled_trace_withdraw_im_at_current_marks` (`#245` / `#247`).**
    Instantiates the trace-level unconditional Op 7 Withdraw IM theorem directly on
    `concreteTypedWorld.Inv openChain`, `TypedChainTrace.refl`, and `open_dispatch_ok`
    (with an active 1-leg portfolio at `cachedIm = totalIm = 500_000` and `amt = 40_000`). -/
theorem core_compiled_trace_withdraw_im_concrete_witness :
    ∃ (w : TypedWorld) (log : List StepRec) (c0 cN : Chain)
      (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (dex pfl owner destTok mint vault tok : TxAccMeta) (rest : List TxAccMeta) (pAcct : ChainAcct),
      TypedChainTrace w log c0 cN ∧
      w.Inv c0 ∧
      LocalTxSetup cN ms sg ix w.progId ∧
      VaultLive cN ms ∧
      0 < ix.size ∧
      byteArrayRead ix 0 = IxOp.withdrawCollateral ∧
      coreOk cN w.progId ms sg ix = true ∧
      ms = dex :: pfl :: owner :: destTok :: mint :: vault :: tok :: rest ∧
      cN.accts pfl.key = some pAcct ∧
      let amt := byteArrayReadU64 ix 1
      let p0 := PortfolioHeader.readBytes pAcct.data
      0 < amt ∧
      p0.totalIm.toNat = legSum Leg.cachedIm pAcct ∧
      p0.totalMm.toNat = legSum Leg.cachedMm pAcct ∧
      p0.totalLockedMm.toNat = legSum Leg.lockedMm pAcct ∧
      PflFlatZero pAcct ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → isOpenLeg (legAt pAcct.data j) = true →
        (legAt pAcct.data j).cachedIm.toNat =
          legExpIm (legAt pAcct.data j) (Market.readBytes (cN.acctOrEmpty (legAt pAcct.data j).market).data)) ∧
      sumOpenExpIm cN pAcct.data ≤ (p0.capital - amt).toNat + p0.totalLockedMm.toNat := by
  have hOk : coreOk openChain concreteTypedWorld.progId openMetas [witOwner7] (withdrawIx 40_000) = true := by
    obtain ⟨t, hEq⟩ := open_dispatch_ok
    change coreOk openChain witPid7 openMetas [witOwner7] (withdrawIx 40_000) = true
    unfold coreOk Contract.succeeded
    rw [hEq]
  have hDex : ∀ dex rest, openMetas = dex :: rest → dex.key = concreteTypedWorld.dexKey := by
    intro dex rest h
    cases h
    rfl
  obtain ⟨dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct, hMs, hLk,
    hIm, hMm, hLkMm, hFz, hEach, hBound⟩ :=
    core_compiled_trace_withdraw_im_at_current_marks (TypedChainTrace.refl (w := concreteTypedWorld) openChain)
      openChain_inv open_localSetup open_vaultLive (by decide) (by decide) hOk hDex
  exact ⟨concreteTypedWorld, [], openChain, openChain, openMetas, [witOwner7], withdrawIx 40_000,
    dex, pfl, owner, destTok, mint, vault, tok, rest, pAcct,
    TypedChainTrace.refl (w := concreteTypedWorld) openChain, openChain_inv, open_localSetup, open_vaultLive,
    by decide, by decide, hOk, hMs, hLk, by decide +kernel, hIm, hMm, hLkMm, hFz, hEach, hBound⟩

end Percolator.Core.Proofs
