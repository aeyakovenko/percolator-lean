import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.VaultPayoutsFwd
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseCoreDebitFwd

/-!
# Percolator.Core.Proofs.BufferAndInsSafety

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for the
`Percolator.Core.VaultOps` opcode — with ZERO shadow `VerifiedCpiHandler2` handlers:
- Op 21 (`IxOp.claimReward`, `VaultOps.handleClaimReward`)

Reuses `AbstractVaultSpecsCollateral` (`handleClaimReward_complete`),
`PromiseCoreDebitFwd` (`reaches_transfer`), `PromiseCoreFlatWithdrawFwd`,
`SplTokenSpecs.mirrorExecTransferChecked_base`, and `Core.Abi.BufferAndIns`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.CpiReadback
open LeanSVM.Verify.ConstructivePdaTransferAuto LeanSVM.Verify.SplExitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Impl (dexSolvent amountIx VaultSlot
  withdrawInsuranceHandler withdrawBufferHandler claimRewardHandler payoutHandler)
open Percolator.Core.Kernels Percolator.Core.VaultOps Percolator.Core.Abi
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)

/-! ### 1. Shared Dispatch, Solvency & Tightened SPL Delegate Authority Helpers -/

theorem dispatch_op21_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.claimReward) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleClaimReward ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

theorem coreOk_of_dispatch_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    coreOk c pid ms sg ix = true := by
  unfold coreOk Contract.succeeded
  rw [h]

private theorem coreOk_exists_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hOk : coreOk c pid ms sg ix = true) :
    ∃ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold coreOk Contract.succeeded at hOk
  cases hR : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ =>
    rw [hR] at hOk
    cases hOk
  | ok u post =>
    cases u
    exact ⟨post, rfl⟩

private theorem reject_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hFail : ∀ post, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () post) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  cases hRes : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    exact absurd hRes (hFail post)
  | err _ _ =>
    exact ⟨by simp [coreOk, Contract.succeeded, hRes], by simp [runCore, executeChainTxn, hRes]⟩

private theorem vaultLive_to_transferFunds {c : Chain} {ms : List TxAccMeta}
    (hL : VaultLive c ms) : ExitViewAuto.TransferFunds c ms :=
  ⟨hL.1, hL.2⟩

private theorem serializeTx_eq_withCpi (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    serializeTx c ms sg ix pid = serializeTxWithCpi c ms sg ix pid defaultCpiHandler :=
  rfl

private theorem withFrame_empty_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) :
    withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = serializeTx c ms sg ix pid :=
  rfl

private theorem dexSolvent_sub_rewards {d : Dex} {amt : UInt64}
    (hR : amt ≤ d.totalRewards) (hV : amt ≤ d.vaultBalance) (hSol : dexSolvent d) :
    dexSolvent { d with vaultBalance := d.vaultBalance - amt, totalRewards := d.totalRewards - amt } := by
  unfold dexSolvent at *
  dsimp only
  rw [UInt64.toNat_sub_of_le _ _ hR, UInt64.toNat_sub_of_le _ _ hV]
  have hRN := UInt64.le_iff_toNat_le.mp hR
  have hVN := UInt64.le_iff_toNat_le.mp hV
  omega

/-! ### 2. Concise Pre-CPI Peel Helpers (Bounds, Tight Auth & Reject Facts) -/

private theorem op21_pre_facts {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.claimReward)
    (hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    ∃ b : Slots c ms sg ix pid,
      let d0 := Dex.readBytes (b.acct 0).data
      let m0 := Market.readBytes (b.acct 1).data
      let amt := if byteArrayReadU64 ix 1 == 0 then m0.rewardAccrued else byteArrayReadU64 ix 1
      b.key 2 ∈ sg ∧ m0.rewardRecipient ≠ Pubkey.zero ∧ m0.rewardRecipient = b.key 2 ∧
      0 < amt ∧ amt ≤ m0.rewardAccrued ∧ amt ≤ d0.totalRewards := by
  have hH : runReward7 claimRewardHandler ACC_MEM_LO
      (withFrame .empty (serializeTxWithCpi c ms sg ix pid defaultCpiHandler)) = .ok () post := by
    rw [withFrame_empty_eq, ← handleClaimReward, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, auth, _, hNon, hAuth, hPosAmt, hFund, hLeD, _⟩ :=
    peel_payoutHandler S.bounds Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff
      true true (by decide) (by decide) (by decide) hH
  simp only [Bool.true_and] at hPosAmt hFund hLeD
  exact ⟨b, auth.signer, hNon, hAuth, hPosAmt, hFund, UInt64.le_iff_toNat_le.mpr hLeD⟩

/-! ### 3. The Promises of Op 21 -/

theorem claimRewardBooksAndAuth_proved : ClaimRewardBooksAndAuth := by
  refine ⟨?_, claimReward_splV1_iff, claimReward_splDyn2022_iff⟩
  intro c pid ms sg ix S hLive hNe22 hPos hOp hOk
  obtain ⟨post, hRun⟩ := coreOk_exists_post hOk
  have hH : handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler) = .ok () post := by
    rw [← serializeTx_eq_withCpi, ← dispatch_op21_eq S hPos hOp]
    exact hRun
  obtain ⟨b, auth, hLink, hNon, hAuth, hPosAmt, hFund, _, hLeV, hPre, ⟨hPost, hSplPost⟩⟩ :=
    handleClaimReward_complete S.bounds (defaultCpiHandler_satisfies_cpiPolicyAgave pid)
      hNe22 (vaultLive_to_transferFunds hLive) hH
  obtain ⟨b', _, _, _, _, _, hLeTot⟩ := op21_pre_facts S hPos hOp hRun
  have hLen : 7 ≤ ms.length := b.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨rewAuth, _ | ⟨mint, _ | ⟨vault, _ | ⟨destTok, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at hLen) | skip
  have hExec : runCore c pid (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg ix =
      commitTx c (dex :: mkt :: rewAuth :: mint :: vault :: destTok :: tok :: rest) sg post := by
    simp [runCore, executeChainTxn, hRun]
  obtain ⟨d', hdFound, _, _, hdRead⟩ := hPost.dexCommit
  obtain ⟨m', hmFound, _, _, hmRead⟩ := hPost.stateCommit
  have hRdD : Dex.readBytes (c.acctOrEmpty dex.key).data = Dex.read b.sPre (b.dataPtr 0) := hPre.dexRead
  have hRdM : Market.readBytes (c.acctOrEmpty mkt.key).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  have hLeVB : (if byteArrayReadU64 ix 1 == 0 then
      (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) ≤
      (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance :=
    UInt64.le_iff_toNat_le.mpr (hRdM.symm ▸ hLeV)
  have hdRead' : Dex.readBytes d'.data =
      { Dex.readBytes (c.acctOrEmpty dex.key).data with
        vaultBalance := (Dex.readBytes (c.acctOrEmpty dex.key).data).vaultBalance -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1),
        totalRewards := (Dex.readBytes (c.acctOrEmpty dex.key).data).totalRewards -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    rw [hRdM]
    exact hdRead
  have hmRead' : Market.readBytes m'.data =
      { Market.readBytes (c.acctOrEmpty mkt.key).data with
        rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
          (if byteArrayReadU64 ix 1 == 0 then
            (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued else byteArrayReadU64 ix 1) } := by
    have h1 : Market.readBytes m'.data =
        { Market.readBytes (c.acctOrEmpty mkt.key).data with
          rewardAccrued := (Market.readBytes (c.acctOrEmpty mkt.key).data).rewardAccrued -
            (if byteArrayReadU64 ix 1 == 0 then
              (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1) } := hmRead
    rw [← hRdM] at h1
    exact h1
  refine ⟨dex, mkt, rewAuth, destTok, mint, vault, tok, rest, d', m', rfl, ?_⟩
  dsimp only
  refine ⟨hRdM.symm ▸ hPosAmt,
    ⟨hRdM.symm ▸ hLink, hRdM.symm ▸ hNon, hRdM.symm ▸ hAuth, hRdM.symm ▸ hFund⟩, auth.signer,
    ⟨hRdD.symm ▸ auth.vault, hRdD.symm ▸ auth.quoteMint,
      auth.tokenProgram, auth.mintOwner, auth.vaultOwner⟩,
    hLeTot, hLeVB,
    hExec ▸ hdFound, hdRead',
    fun hSol => by
      rw [hdRead']
      exact dexSolvent_sub_rewards hLeTot hLeVB hSol,
    hExec ▸ hmFound, hmRead',
    ⟨hExec ▸ hPost.others, hExec ▸ hPost.othersNone⟩,
    fun hTok => by
      rw [hExec]
      have hV := hSplPost hTok
      exact ⟨trivial, ⟨hRdM.symm ▸ hV.debit, hRdM.symm ▸ hV.credit⟩, hV.untouched⟩⟩

theorem claimRewardRejectsUnauthorized_proved : ClaimRewardRejectsUnauthorized := by
  intro c pid dex mkt rewAuth destTok mint vault tok rest sg ix ms S hPos hOp hBad
  refine reject_of_no_ok fun post hRun => ?_
  obtain ⟨b, hSig, hNon, hEq, hPosAmt, hFund, _⟩ := op21_pre_facts S hPos hOp hRun
  have hK2 : b.key 2 = rewAuth.key := rfl
  have hA1 : b.acct 1 = c.acctOrEmpty mkt.key := rfl
  rw [hK2] at hSig hEq
  rw [hA1] at hNon hEq hPosAmt hFund
  rcases hBad with hNoSig | hZero | hNe | ⟨_, hAmt0 | hLt⟩
  · exact hNoSig hSig
  · exact hNon hZero
  · exact hNe hEq
  · rw [hAmt0] at hPosAmt
    exact (by decide : ¬ (0 : UInt64) < 0) hPosAmt
  · exact Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp hFund) (UInt64.lt_iff_toNat_lt.mp hLt)

end Percolator.Core.Proofs
