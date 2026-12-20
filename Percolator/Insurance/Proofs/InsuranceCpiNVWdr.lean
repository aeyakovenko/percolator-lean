import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceDeposit
import Percolator.Insurance.Proofs.InsuranceWithdraw
import Percolator.Verify.PromiseInsBufWithdrawCpi
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceCpiNV

Concrete outer-existential (`∃`) non-vacuity witnesses (`*NV`) and master bundle
`insurance_cpi_complete : InsuranceCpiPromises` for `Percolator.InsuranceModule` Half 2.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerCpiWriteback
open LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward LeanSVM.Verify.ExitViewAuto
open LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule
open Percolator.Insurance.Audit Percolator.Insurance.Abi
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseInsBufWithdrawCpi
open Percolator.Verify.TypedInsCpiForward

/-! ### Shared Fixture Lookups, `LocalTxSetup`, `InsLive`, and `LedgerFunds` -/

private theorem mkInsChain_mem {slot : UInt64} {accts : List ChainAcct} {k : Pubkey} {a : ChainAcct}
    (h : (mkInsChain slot accts).accts k = some a) : a ∈ accts := by
  simp only [mkInsChain, mkChain, Option.map_eq_some_iff] at h
  obtain ⟨⟨ek, ea⟩, hFind, hEq⟩ := h
  have hMem := List.mem_of_find?_eq_some hFind
  have hMap := List.mem_map.mp hMem
  obtain ⟨orig, hOrig, hPair⟩ := hMap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hEqOrig : orig = a := by
    cases orig
    exact hEq
  exact hEqOrig ▸ hOrig

private theorem cpiLiquidity_localSetup (ins fronted userBal vaultBal : UInt64)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (hMsLen : ms.length ≤ 10) (hIxLen : ix.size ≤ 64)
    (hKeys : (ms.map TxAccMeta.key).Nodup) :
    LocalTxSetup (mkInsChain 80 (cpiLiquidityAccts ins fronted userBal vaultBal)) ms sg ix pid := by
  refine LocalTxSetup.ofLookups ?_ (Nat.le_trans hMsLen (by decide))
    (Nat.le_trans hIxLen (by decide)) hKeys
  intro m _ a ha
  have hMem := mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, size_patchFieldList]
    decide

private theorem cpiLiquidity_live (ins fronted userBal vaultBal : UInt64) (ms : List TxAccMeta) :
    InsLive (mkInsChain 80 (cpiLiquidityAccts ins fronted userBal vaultBal)) ms := by
  intro k _ a ha
  have hMem := mkInsChain_mem ha
  simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
    mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]

private theorem wd_funds : LedgerFunds cpiWithdrawFrontedChain := by
  refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
  · have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [mkCpiPoolAcct, mkCpiReceiptAcct, mkSysAcct, mkCpiDexAcct, mkCpiMktAcct,
      mkSplTokAcct, mkSplMintAcct, mkSplProgAcct, mkCoreProgAcct, insPoolRent]
  · have hMem := mkInsChain_mem ha
    simp only [cpiLiquidityAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.2.2 (by decide +kernel)
    · exact absurd hNat.2.1 (by decide +kernel)
    · exact absurd hNat.2.2 (by decide +kernel)
    · exact absurd hNat.1 (by decide)
    · exact absurd hNat.1 (by decide)

/-! ### 1. Unknown Opcode Non-Vacuity Witness -/

theorem dispatch_rejects_unknown_opcode_nv : DispatchRejectsUnknownOpcodeNV := by
  let c := cpiDepositZeroChain
  let ms : List TxAccMeta := [⟨insInstantPoolKey, false⟩, ⟨insReceiptKey, false⟩, ⟨insOwnerKey, false⟩]
  let ix : ByteArray := ⟨#[6]⟩
  have hS : LocalTxSetup c ms [insOwnerKey] ix insPid :=
    cpiLiquidity_localSetup 10_000 0 20_000 10_000 ms [insOwnerKey] ix insPid
      (by decide) (by decide) (by decide)
  have hRej := dispatch_rejects_unknown_opcode c insPid ms [insOwnerKey] ix defaultCpiHandler hS
    (Or.inr (by decide))
  exact ⟨c, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey, ix, defaultCpiHandler,
    hS, by decide, by decide, hRej.1, hRej.2⟩

/-! ### 2. Real 2-Level Linked-CPI `Op 2 Withdraw` Witnesses (With `insFronted = 2_000 > 0`!) -/

/-- Real 2-level linked CPI runtime (`InsuranceModule -> Core.dispatch -> SPL Token v1`), kept
    strictly in `Proofs/` (never imported by `Percolator/Insurance/Audit/`). -/
private def coreLinkedCpi (callerPid corePid : Pubkey) : VerifyCpiHandler :=
  fun mem inv =>
    (CalleeLinkDepth.depthCpiFullHandler
      (fun k => if k == corePid then some Percolator.Core.dispatch else none)
      2 (fun m i => (defaultCpiHandler m i, none)) [callerPid] [pubkeyToBytes corePid] mem inv).1

private theorem withdraw_settled_to_nv
    {c : Chain} {pid pool receipt owner dex mkt dest mint vault core : Pubkey} {burn payVal : UInt64}
    (S : LocalTxSetup c
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
        dest mint vault splTokenProgId core {})
      [owner] (withdrawIx burn) pid)
    (hTag2 : byteArrayRead (withdrawIx burn) 0 = 2)
    (hPayPos : 0 < payVal)
    (hKind0 : (poolOf c pool).kind = 0)
    (hDelay0 : (poolOf c pool).delay = 0)
    (hMktSz : (c.acctOrEmpty mkt).data.size = Market.size.toNat)
    (hPayLive : withdrawLivePayout c pool mkt (withdrawIx burn) = payVal)
    (hIxReq : ixReq (withdrawIx burn) = burn)
    (hEn : WithdrawEnabled c
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
        dest mint vault splTokenProgId core {})
      [owner] (withdrawIx burn) pid pool receipt owner dex mkt dest mint vault splTokenProgId core)
    (hFunds : LedgerFunds c)
    (hLedger : CoreLedger (bundle10 (StrictInput.Prefix.ofLocal 10 S)) [] [pubkeyToBytes core]
      (withdrawLivePayout c pool mkt (withdrawIx burn)))
    (hReg : Registered core
      (fun k => if k == core then some Percolator.Core.dispatch else none)
      (fun m i => (defaultCpiHandler m i, none)) pid [])
    (hPidTok : pid ≠ splTokenProgId)
    (hNe : mkt ≠ pool ∧ mkt ≠ receipt ∧ mkt ≠ vault ∧ mkt ≠ dest ∧ mkt ≠ dex)
    (hPreLam :
      (c.acctOrEmpty pool).lamports ≠ 0 ∧ (c.acctOrEmpty receipt).lamports ≠ 0 ∧
      (c.acctOrEmpty mkt).lamports ≠ 0 ∧ (c.acctOrEmpty dex).lamports ≠ 0 ∧
      (c.acctOrEmpty vault).lamports ≠ 0 ∧ (c.acctOrEmpty dest).lamports ≠ 0) :
    let ms := Audit.withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
    let ix := withdrawIx burn
    let cpi := coreLinkedCpi pid core
    insLinkedOk c pid core ms [owner] ix cpi = true ∧
    ∃ p' r' m' d' v' dst',
      (runInsLinked c pid core ms [owner] ix cpi).accts pool = some p' ∧
      (runInsLinked c pid core ms [owner] ix cpi).accts receipt = some r' ∧
      (runInsLinked c pid core ms [owner] ix cpi).accts mkt = some m' ∧
      (runInsLinked c pid core ms [owner] ix cpi).accts dex = some d' ∧
      (runInsLinked c pid core ms [owner] ix cpi).accts vault = some v' ∧
      (runInsLinked c pid core ms [owner] ix cpi).accts dest = some dst' ∧
      (InsPoolView.readBytes p'.data).totalShares =
        (InsPoolView.readBytes (c.acctOrEmpty pool).data).totalShares - burn ∧
      (InsReceiptView.readBytes r'.data).shares =
        (InsReceiptView.readBytes (c.acctOrEmpty receipt).data).shares - burn ∧
      (Market.readBytes m'.data).insurance =
        (Market.readBytes (c.acctOrEmpty mkt).data).insurance - payVal ∧
      (Market.readBytes m'.data).insFronted =
        (Market.readBytes (c.acctOrEmpty mkt).data).insFronted ∧
      (Dex.readBytes d'.data).totalInsurance =
        (Dex.readBytes (c.acctOrEmpty dex).data).totalInsurance - payVal ∧
      (Dex.readBytes d'.data).vaultBalance =
        (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - payVal ∧
      v'.splAmount = (c.acctOrEmpty vault).splAmount - payVal ∧
      dst'.splAmount = (c.acctOrEmpty dest).splAmount + payVal := by
  let reg : ProgramRegistry := fun k => if k == core then some Percolator.Core.dispatch else none
  let fb : VerifyCpiFullHandler := fun m i => (defaultCpiHandler m i, none)
  let ms := Audit.withdrawMetas pool receipt owner dex mkt dest mint vault splTokenProgId core
  let ix := withdrawIx burn
  have hS10 : StrictInput.Prefix 10 c
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
        dest mint vault splTokenProgId core {})
      [owner] ix pid := StrictInput.Prefix.ofLocal 10 S
  have hSet := instant_withdraw_cpi_settled
    (reg := reg) (d := 0) (fb := fb) (linked := [pubkeyToBytes core])
    (caller := pid) (stack := [])
    hS10 hTag2 hDelay0 hEn (hPayLive.symm ▸ hPayPos) hFunds hLedger hReg
    (List.mem_singleton_self _) hPidTok
  obtain ⟨hPayEq, hSucc, hAccts, hPoolBurn, hRecBurn, hMktDeb, hDexTotDeb, hDexVbDeb,
    hVaultDeb, hDestCred, _, _, _⟩ := hSet
  have hOk : insLinkedOk c pid core ms [owner] ix (coreLinkedCpi pid core) = true := hSucc
  let c' := runInsLinked c pid core ms [owner] ix (coreLinkedCpi pid core)
  have hAccts' : c'.accts = (withdrawFullContract c pid pool receipt owner dex mkt dest mint
      vault splTokenProgId core [owner] ix {}).commit ⟨pid, ms, [owner]⟩ c := hAccts
  have hEvLoc : (withdrawAction (poolOf c pool).kind).eval
      (withdrawInput c pid pool receipt owner dex mkt dest mint vault splTokenProgId core [owner] ix {})
      c.slot = .ok (withdrawReadOf c pool receipt dex mkt dest vault splTokenProgId ix ms,
        withdrawPlanOf c pool receipt dex mkt dest vault splTokenProgId ix ms,
        (withdrawPoolWrites (withdrawReadOf c pool receipt dex mkt dest vault splTokenProgId ix ms)
          c.slot (withdrawPlanOf c pool receipt dex mkt dest vault splTokenProgId ix ms)).words,
        (withdrawReceiptWrites (withdrawReadOf c pool receipt dex mkt dest vault splTokenProgId ix ms)
          c.slot (withdrawPlanOf c pool receipt dex mkt dest vault splTokenProgId ix ms)).words) :=
    (withdraw_eval_ok_iff hS10 _).mpr ⟨hEn, rfl⟩
  have hLocEq : withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
      core [owner] ix {} =
      Contract.seq
        (Contract.words pool
          (withdrawPoolWrites (withdrawReadOf c pool receipt dex mkt dest vault splTokenProgId ix ms)
            c.slot (withdrawPlanOf c pool receipt dex mkt dest vault splTokenProgId ix ms)).words)
        (Contract.words receipt
          (withdrawReceiptWrites (withdrawReadOf c pool receipt dex mkt dest vault splTokenProgId ix ms)
            c.slot (withdrawPlanOf c pool receipt dex mkt dest vault splTokenProgId ix ms)).words) := by
    unfold withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEvLoc]
    rfl
  have hLamApply (k : Pubkey) :
      ((withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId core
        [owner] ix {}).apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := by
    simp only [withdrawFullContract, Percolator.Verify.PromiseCoreDebitFwd.coreDebitContract,
      Contract.apply, splTransfer_lamports, Contract.words_lamports, hLocEq]
  have hLookup (k : Pubkey) (hWr : metaIsWritable ms k = true) (hNz : (c.acctOrEmpty k).lamports ≠ 0) :
      ∃ a, c'.accts k = some a ∧ c'.acctOrEmpty k = a := by
    have hCom := congrFun hAccts' k
    simp only [Contract.commit, hWr, ↓reduceIte] at hCom
    have hNz' : ((withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty k).lamports ≠ 0 := (hLamApply k).symm ▸ hNz
    have hBeq : (((withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty k).lamports == 0) = false := beq_eq_false_iff_ne.mpr hNz'
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hCom
    exact ⟨_, hCom, by simp [Chain.acctOrEmpty, hCom]⟩
  have hPayGt0 : 0 < withdrawPayout c pool receipt mkt ix := by
    rw [hPayEq, hPayLive]
    exact hPayPos
  have hWrPool : metaIsWritable ms pool = true := by simp [ms, Audit.withdrawMetas, metaIsWritable]
  have hWrRec : metaIsWritable ms receipt = true := hEn.wrRec
  have hWrMkt : metaIsWritable ms mkt = true := (hEn.posPayoutGates hPayGt0).2.1
  have hWrDex : metaIsWritable ms dex = true := (hEn.posPayoutGates hPayGt0).1
  have hWrVault : metaIsWritable ms vault = true := (hEn.posPayoutGates hPayGt0).2.2.2.1
  have hWrDest : metaIsWritable ms dest = true := (hEn.posPayoutGates hPayGt0).2.2.1
  obtain ⟨p', hp', hpEq⟩ := hLookup pool hWrPool hPreLam.1
  obtain ⟨r', hr', hrEq⟩ := hLookup receipt hWrRec hPreLam.2.1
  obtain ⟨m', hm', hmEq⟩ := hLookup mkt hWrMkt hPreLam.2.2.1
  obtain ⟨d', hd', hdEq⟩ := hLookup dex hWrDex hPreLam.2.2.2.1
  obtain ⟨v', hv', hvEq⟩ := hLookup vault hWrVault hPreLam.2.2.2.2.1
  obtain ⟨dst', hdst', hdstEq⟩ := hLookup dest hWrDest hPreLam.2.2.2.2.2
  have hFrontedKept : (Market.readBytes m'.data).insFronted =
      (Market.readBytes (c.acctOrEmpty mkt).data).insFronted := by
    have hCom := congrFun hAccts' mkt
    simp only [Contract.commit, hWrMkt, ↓reduceIte] at hCom
    have hNz' : ((withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty mkt).lamports ≠ 0 := (hLamApply mkt).symm ▸ hPreLam.2.2.1
    have hBeq : (((withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty mkt).lamports == 0) = false := beq_eq_false_iff_ne.mpr hNz'
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hCom
    have hM'Eq : m' = (withdrawFullContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty mkt := Option.some.inj (hm'.symm.trans hCom)
    have hMidMkt : (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault splTokenProgId
        core [owner] ix {}).apply c.acctOrEmpty mkt = c.acctOrEmpty mkt := by
      rw [hLocEq]
      simp only [Contract.apply]
      rw [words_apply_other receipt mkt _ _ hNe.2.1, words_apply_other pool mkt _ _ hNe.1]
    rw [hM'Eq]
    unfold withdrawFullContract Percolator.Verify.PromiseCoreDebitFwd.coreDebitContract
    simp only [Contract.splTransfer, Contract.words, Contract.apply,
      hNe.2.2.1, hNe.2.2.2.1, hNe.2.2.2.2, ↓reduceIte, hMidMkt, hKind0,
      Percolator.Verify.PromiseCoreDebitFwd.bucket, beq_self_eq_true,
      Percolator.Verify.PromiseCoreDebitFwd.insurance]
    exact byteArrayReadU64_patch_disjoint
      (by
        rw [hMktSz]
        decide)
      (Or.inr (by decide))
  refine ⟨hOk, p', r', m', d', v', dst', hp', hr', hm', hd', hv', hdst', ?_, ?_, ?_, hFrontedKept,
    ?_, ?_, ?_, ?_⟩
  · show byteArrayReadU64 p'.data InsPoolOff.totalShares.toNat =
      byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.totalShares.toNat - burn
    rw [← hpEq, ← hIxReq]
    exact hPoolBurn
  · show byteArrayReadU64 r'.data InsRecOff.shares.toNat =
      byteArrayReadU64 (c.acctOrEmpty receipt).data InsRecOff.shares.toNat - burn
    rw [← hrEq, ← hIxReq]
    exact hRecBurn
  · show byteArrayReadU64 m'.data Market.insuranceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty mkt).data Market.insuranceOff.toNat - payVal
    rw [← hmEq, ← hPayLive]
    simp only [Percolator.Verify.PromiseCoreDebitFwd.bucket, hKind0, beq_self_eq_true, ↓reduceIte,
      Percolator.Verify.PromiseCoreDebitFwd.insurance] at hMktDeb
    exact hMktDeb
  · show byteArrayReadU64 d'.data Dex.totalInsuranceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalInsuranceOff.toNat - payVal
    rw [← hdEq, ← hPayLive]
    simp only [Percolator.Verify.PromiseCoreDebitFwd.bucket, hKind0, beq_self_eq_true, ↓reduceIte,
      Percolator.Verify.PromiseCoreDebitFwd.insurance] at hDexTotDeb
    exact hDexTotDeb
  · show byteArrayReadU64 d'.data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - payVal
    rw [← hdEq, ← hPayLive]
    exact hDexVbDeb
  · rw [← hvEq, ← hPayLive]
    exact hVaultDeb
  · rw [← hdstEq, ← hPayLive]
    exact hDestCred

private abbrev wdReg : ProgramRegistry :=
  fun k => if k == insCoreProgKey then some Percolator.Core.dispatch else none

private abbrev wdFb : VerifyCpiFullHandler :=
  fun m i => (defaultCpiHandler m i, none)

private theorem wdReg_registered :
    Registered insCoreProgKey wdReg wdFb insPid [] := by
  refine ⟨by simp [wdReg], by decide, ?_, by decide, by decide, ?_⟩
  · intro k hk
    have hNe : k ≠ insCoreProgKey := fun h => hk (by simp [h])
    simp [wdReg, beq_eq_false_iff_ne.mpr hNe]
  · exact defaultCpiHandler_satisfies_cpiPolicyAgave insCoreProgKey

private theorem wd_setup_signed :
    LocalTxSetup cpiWithdrawFrontedChain
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas insInstantPoolKey insReceiptKey
        insOwnerKey insDexKey insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId
        insCoreProgKey {})
      [insOwnerKey] (withdrawIx 500) insPid :=
  cpiLiquidity_localSetup 10_000 2_000 20_000 10_000 cpiWdMs [insOwnerKey] (withdrawIx 500) insPid
    (by decide) (by decide) (by decide)

private theorem wd_pool_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey =
      mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId := rfl

private theorem wd_rec_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insReceiptKey =
      mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0 := rfl

private theorem wd_dex_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insDexKey = mkCpiDexAcct 10_000 10_000 := rfl

private theorem wd_mkt_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insMktKey =
      mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000 := rfl

private theorem wd_dest_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insUserTokKey =
      mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000 := rfl

private theorem wd_mint_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insMintKey = mkSplMintAcct insMintKey 6 := rfl

private theorem wd_vault_acct :
    cpiWithdrawFrontedChain.acctOrEmpty insVaultKey =
      mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000 := rfl

private theorem wd_tok_acct :
    cpiWithdrawFrontedChain.acctOrEmpty splTokenProgId = mkSplProgAcct := rfl

private theorem wd_livePay_val :
    withdrawLivePayout cpiWithdrawFrontedChain insInstantPoolKey insMktKey (withdrawIx 500) = 2_500 := by
  simp only [withdrawLivePayout, withdrawCash, matching, poolOf, wd_pool_acct, wd_mkt_acct]
  decide +kernel

private theorem wd_enabled :
    WithdrawEnabled cpiWithdrawFrontedChain
      (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas insInstantPoolKey insReceiptKey
        insOwnerKey insDexKey insMktKey insUserTokKey insMintKey insVaultKey splTokenProgId
        insCoreProgKey {})
      [insOwnerKey] (withdrawIx 500) insPid
      insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
      insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · rw [wd_pool_acct]
    rfl
  · rw [wd_pool_acct]
    decide +kernel
  · simp only [poolOf, wd_pool_acct]
    decide +kernel
  · simp only [poolOf, wd_pool_acct]
    decide +kernel
  · simp only [poolDex, wd_pool_acct]
    decide +kernel
  · simp only [poolOf, wd_pool_acct]
    decide +kernel
  · simp only [poolMint, wd_pool_acct]
    decide +kernel
  · rw [wd_rec_acct]
    rfl
  · rw [wd_rec_acct]
    decide +kernel
  · simp only [recOf, wd_rec_acct]
    decide +kernel
  · simp only [recOf, wd_rec_acct]
    decide +kernel
  · simp only [recOf, wd_rec_acct]
    decide +kernel
  · decide +kernel
  · simp only [recOf, poolOf, wd_rec_acct, wd_pool_acct]
    decide +kernel
  · simp only [poolOf, wd_pool_acct]
    decide +kernel
  · intro hCd
    exfalso
    have h0 : poolCooldown cpiWithdrawFrontedChain insInstantPoolKey = 0 := by
      simp only [poolCooldown, wd_pool_acct]
      decide +kernel
    rw [h0] at hCd
    exact absurd hCd (by decide)
  · simp only [withdrawMinPayout, withdrawPayout, withdrawLivePayout, withdrawCash,
      withdrawCapLimit, matching, poolOf, recOf, wd_pool_acct, wd_rec_acct, wd_mkt_acct]
    decide +kernel
  · decide
  · simp only [recOf, wd_rec_acct]
    decide +kernel
  · intro hDel
    exfalso
    have h0 : (poolOf cpiWithdrawFrontedChain insInstantPoolKey).delay = 0 := by
      simp only [poolOf, wd_pool_acct]
      decide +kernel
    rw [h0] at hDel
    exact absurd hDel (by decide)
  · intro _
    exact ⟨by decide, by decide, by decide, by decide, Or.inl rfl⟩

private theorem wd_coreLedger :
    CoreLedger (bundle10 (StrictInput.Prefix.ofLocal 10 wd_setup_signed)) [] [pubkeyToBytes insCoreProgKey]
      (withdrawLivePayout cpiWithdrawFrontedChain insInstantPoolKey insMktKey (withdrawIx 500)) := by
  rw [wd_livePay_val]
  refine ⟨by simp, by decide +kernel, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
    rw [wd_pool_acct]
    decide +kernel
  · change (cpiWithdrawFrontedChain.acctOrEmpty splTokenProgId).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
    rw [wd_tok_acct]
    decide +kernel
  · change pdaDerive (insSeedBytes
      (poolTag (byteArrayRead (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data InsPoolOff.poolKind.toNat))
      insMktKey
      (byteArrayReadU64 (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data InsPoolOff.cooldownSlots.toNat)
      (byteArrayReadU64 (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data
        InsPoolOff.withdrawDelaySlots.toNat)
      (byteArrayRead (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data InsPoolOff.bump.toNat))
      (pubkeyToBytes insPid) = pubkeyToBytes insInstantPoolKey
    rw [wd_pool_acct]
    decide +kernel
  · change ed25519IsOffCurve insInstantPoolKey = true
    decide +kernel
  · change insInstantPoolKey ≠ Pubkey.zero
    decide
  · change (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).owner = insCoreProgKey
    rw [wd_dex_acct]
    rfl
  · change (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).executable = false
    rw [wd_dex_acct]
    rfl
  · change (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data.size = Dex.size.toNat
    rw [wd_dex_acct]
    decide +kernel
  · change (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).magic = MAGIC_DEX
    rw [wd_dex_acct]
    decide +kernel
  · change (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).quoteMint = insMintKey
    rw [wd_dex_acct]
    decide +kernel
  · change (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).vaultPda = insVaultKey
    rw [wd_dex_acct]
    decide +kernel
  · change (2_500 : UInt64) ≤
      if byteArrayRead (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data InsPoolOff.poolKind.toNat == 0
      then (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).totalInsurance
      else (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).totalBuffer
    rw [wd_pool_acct, wd_dex_acct]
    decide +kernel
  · change (2_500 : UInt64) ≤ (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).vaultBalance
    rw [wd_dex_acct]
    decide +kernel
  · change (cpiWithdrawFrontedChain.acctOrEmpty insMktKey).executable = false
    rw [wd_mkt_acct]
    rfl
  · change (cpiWithdrawFrontedChain.acctOrEmpty insMktKey).data.size = Market.size.toNat
    rw [wd_mkt_acct]
    decide +kernel
  · change (Market.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insMktKey).data).dex = insDexKey
    rw [wd_mkt_acct]
    decide +kernel
  · change (if byteArrayRead (cpiWithdrawFrontedChain.acctOrEmpty insInstantPoolKey).data InsPoolOff.poolKind.toNat == 0
      then (Market.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insMktKey).data).insuranceAuth
      else (Market.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insMktKey).data).bufferAuth) = insInstantPoolKey
    rw [wd_pool_acct, wd_mkt_acct]
    decide +kernel
  · change SplTransferFacts
      (cpiWithdrawFrontedChain.acctOrEmpty insVaultKey)
      (cpiWithdrawFrontedChain.acctOrEmpty insMintKey)
      (cpiWithdrawFrontedChain.acctOrEmpty insUserTokKey)
      insMintKey insVaultKey 2_500
      (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).decimals
    rw [wd_vault_acct, wd_mint_acct, wd_dest_acct, wd_dex_acct]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      Or.inl (by decide +kernel), ?_, ?_, rfl, rfl⟩
    all_goals decide +kernel
  · change pdaDerive
      (pda3SeedsBytes TAG_DEX_VAULT insDexKey
        (Dex.readBytes (cpiWithdrawFrontedChain.acctOrEmpty insDexKey).data).vaultBump)
      (pubkeyToBytes insCoreProgKey) = pubkeyToBytes insVaultKey
    rw [wd_dex_acct]
    decide +kernel
  · change ed25519IsOffCurve insVaultKey = true
    decide +kernel

theorem withdraw_cash_only_and_bounds_nv : WithdrawCashOnlyAndBoundsNV := by
  have hPayAudit : insWithdrawPayout cpiWithdrawFrontedChain insInstantPoolKey insReceiptKey insMktKey 500 = 2_500 := by
    simp only [insWithdrawPayout, insWithdrawCash, insMktMatchesPool, wd_pool_acct, wd_rec_acct, wd_mkt_acct]
    decide +kernel
  have hSettled := withdraw_settled_to_nv (payVal := 2_500)
    wd_setup_signed (by decide) (by decide)
    (by
      simp only [poolOf, wd_pool_acct]
      decide +kernel)
    (by
      simp only [poolOf, wd_pool_acct]
      decide +kernel)
    (by
      rw [wd_mkt_acct]
      decide +kernel)
    wd_livePay_val (by decide +kernel)
    wd_enabled wd_funds wd_coreLedger wdReg_registered (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by
        rw [wd_pool_acct]
        decide,
      by
        rw [wd_rec_acct]
        decide,
      by
        rw [wd_mkt_acct]
        decide,
      by
        rw [wd_dex_acct]
        decide,
      by
        rw [wd_vault_acct]
        decide,
      by
        rw [wd_dest_acct]
        decide⟩
  obtain ⟨hOk, p', r', m', d', v', dst', hp', hr', hm', hd', hv', hdst',
    hPT, hRS, hMI, hMF, hDT, hDV, hVS, hDS⟩ := hSettled
  refine ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500,
    coreLinkedCpi insPid insCoreProgKey,
    p', r', m', d', v', dst',
    wd_setup_signed, cpiLiquidity_live 10_000 2_000 20_000 10_000 cpiWdMs,
    by decide, by decide, by decide, hPayAudit.symm ▸ (by decide), ?_, hOk,
    hp', hr', hm', hd', hv', hdst', hPT, hRS,
    hPayAudit.symm ▸ hMI, hMF, hPayAudit.symm ▸ hDT, hPayAudit.symm ▸ hDV,
    hPayAudit.symm ▸ hVS, hPayAudit.symm ▸ hDS⟩
  rw [wd_mkt_acct]
  decide +kernel

private theorem valid_input_with_linked {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec}
    {ixLen : UInt64} {linked : List (List UInt8)} (hv : ValidSerializedInput s input accs ixLen) :
    ValidSerializedInput { s with linkedCalleeProgs := linked } input accs ixLen :=
  ⟨hv.1, hv.2, hv.3, hv.4, hv.5, hv.6⟩

private theorem readU8_with_linked {s : SvmState} {linked : List (List UInt8)} {p : Ptr} :
    ({ s with linkedCalleeProgs := linked }).readU8 p = s.readU8 p := rfl

private theorem readU64_with_linked {s : SvmState} {linked : List (List UInt8)} {p : Ptr} :
    ({ s with linkedCalleeProgs := linked }).readU64 p = s.readU64 p := rfl

private theorem readU8_withCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler} {p : Ptr} :
    (serializeTxWithCpi c ms sg ix pid cpi).readU8 p = (serializeTx c ms sg ix pid).readU8 p := rfl

private theorem readU64_withCpi {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler} {p : Ptr} :
    (serializeTxWithCpi c ms sg ix pid cpi).readU64 p = (serializeTx c ms sg ix pid).readU64 p := rfl

private theorem wd_unsigned_linked_err_gen
    {c : Chain} {pid pool receipt owner dex mkt dest mint vault core : Pubkey} {burn : UInt64}
    {ms : List TxAccMeta} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    (hMs : ms = Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex
      mkt dest mint vault splTokenProgId core {})
    (hS0 : LocalTxSetup c ms [] (withdrawIx burn) pid)
    (hTag2 : byteArrayRead (withdrawIx burn) 0 = 2)
    (hPoolSz : InsPoolOff.poolKind.toNat < (c.acctOrEmpty pool).data.size)
    (hPoolSz64 : (c.acctOrEmpty pool).data.size < 2 ^ 64)
    (hKind0 : byteArrayRead (c.acctOrEmpty pool).data InsPoolOff.poolKind.toNat = 0) :
    let ix := withdrawIx burn
    ∃ e s', Percolator.InsuranceModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms [] ix pid cpi with linkedCalleeProgs := linked } = .err e s' := by
  let ix := withdrawIx burn
  let s0 : SvmState :=
    { serializeTxWithCpi c ms [] ix pid cpi with linkedCalleeProgs := linked }
  cases hDisp : Percolator.InsuranceModule.dispatch ACC_MEM_LO s0 with
  | err e s' => exact ⟨e, s', hDisp⟩
  | ok u s' =>
    exfalso
    cases u
    have hValid : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c ms []) (UInt64.ofNat ix.size) :=
      valid_input_with_linked (hS0.bounds.valid_input_withCpi pid cpi)
    have hParse := hValid.parseIxOnly_valid
    have hIxSz : ix.size = 9 := by
      simp [ix, withdrawIx, ByteArray.size, u64ToLeBytes]
    have hIxPos0 : (0 : UInt64).toNat < ix.size := by
      rw [hIxSz]
      decide
    have hIxByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8) = 2 := by
      rw [readU8_with_linked, readU8_withCpi]
      have h1 := hS0.ixByte 0 hIxPos0
      rw [u64_add_0] at h1
      exact h1.trans hTag2
    have hMsLen : ms.length = 10 := by
      rw [hMs]
      rfl
    have hLen10 : (txAccSpecs c ms []).length = 10 := by
      rw [txAccSpecs_length, hMsLen]
    have hK0 : (ms[0]'(by omega)).key = pool := by
      simp [hMs, Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas]
    have hAcct0 : hS0.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool := congrArg c.acctOrEmpty hK0
    have hPeek : peekPoolKind ACC_MEM_LO s0 = .ok 0 s0 := by
      unfold peekPoolKind
      rw [CheckedDispatch.bind_ok hParse]
      dsimp only
      rw [CheckedDispatch.bind_ok (by
        unfold AccountView.dataLen rawLoadU64
        rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms []) 0) s0 =
          .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms []) 0 + ABI.accDataLenOffset)) s0)]
      have hLen : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms []) 0 + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty pool).data.size := by
        rw [readU64_with_linked, readU64_withCpi]
        have h1 := (hS0.facts 0 (by omega)).dataLen
        rwa [hAcct0] at h1
      rw [hLen, hLen10]
      have hGt1 : decide (UInt64.ofNat (c.acctOrEmpty pool).data.size > InsPoolOff.poolKind) = true := by
        rw [decide_eq_true_eq]
        change InsPoolOff.poolKind < UInt64.ofNat (c.acctOrEmpty pool).data.size
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPoolSz64]
        exact hPoolSz
      have hGt : (UInt64.ofNat 10 ≥ 1 &&
          UInt64.ofNat (c.acctOrEmpty pool).data.size > InsPoolOff.poolKind) = true := by
        simp [hGt1]
      rw [hGt]
      simp only [↓reduceIte, loadU8, rawLoadU8]
      have hRd : s0.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms []) 0) +
          InsPoolOff.poolKind) = 0 := by
        rw [readU8_with_linked, readU8_withCpi]
        have h1 := (hS0.facts 0 (by omega)).readU8 InsPoolOff.poolKind (by
          rw [hAcct0]
          omega)
        rw [hAcct0] at h1
        exact h1.trans hKind0
      rw [hRd]
    have hNC : ∀ i (hi : i < 9),
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms []) i) s0 =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c ms []) (i + 1)) s0 :=
      fun i hi => hValid.nextCursor_at (by omega)
    have hND : ∀ i (hi : i < 10),
        InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms []) i) s0 =
          .ok () s0 := by
      intro i hi
      have hM : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms []) i) = ABI.nonDupMarker :=
        (hS0.facts i (by omega)).marker
      exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩
    unfold Percolator.InsuranceModule.dispatch at hDisp
    rw [CheckedDispatch.bind_ok hParse] at hDisp
    dsimp only at hDisp
    have hIxPos : decide (UInt64.ofNat ix.size ≥ 1) = true := by
      rw [hIxSz]
      decide
    rw [CheckedDispatch.bind_ok (by simp [SolanaM.require, hIxPos, SolanaM.pure] :
      SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s0 = .ok () s0)] at hDisp
    have hLoad0 : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8) 0 s0 = .ok 2 s0 := by
      simpa [loadU8, rawLoadU8, u64_add_0] using congrArg (fun v => SvmStep.ok v s0) hIxByte
    rw [CheckedDispatch.bind_ok hLoad0] at hDisp
    simp only [show ((2 : UInt8) == 0) = false by decide,
      show ((2 : UInt8) == 1) = false by decide,
      show ((2 : UInt8) == 2) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at hDisp
    unfold handleWithdraw at hDisp
    rw [CheckedDispatch.bind_ok hPeek] at hDisp
    unfold handleWithdrawK at hDisp
    rw [CheckedDispatch.bind_ok hParse] at hDisp
    dsimp only at hDisp
    have hN10 : decide (UInt64.ofNat (txAccSpecs c ms []).length ≥ 10) = true := by
      rw [hLen10]
      decide
    rw [CheckedDispatch.bind_ok (by simp [SolanaM.require, hN10, SolanaM.pure] :
      SolanaM.require (UInt64.ofNat (txAccSpecs c ms []).length >= 10)
        Err.invalidInstructionData s0 = .ok () s0)] at hDisp
    rw [CheckedDispatch.bind_ok (hNC 0 (by decide)), CheckedDispatch.bind_ok (hNC 1 (by decide)),
      CheckedDispatch.bind_ok (hNC 2 (by decide)), CheckedDispatch.bind_ok (hNC 3 (by decide)),
      CheckedDispatch.bind_ok (hNC 4 (by decide)), CheckedDispatch.bind_ok (hNC 5 (by decide)),
      CheckedDispatch.bind_ok (hNC 6 (by decide)), CheckedDispatch.bind_ok (hNC 7 (by decide)),
      CheckedDispatch.bind_ok (hNC 8 (by decide))] at hDisp
    rw [CheckedDispatch.bind_ok (hND 0 (by decide)), CheckedDispatch.bind_ok (hND 1 (by decide)),
      CheckedDispatch.bind_ok (hND 2 (by decide)), CheckedDispatch.bind_ok (hND 3 (by decide)),
      CheckedDispatch.bind_ok (hND 4 (by decide)), CheckedDispatch.bind_ok (hND 5 (by decide)),
      CheckedDispatch.bind_ok (hND 6 (by decide)), CheckedDispatch.bind_ok (hND 7 (by decide)),
      CheckedDispatch.bind_ok (hND 8 (by decide)), CheckedDispatch.bind_ok (hND 9 (by decide))] at hDisp
    let idx : WithdrawPos → Fin ms.length := fun q => match q with
      | .pool => ⟨0, by omega⟩ | .receipt => ⟨1, by omega⟩ | .owner => ⟨2, by omega⟩
      | .dex => ⟨3, by omega⟩ | .mkt => ⟨4, by omega⟩ | .dest => ⟨5, by omega⟩
      | .mint => ⟨6, by omega⟩ | .vault => ⟨7, by omega⟩ | .token => ⟨8, by omega⟩
      | .core => ⟨9, by omega⟩
    have hCurEq : (⟨fun i => match i with
        | .pool => accPtr ACC_MEM_LO (txAccSpecs c ms []) 0
        | .receipt => accPtr ACC_MEM_LO (txAccSpecs c ms []) (0 + 1)
        | .owner => accPtr ACC_MEM_LO (txAccSpecs c ms []) (1 + 1)
        | .dex => accPtr ACC_MEM_LO (txAccSpecs c ms []) (2 + 1)
        | .mkt => accPtr ACC_MEM_LO (txAccSpecs c ms []) (3 + 1)
        | .dest => accPtr ACC_MEM_LO (txAccSpecs c ms []) (4 + 1)
        | .mint => accPtr ACC_MEM_LO (txAccSpecs c ms []) (5 + 1)
        | .vault => accPtr ACC_MEM_LO (txAccSpecs c ms []) (6 + 1)
        | .token => accPtr ACC_MEM_LO (txAccSpecs c ms []) (7 + 1)
        | .core => accPtr ACC_MEM_LO (txAccSpecs c ms []) (8 + 1),
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8, UInt64.ofNat ix.size⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8 + UInt64.ofNat ix.size⟩ :
        Query.Cursor WithdrawPos) = Query.slotCursor hS0.slots idx := by
      unfold Query.slotCursor
      congr 1
      funext q
      cases q
      all_goals rfl
    change (withdrawAction 0).run InsuranceModule.getClockSlot
      ⟨fun i => match i with
        | .pool => accPtr ACC_MEM_LO (txAccSpecs c ms []) 0
        | .receipt => accPtr ACC_MEM_LO (txAccSpecs c ms []) (0 + 1)
        | .owner => accPtr ACC_MEM_LO (txAccSpecs c ms []) (1 + 1)
        | .dex => accPtr ACC_MEM_LO (txAccSpecs c ms []) (2 + 1)
        | .mkt => accPtr ACC_MEM_LO (txAccSpecs c ms []) (3 + 1)
        | .dest => accPtr ACC_MEM_LO (txAccSpecs c ms []) (4 + 1)
        | .mint => accPtr ACC_MEM_LO (txAccSpecs c ms []) (5 + 1)
        | .vault => accPtr ACC_MEM_LO (txAccSpecs c ms []) (6 + 1)
        | .token => accPtr ACC_MEM_LO (txAccSpecs c ms []) (7 + 1)
        | .core => accPtr ACC_MEM_LO (txAccSpecs c ms []) (8 + 1),
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8, UInt64.ofNat ix.size⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms []) + 8 + UInt64.ofNat ix.size⟩ s0 = .ok () s' at hDisp
    rw [hCurEq] at hDisp
    have hClk := (fwd_clock_of InsuranceModule.getClockSlot) s0
      ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
      (by decide : STACK_MEM_HI.toNat % 8 = 0)
    have hTime : TxForward.TxExecState (fun _ => False) InsuranceModule.getClockSlot s0 c.slot _ :=
      hClk.1
    cases hEv : (withdrawAction 0).eval (Query.inputs c ms [] ix pid idx) c.slot with
    | error e =>
      obtain ⟨tErr, hErr⟩ := (withdrawAction 0).run_error (withdraw_bounded 0)
        (x := Query.inputs c ms [] ix pid idx) (p := Query.slotCursor hS0.slots idx)
        hS0.slots.ixSlice_len_toNat
        (Query.decodeSlots (t := s0) hS0.slots idx (fun q => hS0.nonDup _)
          (Query.Update.memStackOr_of_mem_eq rfl))
        hTime.run hEv
      rw [hErr] at hDisp
      cases hDisp
    | ok res =>
      obtain ⟨rd, plan, fs₁, fs₂⟩ := res
      subst hMs
      have hS10 : StrictInput.Prefix 10 c
          (Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas pool receipt owner dex mkt
            dest mint vault splTokenProgId core {}) [] ix pid := StrictInput.Prefix.ofLocal 10 hS0
      have hIdxEq : idx = withdrawIndex {} := by
        funext q
        cases q
        all_goals rfl
      rw [hIdxEq] at hEv
      have hKindPool : (poolOf c pool).kind = 0 := hKind0
      rw [← hKindPool] at hEv
      have hEn := ((withdraw_eval_ok_iff hS10 (rd, plan, fs₁, fs₂)).mp hEv).1
      exact List.not_mem_nil hEn.ownerSigned

theorem withdraw_rejects_invalid_call_nv : WithdrawRejectsInvalidCallNV := by
  have hS0 : LocalTxSetup cpiWithdrawFrontedChain cpiWdMs [] (withdrawIx 500) insPid :=
    cpiLiquidity_localSetup 10_000 2_000 20_000 10_000 cpiWdMs [] (withdrawIx 500) insPid
      (by decide) (by decide) (by decide)
  obtain ⟨e, s', hErr⟩ := wd_unsigned_linked_err_gen (ms := cpiWdMs)
    (cpi := coreLinkedCpi insPid insCoreProgKey) (linked := [pubkeyToBytes insCoreProgKey])
    rfl hS0 (by decide)
    (by
      rw [wd_pool_acct]
      decide +kernel)
    (by
      rw [wd_pool_acct]
      decide +kernel)
    (by
      rw [wd_pool_acct]
      decide +kernel)
  have hLinkedFail : insLinkedOk cpiWithdrawFrontedChain insPid insCoreProgKey cpiWdMs []
      (withdrawIx 500) (coreLinkedCpi insPid insCoreProgKey) = false ∧
      (runInsLinked cpiWithdrawFrontedChain insPid insCoreProgKey cpiWdMs []
        (withdrawIx 500) (coreLinkedCpi insPid insCoreProgKey)).accts = cpiWithdrawFrontedChain.accts := by
    refine ⟨?_, ?_⟩
    · unfold insLinkedOk LeanSVM.Verify.HandlerContract.Contract.succeeded
      rw [hErr]
    · unfold runInsLinked
      dsimp only
      rw [hErr]
  have hSignedOk : insLinkedOk cpiWithdrawFrontedChain insPid insCoreProgKey cpiWdMs
      [insOwnerKey] (withdrawIx 500) (coreLinkedCpi insPid insCoreProgKey) = true :=
    (instant_withdraw_cpi_settled
      (reg := wdReg) (d := 0) (fb := wdFb) (linked := [pubkeyToBytes insCoreProgKey])
      (caller := insPid) (stack := [])
      (StrictInput.Prefix.ofLocal 10 wd_setup_signed) (by decide)
      (by
        simp only [poolOf, wd_pool_acct]
        decide +kernel)
      wd_enabled
      (by
        rw [wd_livePay_val]
        decide)
      wd_funds wd_coreLedger wdReg_registered (List.mem_singleton_self _) (by decide)).2.1
  exact ⟨cpiWithdrawFrontedChain, insPid, insInstantPoolKey, insReceiptKey, insOwnerKey,
    insDexKey, insMktKey, insUserTokKey, insMintKey, insVaultKey, insCoreProgKey, 500,
    coreLinkedCpi insPid insCoreProgKey,
    hS0, wd_setup_signed, by decide, by decide, by decide, hLinkedFail.1, hLinkedFail.2,
    hSignedOk⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
