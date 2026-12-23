import Percolator.Core.Audit.Core
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Proofs.WithdrawNV
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndIns
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.InitPortfolio
import Percolator.Core.Proofs.DepositWorks
import Percolator.Core.Proofs.Pots
import Percolator.Core.Proofs.WindDown
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Core.Proofs.LiquidateDslNV
import Percolator.Core.Proofs.Ledger
import Percolator.Verify.RefineWindDown
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Core.Proofs.Core

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch`:
1. `VerifiedHandler` safety extractors (`startWindDown_safe`) for Op 14.
2. Direct refinement of `startWindDownHandler` to REAL `Percolator.Core.dispatch`.
3. Proofs of all `Percolator.Core.Audit` user promises and concrete existential (`∃`)
   non-vacuity witnesses (`audit_complete : Percolator.Core.Audit.AllPromises`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. `VerifiedHandler` Safety Extractors -/

theorem startWindDown_safe : startWindDownHandler.toUpdateEv.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

/-! ### 2. `startWindDownHandler` Refinement to REAL `Percolator.Core.dispatch` (Op 14) -/

/-- **Direct Refinement:** `startWindDownHandler.model` refines REAL compiled `Percolator.Core.dispatch`
    on any valid serialized Op 14 transaction (`LocalTxSetup`). -/
theorem startWindDown_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 1 ≤ ms.length)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 1 hLen)
    (startWindDownHandler.model x c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts :=
  windDown_refines S (Nat.lt_of_lt_of_le Nat.zero_lt_one hLen) hTag

/-! ### 3. Op 14 Promises (`StartWindDownPermissionless` & `StartWindDownRejectsFresh`) -/

private def trivPolicy : AgavePolicy :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

theorem startWindDownPermissionless_proved : StartWindDownPermissionless := by
  refine ⟨fun c pid ms sg ix hLen _ S hIx hOp =>
      startWindDown_handler_refines_dispatch S hLen ⟨hIx, hOp⟩, ?_⟩
  intro c pid mktKey ix a ms S hIx hOp ha hOwn hLam hSz hMag hAct hStale
  have hFund : Funded c ms := by
    intro i _
    rcases i with ⟨iv, hi⟩
    have hi0 : iv = 0 := by
      simp [ms, Impl.windDownMetas] at hi
      omega
    subst hi0
    have hk : ms[0].key = mktKey := rfl
    change (c.acctOrEmpty ms[0].key).lamports ≠ 0
    rw [hk, acctOrEmpty_of_lookup ha]
    exact hLam
  obtain ⟨t, a', hRun, _, hFound, hRead⟩ :=
    op14_startWindDown_constructive (P := trivPolicy) S hFund ⟨hIx, hOp⟩ ha hOwn hSz hMag hAct
      (Nat.lt_of_not_le hStale)
  have hRun' : Core.dispatch ACC_MEM_LO (serializeTx c ms [] ix pid) = .ok () t := hRun
  have hFound' : (commitTx c ms [] t).accts mktKey = some a' := hFound
  have hOk : coreOk c pid ms [] ix = true := by
    simp [coreOk, Contract.succeeded, hRun']
  have hExec : runCore c pid ms [] ix = commitTx c ms [] t := by
    simp [runCore, executeChainTxn, hRun']
  have hRef := startWindDown_handler_refines_dispatch S Nat.one_pos ⟨hIx, hOp⟩
  refine ⟨hOk, ⟨a', hExec ▸ hFound', hRead⟩, fun k hNe => ?_⟩
  have hRo : metaIsWritable ms k = false := by
    simp [ms, Impl.windDownMetas, metaIsWritable, hNe.symm]
  exact outcome_readOnly_unchanged hRef hRo

theorem startWindDownRejectsFresh_proved : StartWindDownRejectsFresh := by
  intro c pid mkt rest sg ix ms m S hIx hOp hBad
  have hRef := startWindDown_handler_refines_dispatch S (by simp [ms]) ⟨hIx, hOp⟩
  have hEnH : (startWindDownHandler.model
      (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs ev, startWindDownHandler.toUpdateEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot = .ok (fs, ev) :=
    Percolator.Verify.WindDown.updateEv_enabled startWindDown_safe (prefixIndex 1 (by simp [ms])) c.slot
  have hDis : ¬ (startWindDownHandler.model
      (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
    rw [hEnH]
    rintro ⟨fs, ev, hEval⟩
    obtain ⟨_, _, _, _, _, _, hAct, hStale, _, _⟩ := (Percolator.Verify.WindDown.allowed ..).mp hEval
    have hEq : (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))).acct 0 =
        c.acctOrEmpty mkt.key := rfl
    rw [hEq] at hAct hStale
    rcases hBad with hNe | hLe
    · exact hNe hAct
    · exact Nat.not_lt_of_ge hLe hStale
  exact Query.Update.outcome_rollback_of_disabled hDis hRef

/-! ### 5. Concrete Existential Non-Vacuity Witnesses (Kernel-Pure) -/

private abbrev witPid : Pubkey := Core.Abi.abiPid
private abbrev witMktKey : Pubkey := Core.Abi.abiMktKey
private abbrev witMktAcct : ChainAcct := Core.Abi.mkMarketAcct 0 0 0
private def witStaleChain : Chain := WitnessAuto.mkChain 1 [witMktAcct]
private def witFreshChain : Chain := WitnessAuto.mkChain 0 [witMktAcct]
private theorem witMkt_props :
    witMktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes witMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes witMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes witMktAcct.data).lastOracleSlot = 0 ∧
    (Market.readBytes witMktAcct.data).maxStaleness = 0 := by
  decide +kernel

theorem startWindDownPermissionlessNV_proved : StartWindDownPermissionlessNV := by
  obtain ⟨hSz, hMag, hAct, hLast, hMax⟩ := witMkt_props
  have hS : LocalTxSetup witStaleChain (Impl.windDownMetas witMktKey) [] ⟨#[IxOp.startWindDown]⟩ witPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ha : witStaleChain.accts witMktKey = some witMktAcct := rfl
  obtain ⟨hOk, ⟨a', hFound, hRead⟩, _⟩ := startWindDownPermissionless_proved.2
    witStaleChain witPid witMktKey ⟨#[IxOp.startWindDown]⟩ witMktAcct
    hS (by decide) rfl ha rfl (by decide) hSz hMag hAct
    (by
      unfold mktOracleFresh
      rw [hLast, hMax]
      decide)
  exact ⟨witStaleChain, witPid, witMktKey, ⟨#[IxOp.startWindDown]⟩, witMktAcct, a',
    hS, by decide, rfl, ha, hAct, hOk, hFound, by rw [hRead]⟩

theorem startWindDownRejectsFreshNV_proved : StartWindDownRejectsFreshNV := by
  obtain ⟨_, _, hAct, hLast, hMax⟩ := witMkt_props
  have hS : LocalTxSetup witFreshChain (Impl.windDownMetas witMktKey) [] ⟨#[IxOp.startWindDown]⟩ witPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ha : witFreshChain.accts witMktKey = some witMktAcct := rfl
  have hFresh : witFreshChain.slot.toNat ≤
      (Market.readBytes witMktAcct.data).lastOracleSlot.toNat +
      (Market.readBytes witMktAcct.data).maxStaleness.toNat := by
    rw [hLast, hMax]
    decide
  obtain ⟨hFail, hKeep⟩ := startWindDownRejectsFresh_proved
    witFreshChain witPid ⟨witMktKey, true⟩ [] [] ⟨#[IxOp.startWindDown]⟩
    hS (by decide) rfl (Or.inr (by simpa only [acctOrEmpty_of_lookup ha] using hFresh))
  exact ⟨witFreshChain, witPid, witMktKey, ⟨#[IxOp.startWindDown]⟩, witMktAcct,
    hS, by decide, rfl, ha, hAct, hFresh, hFail, hKeep⟩

/-! ### 6. Master Audit Proof -/

theorem audit_complete : Percolator.Core.Audit.AllPromises := by
  unfold Percolator.Core.Audit.AllPromises
  let ⟨p21, p21r, nv21, nv21r⟩ := bufferAndIns_complete
  let ⟨p0, p0r, p4, p4r, p2, p2r, p19, p19r,
       nv0, nv0r, nv4, nv4r, nv2, nv2r, nv19, nv19r⟩ := adminAndOracle_complete
  let ⟨p16, p16r, p13, p13r, p17, p17r,
       nv16, nv16r, nv13, nv13r, nv17, nv17r⟩ := windDown_complete
  let ⟨p10, p10r, p11, p11r, p23, p23r,
       nv10, nv10r, nv11, nv11r, nv23, nv23r⟩ := tradeAndLiq_complete
  let ⟨p12_0, p12_1, p12r, p12rh, p12k, nv12k, nv12_0, nv12_1, nv12r, nv12rh⟩ := liquidateDsl_complete
  exact ⟨startWindDownPermissionless_proved,
   startWindDownRejectsFresh_proved,
   withdrawCollateralBooksAndOwner_proved,
   withdrawCollateralIMAtCurrentMarks_proved,
   withdrawCollateralRejectsUnsigned_proved,
   depositPromises_proved, potsPromises_proved, potsExact_proved, p21, p21r,
   p0, p0r, initPortfolioPromises_proved, p4, p4r, p2, p2r, p19, p19r,
   p16, p16r, p13, p13r, p17, p17r,
   p10, p10r, p11, p11r, p23, p23r,
   p12_0, p12_1, p12r, p12rh, p12k,
   coreBucketVaultLedger_proved, pflMarginHeaderLedger_proved,
   startWindDownPermissionlessNV_proved,
   startWindDownRejectsFreshNV_proved,
   withdrawCollateralBooksAndOwnerNV_proved,
   withdrawCollateralIMAtCurrentMarksNV_proved,
   withdrawCollateralRejectsUnsignedNV_proved,
   depositPromisesNV_proved, potsPromisesNV_proved, potsExactNV_proved, nv21, nv21r,
   nv0, nv0r, initPortfolioPromisesNV_proved, nv4, nv4r, nv2, nv2r, nv19, nv19r,
   nv16, nv16r, nv13, nv13r, nv17, nv17r,
   nv10, nv10r, nv11, nv11r, nv23, nv23r,
   nv12k, nv12_0, nv12_1, nv12r, nv12rh,
   coreBucketVaultLedgerNV_proved, pflMarginHeaderLedgerNV_proved⟩

end Percolator.Core.Proofs
