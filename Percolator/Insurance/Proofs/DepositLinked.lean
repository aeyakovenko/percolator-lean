import Percolator.Insurance.Proofs.DepositFrame
import Percolator.Insurance.Proofs.DepositWorks
import Percolator.Insurance.Proofs.RealCoreStage

/-!
# Percolator.Insurance.Proofs.DepositLinked

Op 1 `Deposit` with the real Core program linked in: this program's accounts stay well typed. The same deposit runs
with Core answering directly, where that is known, and the two final states agree on this program's accounts.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.LinkedCpiAuto
open LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Deposit Percolator.Insurance.Audit
open Percolator.Insurance.CrossAudit
open DepositRun DepositStages DepositPayment DepositFrame DepositWorks

theorem writeWords_swap (h : VerifyCpiHandler) (l : List (List UInt8)) (p : Ptr) (s : SvmState) (fs : Contract.Words) :
    Contract.writeWords p (swapCpi h l s) fs = swapCpi h l (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    have h1 : (swapCpi h l s).writeU64 (p + f.1) f.2 = swapCpi h l (s.writeU64 (p + f.1) f.2) := swapCpi_writeU64 ..
    change Contract.writeWords p ((swapCpi h l s).writeU64 (p + f.1) f.2) rest = _
    rw [h1]
    exact ih _

theorem swap_back {h : VerifyCpiHandler} {l l' : List (List UInt8)} {s : SvmState} (h1 : s.cpiHandler = h)
    (h2 : s.linkedCalleeProgs = l) : swapCpi h l (swapCpi h l' s) = s := by
  subst h1
  subst h2
  exact (swapCpi_swapCpi ..).trans (swapCpi_self s)

theorem op1_linked_typed {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCorePid : core ≠ pid) (hCoreSpl : core ≠ splTokenProgId)
    (hCore22 : core ≠ splToken2022ProgId) (hCoreSys : core ≠ systemProgId)
    (hPidNz : pid ≠ Pubkey.zero) (hPidSpl : pid ≠ splTokenProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hTyped : InsOwnedTyped c pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOkL : insCpiOkL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core] = true) :
    InsOwnedTyped (runInsCpiL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core]) pid := by
  generalize hCpi : realCoreCpi pid core = cpi at hOkL ⊢
  generalize hProgs : [pubkeyToBytes core] = linked at hOkL ⊢
  have hStart : { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } =
    swapCpi cpi linked (serializeTxWithCpi c ms sg ix pid cpi) := rfl
  unfold insCpiOkL Contract.succeeded at hOkL
  unfold runInsCpiL
  rw [hStart] at hOkL ⊢
  cases hRun : dispatch ACC_MEM_LO (swapCpi cpi linked (serializeTxWithCpi c ms sg ix pid cpi)) with
  | err e s =>
    rw [hRun] at hOkL
    cases hOkL
  | ok _ post =>
  obtain ⟨w, hClock, W⟩ := clocked S.bounds pid cpi
  obtain ⟨N, a, b, mid, t, hIx17, hSat, hRead, hPrice, hMid, M, hCall, hMem, _⟩ :=
    ran_at (st := swapCpi cpi linked (serializeTxWithCpi c ms sg ix pid cpi)) (w := swapCpi cpi linked w) S.bounds rfl
      hIx hOp (sw_getClockSlot.ok cpi linked hClock) W.sp W.trace W.mem hRun
  have hP : InsPoolOff.size.toNat ≤ ((named N).acct pool).data.size := AccountSpec.Sat.minSize_le (hSat _ (.head _))
  have hR : InsRecOff.size.toNat ≤ ((named N).acct receipt).data.size :=
    AccountSpec.Sat.minSize_le (hSat _ (.tail _ (.head _)))
  obtain ⟨u, call, A⟩ := at_call M hP hR S hCall
  obtain ⟨m, hm⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words
  obtain ⟨m', hm'⟩ := writeWords_mem ((slots S.bounds pid).dataPtr 1) { w with mem := m }
    (deposit.fields₂ a c.slot b).words
  rw [writeWords_swap, writeWords_swap] at hMid
  have hHandler : u.cpiHandler = cpi := A.handler.trans (hMid ▸ rfl)
  have hLinked : u.linkedCalleeProgs = linked := A.linked.trans (hMid ▸ rfl)
  have hBack : swapCpi cpi linked (swapCpi cpi [] u) = u := swap_back hHandler hLinked
  have hStepL := A.ran
  unfold CpiStep at hStepL
  rw [← hBack] at hStepL
  obtain ⟨_, _, _, tD, hStepD, _⟩ := sysInvokeSignedC_linked_to_direct (sD := swapCpi cpi [] u) rfl rfl hStepL
  have hCallD := A.resume cpi [] tD hStepD
  have hMidD : swapCpi cpi [] mid = Contract.writeWords ((slots S.bounds pid).dataPtr 1)
      (Contract.writeWords ((slots S.bounds pid).dataPtr 0) w (deposit.fields₁ a c.slot b).words)
      (deposit.fields₂ a c.slot b).words := by
    rw [hMid, hm, hm']
    exact swap_back W.handler W.linked
  rw [hMidD] at hCallD
  obtain ⟨postD, hRunD, hMemD⟩ := dispatch_of_call hIx hOp N hIx17 hSat hRead hPrice hClock hCallD
  subst hCpi
  have hTypedD := ins_owned_typed_genesis.2.2 c pid ms sg ix (realCoreCpi pid core) S hLive hPidNz
    (fun _ _ => real_core_no_forge_pid pid core hCoreSpl hCore22 hCoreSys hPidSpl hPidSys)
    (fun _ h0 => absurd (hOp.symm.trans h0) (by decide)) hTyped
  unfold runInsCpi executeChainTxnWithCpi at hTypedD
  simp only [hRunD] at hTypedD
  subst hProgs
  have hOpA := A.op
  have hTypedL := linked_cpi_preserves_insOwnedTyped hCorePid hCoreSpl hCore22 hCoreSys hPidSpl hPidSys S hTyped
    (uD := swapCpi (realCoreCpi pid core) [] u) (inv := call.inv u) rfl rfl rfl hStepL hStepD
    (fun i x h1 h2 => (A.mem x (by
      have := (S.slots.slot_info (S.nonDup i)).1
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega)).trans (header_same M hP hR S i h1 h2)) A.clean A.inSlots A.len (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := DepositMeaning.read_ok hRead
      dsimp only at hOpA
      unfold poolDepositOp at hOpA
      split at hOpA
      · exact Or.inl hOpA
      · exact Or.inr (Or.inr (Or.inl hOpA))) (commitTx_eq_of_mem_eq _ _ _ hMemD ▸ hTypedD)
  change InsOwnedTyped (commitTx c ms sg post) pid
  rw [commitTx_eq_of_mem_eq _ _ _ hMem]
  exact hTypedL

end Percolator.Insurance.Proofs
