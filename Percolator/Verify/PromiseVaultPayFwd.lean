import LeanSVM.Verify.QueryCpiUpdate
import LeanSVM.Verify.HandlerCertified
import LeanSVM.Verify.HandlerCpiForwarded
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.CpiFunding
import LeanSVM.Verify.CalleeOrdered
import LeanSVM.Verify.CalleePacket
import Percolator.Verify.TypedCertifiedPercolatorVault
import Percolator.Verify.TypedVaultCpiForward
import Percolator.Verify.PromiseCoreDebitFwd
import Percolator.Verify.PromiseCoreFlatWithdrawFwd
import Percolator.Verify.PromiseInsBufWithdrawFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd

/-!
Unified `Query.CpiUpdate2` verification for `PercolatorVault` Op 3 (`WithdrawVault`, `#200`, `#203`,
`#230`, `#232`):

1. `withdrawVault_bounded` & `withdrawVault_safe`: SIMD-0460 fixed-account read/write bounds and
   local target safety for `withdrawAction`.
2. `withdrawVault_zero_verified` / `withdrawVault_zero_checked`: partial zero-payout local
   refinement via `CpiUpdate2.verify_local`.
3. `withdrawVault_cpi_writeback` & `withdrawVault_cpi_validates`: positive-payout partial
   withdrawal verification via `CpiUpdate2.verify_cpi`, `CpiWriteback.of_forwarded_words2_spl`,
   `PromiseCoreDebitFwd.collat_invoke`, `PromiseCoreDebitFwd.collat_linked_paid_exact`, and
   `collat_post_pfl_exit_gate`, discharging every `after_req` and `after_ok` obligation strictly
   from pre-state `VaultCoreLedger` facts for both idle and open portfolios (with zero `Admitted`,
   `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises).
4. `withdrawVault_cpi_settled` & `withdrawVault_cpi_checked`: full 7-effect settlement (vault &
   receipt debits, Core DEX `totalCapital`/`vaultBalance` & `vaultPfl.capital` debits, DEX-vault
   SPL debit, owner-tied recipient SPL credit in `UInt64` and `Nat`, `LedgerFunds`, third-party
   `Contract.Protects`) and pinned-ELF transfer under `CheckedArtifact`.
5. `delayed_settlement_of_ledger`: end-to-end composition of Op 5 (`RequestWithdrawVault`),
   cooldown wait, and matured Op 3 (`WithdrawVault`) settlement directly from pre-state ledger facts.
-/
set_option autoImplicit false
namespace Percolator.Verify.PromiseVaultPayFwd

open LeanSVM LeanSVM.Verify MathSpecs TxForward TxCommitFrame
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.Query LeanSVM.Verify.HandlerCpiWriteback LeanSVM.Verify.HandlerCpiForwarded
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitAuto
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.OpContractAuto
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok CheckedCursorRuntimeObligations)
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCallerTransport
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM.Compiler LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Verify.CertifiedProgramAuto
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels Percolator.Core.VaultOps
open Percolator.Verify.TypedCertifiedPercolatorVault
open Percolator.Verify.TypedInsCpiForward (withdrawEntries)
open Percolator.Verify.TypedVaultCpiForward (transfer)
open Percolator.Verify.PromiseInsBufWithdrawFwd (proRata stage stage_forward Registered)
open Percolator.Verify.PromiseCoreDebitFwd (coreCollatContract coreSplScope collat_invoke
  collat_linked_paid_exact collatStaged collatStaged_mem_other collatStaged_mem_pfl collatStaged_mem_dex)
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit

private theorem memStackOr_eq {s1 s2 : SvmState} {W : Ptr → Prop} {z : Ptr}
    (fr : MemStackOr s1 s2 W) (hLo : ACC_MEM_LO.toNat ≤ z.toNat) (hW : ¬ W z) : s2.mem z = s1.mem z := by
  have hsh : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact fr z fun h => Or.elim h (fun hst => by omega) hW

private theorem writeWords_frame {base : Ptr} {sz : Nat} {fs : Contract.Words}
    {t : SvmState} (hHi : base.toNat + sz < 2 ^ 64) (hFit : ∀ w ∈ fs, w.1.toNat + 8 ≤ sz) :
    (Contract.writeWords base t fs).stackSp = t.stackSp ∧
    MemStackOr t (Contract.writeWords base t fs)
      (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) := by
  induction fs generalizing t with
  | nil => exact ⟨rfl, MemStackOr.refl _ _⟩
  | cons hd tl ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hHd : hd.1.toNat + 8 ≤ sz := hFit hd List.mem_cons_self
    have hAdd : (base + hd.1).toNat = base.toNat + hd.1.toNat := u64_add_toNat_noWrap (by omega)
    have hStep : MemStackOr t (t.writeU64 (base + hd.1) hd.2)
        (fun z => base.toNat ≤ z.toNat ∧ z.toNat < base.toNat + sz) :=
      (fwd_storeU64 base hd.1 hd.2 t (by omega)).mem.weaken fun pt hpt => by
        have hp1 := hpt.1
        have hp2 := hpt.2
        exact ⟨by omega, by omega⟩
    obtain ⟨hSp, hTail⟩ := ih (t := t.writeU64 (base + hd.1) hd.2) fun w hw => hFit w (List.mem_cons_of_mem _ hw)
    exact ⟨hSp, hStep.trans_same hTail⟩

section WithdrawVaultContract

/-- Every read executed by `WithdrawVault`'s fixed-account query (`withdrawQuery`) stays inside
    the serialized account data, including on every rejection branch (SIMD-0460), while dynamic
    trailing-market scans in `withdrawClock` are separately guarded by runtime `dataLen` checks. -/
theorem withdrawVault_bounded (n : UInt64) : (withdrawAction n).Bounded := by
  intro y _
  svm_query_bounds [withdrawAction, withdrawQuery, pvCheckTokenProg]

/-- Every successful `WithdrawVault` local update writes distinct, writable, program-owned,
    in-bounds vault and receipt accounts. -/
theorem withdrawVault_safe (n : UInt64) : (withdrawAction n).Safe := by
  intro y slot v res fs₁ fs₂ h
  obtain ⟨_, hRead, _, hF1, hF2⟩ := (Query.CpiUpdate2.eval_ok ..).mp h
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, wrV, wrR, _, ne, _, ⟨ownV, szV, _⟩, _, _, _, ownR, szR, _⟩ := hRead
  have ne' : y.key .vault ≠ y.key .receipt :=
    fun heq => Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans ne)
  have vSize : PvOff.size.toNat ≤ (y.acct .vault).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szV.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have rSize : PvRecOff.size.toNat ≤ (y.acct .receipt).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szR.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  refine ⟨ne', wrV, of_decide_eq_true ownV, ?_, wrR, of_decide_eq_true ownR, ?_⟩
  · intro g hg
    rw [← hF1] at hg
    refine Nat.le_trans ?_ vSize
    revert g
    simp [withdrawAction, withdrawVaultWrites, Writes.put, Writes.nil]
    decide
  · intro g hg
    rw [← hF2] at hg
    refine Nat.le_trans ?_ rSize
    revert g
    simp [withdrawAction, withdrawReceiptWrites, Writes.put, Writes.nil]
    decide

def withdrawVaultIndex {ms : List TxAccMeta} (hLen : 11 ≤ ms.length) : WithdrawPos → Fin ms.length
  | .vault => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .destTok => ⟨3, by omega⟩
  | .dex => ⟨4, by omega⟩
  | .vaultPfl => ⟨5, by omega⟩
  | .vaultAuthPda => ⟨6, by omega⟩
  | .mint => ⟨7, by omega⟩
  | .dexVault => ⟨8, by omega⟩
  | .tokProg => ⟨9, by omega⟩
  | .percProg => ⟨10, by omega⟩

private abbrev vEntry {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix n c wm sg ix progId) (sp : UInt64) : SvmState :=
  { S.slots.sPre with stackSp := sp }

private theorem withdrawVault_required {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : Prefix n c wm sg ix progId) (hn : 11 ≤ n)
    (hLen : 11 ≤ wm.length) (pos : WithdrawPos) :
    S.slots.nonDup (withdrawVaultIndex hLen pos) = true := by
  apply S.full
  cases pos
  all_goals
    simp only [withdrawVaultIndex]
    omega

private theorem withdrawVault_route_mem {n : Nat} {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (S : Prefix n c wm sg ix progId) (hn : 11 ≤ n)
    (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) {st : SvmState}
    (hMem : st.mem = (vEntry S sp).mem) :
    PercolatorVault.dispatch ACC_MEM_LO st =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st := by
  have hv0 : ValidSerializedInput (vEntry S sp) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    Contract.stack_input sp S.slots.validInput
  have hv : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := vEntry S sp) hMem hv0
  have h11 : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hLenEq : UInt64.ofNat S.slots.specs.length = UInt64.ofNat wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
  have hCode : CheckedDispatch.OpcodeInput 3 ACC_MEM_LO st := by
    obtain ⟨n0, a0, slice, pidPtr, hP, hL, hB⟩ := StrictInput.opcode S.bounds tag (by decide) progId sp
    have hInj := SvmStep.ok.inj (hv0.parseIxOnly_valid.symm.trans hP)
    exact ⟨n0, a0, slice, pidPtr, hInj.1 ▸ hv.parseIxOnly_valid, hL,
      (show st.readU8 slice.ptr = (vEntry S sp).readU8 slice.ptr from congrFun hMem slice.ptr).trans hB⟩
  have count : decide (UInt64.ofNat S.slots.specs.length ≥ 11) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr
    (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h11))
  have nc (j : Nat) (hj : j < 10) : AccountView.nextCursor (S.slots.slotPtr j) st = .ok (S.slots.slotPtr (j + 1)) st :=
    hv.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h11)
  have nd (j : Nat) (hj : j < 11) : PercolatorVault.requireNonDup (S.slots.slotPtr j) st = .ok () st :=
    hv.requireNonDup_at (k := j) (Nat.lt_of_lt_of_le hj h11)
      (S.slots.hNonDup ⟨j, Nat.lt_of_lt_of_le hj hLen⟩
        (S.full ⟨j, Nat.lt_of_lt_of_le hj hLen⟩ (Nat.lt_of_lt_of_le hj hn)))
      PErr.aliasedAccounts
  refine Eq.trans (show _ = handleWithdrawVault ACC_MEM_LO st from dispatch_eq_of_opcode hCode) ?_
  unfold handleWithdrawVault
  refine (bind_ok hv.parseIxOnly_valid).trans ?_
  dsimp only
  refine (bind_ok (require_succeeds _ _ _ count)).trans ?_
  iterate 10 refine (bind_ok (nc _ (by decide))).trans ?_
  iterate 11 refine (bind_ok (nd _ (by decide))).trans ?_
  rw [hLenEq]
  apply congrArg (fun cur => (withdrawAction (UInt64.ofNat wm.length)).run
    (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10)) cur st)
  congr 1
  funext pos
  cases pos
  all_goals rfl

/-- Routing opcode-3 `PercolatorVault.dispatch` directly into `(withdrawAction n).run (withdrawClock ...)`. -/
theorem withdrawVault_route {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3) (sp : UInt64) :
    PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp) =
      (withdrawAction (UInt64.ofNat wm.length)).run
        (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) (vEntry S sp) :=
  withdrawVault_route_mem S (Nat.le_refl 11) hLen tag sp rfl

/-- Post-CPI `pvRequireExitGate` discharge from exact post-call `vaultPfl` word readbacks
    (`capital = freeCap - pay`, `totalLockedMm = lockedMm`, `totalIm = preIm`) and pre-state bounds. -/
theorem pvRequireExitGate_of_post_pfl {pflData payout freeCap lockedMm preIm : UInt64} {post : SvmState}
    (hCap : post.readU64 (pflData + PflOff.capital) = freeCap - payout)
    (hLk : post.readU64 (pflData + PflOff.totalLockedMm) = lockedMm)
    (hIm : post.readU64 (pflData + PflOff.totalIm) = preIm)
    (hFit : freeCap.toNat + lockedMm.toNat < 2 ^ 64)
    (hLe : payout ≤ freeCap)
    (hGate : preIm = 0 ∨ preIm ≤ (freeCap - payout + lockedMm) / 5) :
    pvRequireExitGate pflData payout post = .ok () post := by
  unfold pvRequireExitGate
  have hpay : payout.toNat ≤ freeCap.toNat := UInt64.le_iff_toNat_le.mp hLe
  have hFit' : (freeCap - payout).toNat + lockedMm.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    omega
  have hcond : (payout == 0 || preIm == 0 || preIm <= (freeCap - payout + lockedMm) / 5) = true := by
    cases hGate with
    | inl h0 =>
      exact (Bool.or_eq_true _ _).mpr (Or.inl ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr h0))))
    | inr h1 => exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true h1))
  iterate 3 refine (bind_ok_iff ..).mpr ⟨_, post, rfl, ?_⟩
  rw [hCap, hLk, hIm]
  refine (bind_ok_iff ..).mpr ⟨_, post, (checkedAdd64_ok_iff ..).mpr ⟨hFit', rfl, MathAuto.toNat_add_eq hFit', rfl⟩, ?_⟩
  exact require_succeeds _ _ _ hcond

/-- Post-CPI `pvRequireExitGate` discharge directly from `coreCollatContract` post-state readbacks
    on `vaultPfl`, bridging `PromiseCoreDebitFwd.coreCollatContract_apply_effects` into
    `pvRequireExitGate_of_post_pfl`. -/
theorem collat_post_pfl_exit_gate
    {dex pfl mint vault dst : Pubkey} {db : HandlerContract.AccountDb} {amt : UInt64}
    {pflData : Ptr} {post : SvmState}
    (hSzDex : (db dex).data.size = Dex.size.toNat)
    (hSzPfl : (db pfl).data.size = PflOff.size.toNat)
    (hSzV : (db vault).data.size = 165) (hSzDst : (db dst).data.size = 165)
    (hDP : dex ≠ pfl) (hVD : vault ≠ dst) (hV0 : vault ≠ dex) (hV1 : vault ≠ pfl)
    (hD0 : dst ≠ dex) (hD1 : dst ≠ pfl)
    (hRead : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      post.readU64 (pflData + off) =
        byteArrayReadU64 ((coreCollatContract dex pfl mint vault dst db amt).apply db pfl).data
          off.toNat)
    (hFit : (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat).toNat +
      (byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat).toNat < 2 ^ 64)
    (hLe : amt ≤ byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat)
    (hGate : byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat = 0 ∨
      byteArrayReadU64 (db pfl).data PortfolioHeader.totalImOff.toNat ≤
        (byteArrayReadU64 (db pfl).data PortfolioHeader.capitalOff.toNat - amt +
          byteArrayReadU64 (db pfl).data PortfolioHeader.totalLockedMmOff.toNat) / 5) :
    pvRequireExitGate pflData amt post = .ok () post := by
  obtain ⟨_, _, hCapEff, hLkEff, hImEff, _, _, _⟩ :=
    PromiseCoreDebitFwd.coreCollatContract_apply_effects hSzDex hSzPfl hSzV hSzDst hDP hVD hV0 hV1 hD0 hD1
  refine pvRequireExitGate_of_post_pfl ?_ ?_ ?_ hFit hLe hGate
  · exact (hRead PflOff.capital (by decide)).trans hCapEff
  · exact (hRead PflOff.totalLockedMm (by decide)).trans hLkEff
  · exact (hRead PflOff.totalIm (by decide)).trans hImEff

/-- Validated partial zero-payout `WithdrawVault` (`CpiUpdate2.verify_local`): covers any partial
    burn (`newRecSh ≠ 0`) whose capped payout is zero (`payout = 0`), skipping both receipt closure
    and Core CPI while passing the read-only exit gate. Takes a `TxExecState` witness (`time`) that
    `withdrawClock` succeeds at `c.slot` touching only stack memory. -/
theorem withdrawVault_zero_verified {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    {sp : UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot).Validates (fun _ _ => False)
      ⟨progId, wm, sg⟩ c (PercolatorVault.dispatch ACC_MEM_LO (vEntry S sp)) := by
  let act := withdrawAction (UInt64.ofNat wm.length)
  let args := Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)
  refine act.verify_local (withdrawVault_safe _) (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen)
    (withdrawVault_required S (Nat.le_refl 11) hLen) sp c.slot time (withdrawVault_route S hLen tag sp) ?_
  intro v res fs₁ fs₂ ok
  obtain ⟨hNe0, hPay0⟩ := partialZero v res fs₁ fs₂ ok
  obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp ok
  obtain ⟨_, _, _, hFit₁, _, _, hFit₂⟩ := withdrawVault_safe (UInt64.ofNat wm.length) args c.slot v res fs₁ fs₂ ok
  have hCapFit : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64 := by
    dsimp only [act, withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
    obtain ⟨_, _, _, _, _, _, _, _, hAdd, _⟩ := hComp
    by_cases hLt : v.freeCap.toNat + v.lockedMm.toNat < 2 ^ 64
    · exact hLt
    · simp [Query.Scalar.add, hLt] at hAdd
  have hFacts5 := S.facts 5 (by omega) (by decide)
  have hHv := S.slots.validInput
  have hLenS : 11 ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLen
  have hDL (j : Nat) (hj : j < 11) :
      (S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (S.slots.acct ⟨j, by omega⟩).data.size := by
    have hdl := (S.slots.slot_info (S.full ⟨j, by omega⟩ hj)).2.2.2.2.2.2.1
    rw [hdl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem (by omega)))
  have hB5 := slot_bounds hHv (show 5 < S.slots.specs.length by omega)
    (S.slots.hNonDup ⟨5, by omega⟩ (S.full ⟨5, by omega⟩ (by simp)))
  have hSep (j : Nat) (hj : j < 5) :
      (S.slots.dataPtr j).toNat + (S.slots.acct ⟨j, by omega⟩).data.size ≤ (S.slots.slotPtr 5).toNat := by
    have hBj := slot_bounds hHv (show j < S.slots.specs.length by omega)
      (S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ (show j < 11 by omega)))
    have hMono := accOffsetNat_mono (accs := S.slots.specs) (show j + 1 ≤ 5 by omega) (by omega)
    rw [accOffsetNat_succ (show j < S.slots.specs.length by omega)] at hMono
    have hPj := hHv.accPtr_toNat (k := j) (by omega)
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    have hdlj := hDL j (by omega)
    have hB1 := hBj.1.2
    have hB2 := hBj.2
    simp only [TxSlotBundle.dataPtr, AccountView.dataPtr, TxSlotBundle.slotPtr, ABI.accDataOffset] at hdlj ⊢
    have hDj : (accPtr ACC_MEM_LO S.slots.specs j + 88).toNat = (accPtr ACC_MEM_LO S.slots.specs j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    omega
  have hSep05 := hSep 0 (by decide)
  have hSep15 := hSep 1 (by decide)
  have hB5lo : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr 5).toNat := by
    have hP5 := hHv.accPtr_toNat (k := 5) (by omega)
    simp only [TxSlotBundle.slotPtr]
    omega
  have hB5hi : (S.slots.slotPtr 5).toNat + (88 + (S.slots.acct ⟨5, by omega⟩).data.size) < 2 ^ 64 := by
    have hdl5 := hDL 5 (by decide)
    have hhi := hB5.1.2
    simp only [TxSlotBundle.slotPtr] at hdl5 ⊢
    omega
  let mid := act.midState S.slots (withdrawVaultIndex hLen) w fs₁ fs₂
  have fr1 := (writeWords_frame (base := S.slots.dataPtr 0)
    (sz := (S.slots.acct ⟨0, by omega⟩).data.size) (t := w) (by omega) hFit₁).2
  have fr2 := (writeWords_frame (base := S.slots.dataPtr 1)
    (sz := (S.slots.acct ⟨1, by omega⟩).data.size)
    (t := Contract.writeWords (S.slots.dataPtr 0) w fs₁) (by omega) hFit₂).2
  have hD5 : (S.slots.dataPtr 5).toNat = (S.slots.slotPtr 5).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have midMem5 (z : Ptr) (hz : (S.slots.dataPtr 5).toNat ≤ z.toNat) :
      mid.mem z = S.slots.sPre.mem z :=
    (memStackOr_eq fr2 (by omega) (by omega)).trans
      ((memStackOr_eq fr1 (by omega) (by omega)).trans (memStackOr_eq time.mem (by omega) id))
  dsimp only [act] at hRead
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, szF, _, hReadEq⟩ := hRead
  have hPflSz : PflOff.size.toNat ≤ (S.slots.acct ⟨5, by omega⟩).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szF.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have h5Hi : (S.slots.dataPtr 5).toNat + PflOff.size.toNat < 2 ^ 64 := by omega
  have hPflWord (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
      mid.readU64 (S.slots.dataPtr 5 + off) =
        byteArrayReadU64 (S.slots.acct ⟨5, by omega⟩).data off.toNat := by
    have ha : (S.slots.dataPtr 5 + off).toNat = (S.slots.dataPtr 5).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_mem_agree (by omega) fun z hz => midMem5 z (Nat.le_trans (by omega) hz.1)).trans
      (hFacts5.readU64 off (Nat.le_trans ho hPflSz))
  have hCapEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.capital) = v.freeCap := by
    cases hReadEq
    exact hPflWord PflOff.capital (by decide)
  have hLkEq : mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm) = v.lockedMm := by
    cases hReadEq
    exact hPflWord PflOff.totalLockedMm (by decide)
  refine ⟨mid, ?_, rfl⟩
  dsimp only [act, withdrawAction, withdrawAfter]
  rw [beq_false_of_ne hNe0, hPay0]
  simp only [Bool.false_eq_true, show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte]
  unfold pvRequireExitGate
  iterate 3 refine (bind_ok (fwd_loadU64 _ _ _).run).trans ?_
  change (checkedAdd64 (mid.readU64 (S.slots.dataPtr 5 + PflOff.capital))
      (mid.readU64 (S.slots.dataPtr 5 + PflOff.totalLockedMm)) >>= _) mid = .ok () mid
  rw [hCapEq, hLkEq]
  exact (bind_ok (fwd_checkedAdd64 _ _ _ hCapFit).run).trans (require_succeeds _ _ _ rfl)

/-- All outcomes of a partial zero-payout `WithdrawVault` refine `(withdrawAction n).localModel`,
    given a `TxExecState` witness (`time`) that `withdrawClock` succeeds at `c.slot` on the stack. -/
theorem withdrawVault_zero_refines {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    {w : SvmState}
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S STACK_MEM_HI) c.slot w)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0) :
    ((withdrawAction (UInt64.ofNat wm.length)).localModel
      (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot).Outcome (fun _ _ => False)
      ⟨progId, wm, sg⟩ c
      (Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c progId PercolatorVault.dispatch wm sg ix).accts :=
  Contract.refines (prog := PercolatorVault.dispatch) (ix := ix)
    (withdrawVault_zero_verified S hLen tag time partialZero)

/-- At the actual entry stack the pinned `percolator_vault.so` binary realizes
    `(withdrawAction n).localModel` whenever `withdrawAction.eval` forces a partial zero-payout burn,
    given `TxExecState` witnesses (`time`, `timeHi`) that `withdrawClock` succeeds at `c.slot` on the stack. -/
theorem withdrawVault_zero_checked {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (S : Prefix 11 c wm sg ix progId) (hLen : 11 ≤ wm.length) (tag : byteArrayRead ix 0 = 3)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} {w wHi : SvmState} (ptr : inp.ptr = ACC_MEM_LO)
    (time : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S sp) c.slot w)
    (timeHi : TxExecState (fun _ => False)
      (withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10))
      (vEntry S STACK_MEM_HI) c.slot wHi)
    (partialZero : ∀ v res fs₁ fs₂,
      (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂) →
      res.newRecSh ≠ 0 ∧ res.payout = 0)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (serializeTxSp c wm sg ix progId sp)) :
    Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot)
      (fun _ _ => False) ⟨progId, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) ∧
      Contract.machineAccounts c ⟨progId, wm, sg⟩ z =
        (executeChainTxn c progId PercolatorVault.dispatch wm sg ix).accts := by
  have checked : Contract.CheckedResult art inp
      ((withdrawAction (UInt64.ofNat wm.length)).localModel
        (Query.inputs c wm sg ix progId (withdrawVaultIndex hLen)) c.slot)
      (fun _ _ => False) ⟨progId, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact withdrawVault_zero_verified S hLen tag time partialZero
  exact ⟨checked, fun _ halt => checked.agrees (withdrawVault_zero_refines S hLen tag timeHi partialZero) halt⟩

end WithdrawVaultContract

section WithdrawVaultCpi

/-- PDA signing relation for the 2-level vault withdrawal CPI chain (`PercolatorVault -> Core -> SPL`). -/
def vaultWithdrawPda (pid core auth dexVault : Pubkey) : Pubkey → Pubkey → Prop :=
  fun prog signer => (prog = pid ∧ signer = auth) ∨ (prog = core ∧ signer = dexVault)

/-- Account metas forwarded by `PercolatorVault` Op 3 to `Core.dispatch` (`Op 7`), including
    optional readonly trailing markets for open portfolios. -/
def coreCollatMetas (dex pfl auth dest mint dexVault token : Pubkey) (trail : List Pubkey) :
    List TxAccMeta :=
  [⟨dex, true⟩, ⟨pfl, true⟩, ⟨auth, false⟩, ⟨dest, true⟩, ⟨mint, false⟩, ⟨dexVault, true⟩,
   ⟨token, false⟩] ++ trail.map (⟨·, false⟩)

/-- Core CPI scope invoked by `PercolatorVault` with `auth` (`vaultAuthPda`) signed via PDA seeds. -/
def coreCollatScope (core dex pfl auth dest mint dexVault token : Pubkey) (trail : List Pubkey) :
    Scope :=
  ⟨core, coreCollatMetas dex pfl auth dest mint dexVault token trail, [auth]⟩

/-- Caller-to-callee CPI forwarding route for `PercolatorVault` Op 3 (`7 + m` forwarded accounts
    from `11 + m` non-duplicate caller prefix slots). -/
def vaultRoute (m : Nat) (j : Fin (7 + m)) : Fin (11 + m) × UInt8 × UInt8 :=
  if h : j.val < 7 then
    match j.val with
    | 0 => (⟨4, by omega⟩, 1, 0)
    | 1 => (⟨5, by omega⟩, 1, 0)
    | 2 => (⟨6, by omega⟩, 0, 1)
    | 3 => (⟨3, by omega⟩, 1, 0)
    | 4 => (⟨7, by omega⟩, 0, 0)
    | 5 => (⟨8, by omega⟩, 1, 0)
    | _ => (⟨9, by omega⟩, 0, 0)
  else
    (⟨11 + (j.val - 7), by omega⟩, 0, 0)

private theorem vaultRoute_lt7_cases (j : Nat) (h : j < 7) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega

private theorem vaultRoute_inj (m : Nat) : Function.Injective fun j : Fin (7 + m) => (vaultRoute m j).1 := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold vaultRoute at hv
  by_cases ha : a.val < 7
  · by_cases hb : b.val < 7
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases a.val ha with h0 | h0 | h0 | h0 | h0 | h0 | h0
      all_goals rcases vaultRoute_lt7_cases b.val hb with h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals simp only [h0, h1] at hv
      all_goals first | exact Fin.ext (by omega) | cases hv
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases a.val ha with h0 | h0 | h0 | h0 | h0 | h0 | h0
      all_goals simp only [h0] at hv
      all_goals omega
  · by_cases hb : b.val < 7
    · simp only [ha, hb, ↓reduceDIte] at hv
      rcases vaultRoute_lt7_cases b.val hb with h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals simp only [h1] at hv
      all_goals omega
    · simp only [ha, hb, ↓reduceDIte] at hv
      exact Fin.ext (by omega)

/-- Exact pro-rata capped payout computed by `PercolatorVault` Op 3 (`WithdrawVault`) from pre-state
    chain accounts (matching `withdrawComputeSpec` for both instant and delayed vaults). -/
def vaultWithdrawPayout (c : Chain) (vault receipt pfl : Pubkey) (ix : ByteArray) : UInt64 :=
  let burnSh := ixReq ix
  let totSh := (vaultOf c vault).totalShares
  let delay := (vaultOf c vault).delay
  let curSh := (recOf c receipt).shares
  let pendSh := (recOf c receipt).pending
  let exitCap := (recOf c receipt).exitCap
  let cap := (pflOf c pfl).capital + (pflOf c pfl).totalLockedMm
  let live := proRata burnSh cap totSh
  let needCap := pvNeedCap delay curSh burnSh pendSh
  let usedCap := proRata (if needCap != 0 then burnSh else 0) exitCap (if needCap != 0 then pendSh else 1)
  if delay > 0 then (if live ≤ usedCap then live else usedCap) else live

/-- Trailing market keys for the `m` readonly market accounts at caller slots `11 .. 11 + m - 1`. -/
def vaultTrailKeys {wm : List TxAccMeta} {m : Nat} (hLenM : 11 + m ≤ wm.length) : List Pubkey :=
  List.ofFn fun k : Fin m => (wm[11 + k.val]'(by omega)).key

/-- Local vault + receipt share-burn contract for `WithdrawVault`. -/
def vaultWithdrawLocal (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Contract :=
  (withdrawAction (UInt64.ofNat wm.length)).localModel
    (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot

/-- Full two-level withdrawal contract (`local vault/receipt burn` followed by `Core Op 7 -> SPL Token`). -/
def vaultWithdrawFull (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) {m : Nat} (hLenM : 11 + m ≤ wm.length) (pay : UInt64) : Contract :=
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let loc := vaultWithdrawLocal c wm sg ix pid hLen
  let midDb := loc.apply c.acctOrEmpty
  .seq loc (.invoke (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
    (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key midDb pay))

/-- Extract an `(11 + m)`-slot `TxSlotBundle` from `StrictInput.Prefix (11 + m)`. -/
def bundleM {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) :
    TxSlotBundle c wm sg ix pid (11 + m) :=
  ⟨S.bounds, hLenM, fun _ => true, fun k _ =>
    of_decide_eq_true (S.full ⟨k.val, Nat.lt_of_lt_of_le k.isLt hLenM⟩ k.isLt)⟩

/-- Core Op 7 (`checkAllLegsFreshLoop`) freshness predicate on the marshalled callee state for `pfl`,
    covering both idle portfolios (`collatFresh_of_idle`) and open portfolios with fresh trailing markets. -/
def CollatFreshFor (c : Chain) (pfl : Pubkey) : Prop :=
  ∀ (cs : SvmState) (vs : List SerializedAccSpec),
    ValidSerializedInput cs ACC_MEM_LO vs 9 →
    (hLen : 7 ≤ vs.length) →
    (∀ j (hj : j < 7), (vs[j]'(Nat.lt_of_lt_of_le hj hLen)).isDup = false) →
    AccountImage cs (accPtr ACC_MEM_LO vs 1) (c.acctOrEmpty pfl) →
    ∀ st : SvmState, MemStackOr cs st (fun _ => False) →
      st.readU64 (st.stackSp + FreshCtx.progIdOff) = afterAccsPtr ACC_MEM_LO vs + 8 + 9 →
      st.readU64 (st.stackSp + FreshCtx.mktArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.nArrOff) = 0 →
      st.readU64 (st.stackSp + FreshCtx.trailStartOff) =
        (if UInt64.ofNat (vs.length - 7) > 0 then accPtr ACC_MEM_LO vs 7 else 0) →
      st.readU64 (st.stackSp + FreshCtx.trailCntOff) = UInt64.ofNat (vs.length - 7) →
      checkAllLegsFreshLoop (dataPtr (accPtr ACC_MEM_LO vs 1)) st.stackSp cs.slot 0 true st = .ok () st

/-- Idle portfolios (all 8 leg `active` bytes equal to `0` on chain) satisfy `CollatFreshFor`
    unconditionally, without any oracle or trailing-market premise. -/
theorem collatFresh_of_idle {c : Chain} {pfl : Pubkey}
    (hSz : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat)
    (hIdle : ∀ j : UInt64, j.toNat < 8 →
      byteArrayRead (c.acctOrEmpty pfl).data (PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat = 0) :
    CollatFreshFor c pfl := by
  intro cs vs hVal hLen hNd hImg st hFrame _ _ _ _ _
  have hReg := record hVal (Nat.lt_of_lt_of_le (by decide : 1 < 7) hLen) (hNd 1 (by decide))
    (UInt64.le_of_eq (hImg.length hSz).symm)
  refine PromiseCoreFlatWithdrawFwd.freshLoop_idle _ _ _ 0 st fun j _ hj8 => ?_
  have hLegOff : (PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat + 1 ≤ PflOff.size.toNat := by
    have hF := (by decide : ∀ k : Fin 8,
      (PflOff.headerSize + UInt64.ofNat k.val * PflOff.legStride + LegOff.active).toNat + 1 ≤ PflOff.size.toNat)
      ⟨j.toNat, hj8⟩
    simpa only [UInt64.ofNat_toNat] using hF
  have hEqPtr : legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) j + Leg.activeOff =
      dataPtr (accPtr ACC_MEM_LO vs 1) + (PflOff.headerSize + j * PflOff.legStride + LegOff.active) := by
    simp only [legPtrAt, slotAddr, PortfolioHeader.size, Leg.size, Leg.activeOff, PflOff.headerSize,
      PflOff.legStride, LegOff.active, u64_add_assoc]
  have hF := hReg.field (off := PflOff.headerSize + j * PflOff.legStride + LegOff.active) (n := 1) hLegOff
  have hStackLo : STACK_MEM_HI.toNat ≤ (dataPtr (accPtr ACC_MEM_LO vs 1) +
      (PflOff.headerSize + j * PflOff.legStride + LegOff.active)).toNat := hF.span.1
  change st.readU8 (legPtrAt (dataPtr (accPtr ACC_MEM_LO vs 1)) j + Leg.activeOff) = 0
  rw [hEqPtr]
  have hMem : st.mem (dataPtr (accPtr ACC_MEM_LO vs 1) +
      (PflOff.headerSize + j * PflOff.legStride + LegOff.active)) =
      cs.mem (dataPtr (accPtr ACC_MEM_LO vs 1) +
      (PflOff.headerSize + j * PflOff.legStride + LegOff.active)) :=
    hFrame _ fun bad => bad.elim (Nat.not_lt_of_ge hStackLo) False.elim
  have hCs : cs.readU8 (dataPtr (accPtr ACC_MEM_LO vs 1) +
      (PflOff.headerSize + j * PflOff.legStride + LegOff.active)) =
      byteArrayRead (c.acctOrEmpty pfl).data
        (PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat :=
    (rb_u8_of_mem (hImg.data hSz) hLegOff).symm
  exact (show st.readU8 _ = cs.readU8 _ from hMem).trans (hCs.trans (hIdle j hj8))

/-- Pre-state ledger, PDA, and classic SPL preconditions for `PercolatorVault` Op 3 (`WithdrawVault`),
    discharging all Core Op 7 and SPL Token CPI obligations directly from `Chain` accounts. -/
structure VaultCoreLedger {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (stack : List Pubkey) (linked : List (List UInt8)) (pay : UInt64) : Prop where
  noReentry : (wm[10]'(by omega)).key ∉ stack
  directToken : ¬ linked.contains (pubkeyToBytes splTokenProgId)
  tokenProg : (wm[9]'(by omega)).key = splTokenProgId
  wrDest : metaIsWritable wm (wm[3]'(by omega)).key = true
  wrDex : metaIsWritable wm (wm[4]'(by omega)).key = true
  wrPfl : metaIsWritable wm (wm[5]'(by omega)).key = true
  wrDexVault : metaIsWritable wm (wm[8]'(by omega)).key = true
  authMax : (c.acctOrEmpty (wm[6]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  tokenMax : (c.acctOrEmpty (wm[9]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  trailMax : ∀ k : Fin m, (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat
  authPda : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (wm[0]'(by omega)).key
      (byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat))
      (pubkeyToBytes pid) = pubkeyToBytes (wm[6]'(by omega)).key
  authCurve : ConcreteIsOffCurvePda (wm[6]'(by omega)).key
  dexOwner : (c.acctOrEmpty (wm[4]'(by omega)).key).owner = (wm[10]'(by omega)).key
  dexNonExec : (c.acctOrEmpty (wm[4]'(by omega)).key).executable = false
  dexSize : (c.acctOrEmpty (wm[4]'(by omega)).key).data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).quoteMint = (wm[7]'(by omega)).key
  dexVault : (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultPda = (wm[8]'(by omega)).key
  dexTotalCap : pay ≤ (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).totalCapital
  dexBalance : pay ≤ (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultBalance
  pflNonExec : (c.acctOrEmpty (wm[5]'(by omega)).key).executable = false
  pflDex : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).dex = (wm[4]'(by omega)).key
  pflOwner : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).owner = (wm[6]'(by omega)).key
  pflCapital : pay ≤ (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital
  pflExitGate : (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm = 0 ∨
    (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm ≤
      ((PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).capital - pay +
        (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalLockedMm) / 5
  destOwner : (c.acctOrEmpty (wm[3]'(by omega)).key).splOwner = (wm[2]'(by omega)).key
  transfer : SplTransferFacts (c.acctOrEmpty (wm[8]'(by omega)).key) (c.acctOrEmpty (wm[7]'(by omega)).key)
      (c.acctOrEmpty (wm[3]'(by omega)).key) (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      pay (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).decimals
  vaultPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (wm[4]'(by omega)).key
      (Dex.readBytes (c.acctOrEmpty (wm[4]'(by omega)).key).data).vaultBump)
      (pubkeyToBytes (wm[10]'(by omega)).key) = pubkeyToBytes (wm[8]'(by omega)).key
  vaultCurve : ConcreteIsOffCurvePda (wm[8]'(by omega)).key
  mktCountEq : m = (if (PortfolioHeader.readBytes (c.acctOrEmpty (wm[5]'(by omega)).key).data).totalIm == 0
      then UInt64.ofNat wm.length - 11 else (UInt64.ofNat wm.length - 12) >>> 1).toNat
  mktLimit : m ≤ 8
  collatFresh : CollatFreshFor c (wm[5]'(by omega)).key

/-- Pre-state execution witness for `withdrawClock` on the linked-CPI entry state, capturing that
    the clock + fresh-NAV + spot-alignment scan succeeds using only stack memory and preserves
    CPI configuration (`CfgEq`, `txDataAllocated = 0`, `StackRoom wClk 1273`). -/
structure VaultClockWitness {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid)
    (runtime : VerifyCpiHandler) (linked : List (List UInt8)) (sp : UInt64) where
  wClk : SvmState
  exec : TxExecState (fun _ => False)
    (fun s => withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5)
      (S.slots.slotPtr 10) (swapCpi runtime linked s))
    (vEntry S sp) c.slot wClk
  room : StackRoom wClk 1273
  cfg : CfgEq (swapCpi runtime linked (vEntry S sp)) wClk
  alloc : wClk.txDataAllocated = 0

section VerifyCpiCore

variable {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {m : Nat} {reg : ProgramRegistry} {d : Nat} {fb : VerifyCpiFullHandler} {linked : List (List UInt8)}
  {caller : Pubkey} {stack : List Pubkey}

private theorem prefix_key_ne {n : Nat} (S : Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    {i j : Nat} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (wm[i]'(Nat.lt_of_lt_of_le hi hn)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hn)).key :=
  S.slots.key_ne (i := ⟨i, Nat.lt_of_lt_of_le hi hn⟩) (j := ⟨j, Nat.lt_of_lt_of_le hj hn⟩)
    (fun h => hne (congrArg Fin.val h)) (S.full _ hi) (S.full _ hj)

private theorem canonical_key_ne_of_prefix {n : Nat} (S : Prefix n c wm sg ix pid) (hn : n ≤ wm.length)
    {q : Nat} (hq : q < wm.length)
    (hndQ : ((txAccSpecs c wm sg)[q]'(txAccSpecs_length c wm sg ▸ hq)).isDup = false)
    {j : Nat} (hj : j < n) (hne : q ≠ j) :
    (wm[q]'hq).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hn)).key := by
  let b : TxSlotBundle c wm sg ix pid wm.length :=
    ⟨S.bounds, Nat.le_refl _, fun i => (i.val == q) || decide (i.val < n), fun i hi => by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      rcases hi with rfl | hLt
      · exact hndQ
      · exact of_decide_eq_true (S.full i hLt)⟩
  exact b.key_ne (i := ⟨q, hq⟩) (j := ⟨j, Nat.lt_of_lt_of_le hj hn⟩)
    (fun h => hne (congrArg Fin.val h)) (by simp [b]) (by simp [b, hj])

private theorem localModel_apply_other (hLen : 11 ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {k : Pubkey} (neV : k ≠ (wm[0]'(by omega)).key) (neR : k ≠ (wm[1]'(by omega)).key) :
    (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
  rw [hEv]
  change (Contract.words (wm[1]'(by omega)).key fs₂).apply
    ((Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty) k = c.acctOrEmpty k
  rw [words_apply_other _ _ _ _ neR, words_apply_other _ _ _ _ neV]

private theorem eval_query_facts {hLen : 11 ≤ wm.length} (S : Prefix (11 + m) c wm sg ix pid)
    (_hLenM : 11 + m ≤ wm.length) {v : WithdrawRead} {res : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .ok (v, res, fs₁, fs₂)) :
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    let core := (wm[10]'(by omega)).key
    (c.acctOrEmpty vault).owner = pid ∧ (c.acctOrEmpty vault).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat ∧
    (recOf c receipt).owner = owner ∧
    (c.acctOrEmpty pfl).owner = core ∧ (c.acctOrEmpty pfl).data.size = PflOff.size.toNat ∧
    (pflOf c pfl).magic = MAGIC_PORTFOLIO ∧
    (pflOf c pfl).capital.toNat + (pflOf c pfl).totalLockedMm.toNat < 2 ^ 64 ∧
    v.bump = byteArrayRead (c.acctOrEmpty vault).data PvOff.pdaBump.toNat ∧
    v.preIm = (pflOf c pfl).totalIm ∧
    v.freeCap = (pflOf c pfl).capital ∧ v.lockedMm = (pflOf c pfl).totalLockedMm ∧
    res.payout = vaultWithdrawPayout c vault receipt pfl ix ∧
    res.newTotSh = (vaultOf c vault).totalShares - ixReq ix ∧
    res.newRecSh = (recOf c receipt).shares - ixReq ix ∧
    res.newVaultPend = (vaultOf c vault).totalPending -
      (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
    res.newRecPend = (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
    res.newCum = pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares (recOf c receipt).pending c.slot
      (recOf c receipt).lastAccrual := by
  obtain ⟨_, hRead, hComp, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg] at hRead
  obtain ⟨_, _, _, _, _, _, ⟨ownV, szV, _⟩, _, _, _, ownR, szR, _, _, ownRec, _, ownP, szP, magP, hV⟩ := hRead
  have hSzEq {j : Nat} (hj : j < wm.length) {sz : UInt64}
      (h : UInt64.ofNat (c.acctOrEmpty (wm[j]'hj).key).data.size = sz) :
      (c.acctOrEmpty (wm[j]'hj).key).data.size = sz.toNat := by
    have hLt : (c.acctOrEmpty (wm[j]'hj).key).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 wm[j] (List.getElem_mem hj))
    have h1 := congrArg UInt64.toNat h
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at h1
  have hSubEq : ∀ a b r, (Query.Scalar.sub a b).eval = .ok r → r = a - b := by
    intro a b r hs
    dsimp only [Query.Scalar.sub] at hs
    split at hs
    · cases hs
      rfl
    · cases hs
  have hAddEq : ∀ a b r, (Query.Scalar.add a b).eval = .ok r → r = a + b ∧ a.toNat + b.toNat < 2 ^ 64 := by
    intro a b r ha
    dsimp only [Query.Scalar.add] at ha
    split at ha
    · rename_i hLt
      cases ha
      exact ⟨rfl, hLt⟩
    · cases ha
  have hMulEq : ∀ a b d r, (Query.Scalar.mulDiv a b d).eval = .ok r → r = proRata a b d := by
    intro a b d r hm
    dsimp only [Query.Scalar.mulDiv] at hm
    split at hm
    · cases hm
      rfl
    · cases hm
  dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec] at hComp
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit] at hComp
  obtain ⟨_, _, _, _, _, hSub, _, _, hAdd, _, hLive, _, _, _, _, hCap, hEq⟩ := hComp
  obtain ⟨rfl, hCapFit⟩ := hAddEq _ _ _ hAdd
  have hSubR := hSubEq _ _ _ hSub
  have hLiveR := hMulEq _ _ _ _ hLive
  have hCapR := hMulEq _ _ _ _ hCap
  subst hSubR hLiveR hCapR
  cases hV
  refine ⟨of_decide_eq_true ownV, hSzEq (by omega) szV, of_decide_eq_true ownR, hSzEq (by omega) szR,
    of_decide_eq_true ownRec, of_decide_eq_true ownP, hSzEq (by omega) szP, magP, hCapFit,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [← hEq]
    rfl

private def vaultLocalWrites (vSlot rSlot : AccountView) (q : Ptr) : Prop :=
  inSpan (dataPtr vSlot) PvOff.size q ∨ inSpan (dataPtr rSlot) PvRecOff.size q

private theorem trail_metaIsWritable_false (keys : List Pubkey) (k : Pubkey) :
    metaIsWritable (keys.map (⟨·, false⟩)) k = false := by
  induction keys with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, metaIsWritable, List.any_cons, Bool.and_false, Bool.false_or]
    exact ih

private theorem coreCollat_metaWr_iff (dex pfl auth dest mint dexV tok : Pubkey) (trail : List Pubkey)
    (k : Pubkey) :
    metaIsWritable (coreCollatMetas dex pfl auth dest mint dexV tok trail) k = true ↔
      k = dex ∨ k = pfl ∨ k = dest ∨ k = dexV := by
  have hT := trail_metaIsWritable_false trail k
  simp only [metaIsWritable] at hT
  simp only [coreCollatMetas, metaIsWritable, List.any_append, List.any_cons, List.any_nil,
    hT, Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private theorem grants_and_body_enabled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (ledger : VaultCoreLedger S hLenM stack linked pay) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let cScope := coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM)
    let pda := vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key
    let midDb := (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty
    (⟨pid, wm, sg⟩ : Scope).grants cScope pda ∧
    (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key midDb pay).Enabled pda cScope midDb := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨v, res, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
    (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
    (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :
      (wm[i]'(Nat.lt_of_lt_of_le hi hLenM)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    prefix_key_ne S hLenM hi hj hne
  have hMidOther (j : Nat) (hj : j < 11 + m) (h0 : j ≠ 0) (h1 : j ≠ 1) :
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key =
        c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    localModel_apply_other hLen en (hKn j 0 hj (by omega) h0) (hKn j 1 hj (by omega) h1)
  have hMetaWr := coreCollat_metaWr_iff (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[6]'(by omega)).key
    (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[9]'(by omega)).key
    (vaultTrailKeys hLenM)
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
  · rcases (hMetaWr k).mp hk with rfl | rfl | rfl | rfl
    · exact ledger.wrDex
    · exact ledger.wrPfl
    · exact ledger.wrDest
    · exact ledger.wrDexVault
  · simp only [coreCollatScope, List.mem_singleton] at hk
    exact Or.inr (Or.inl ⟨rfl, hk⟩)
  · have hMidDex := hMidOther 4 (by omega) (by decide) (by decide)
    have hMidPfl := hMidOther 5 (by omega) (by decide) (by decide)
    have hMidV := hMidOther 8 (by omega) (by decide) (by decide)
    have hMidDst := hMidOther 3 (by omega) (by decide) (by decide)
    exact PromiseCoreDebitFwd.coreCollatContract_enabled_of_spl
      (pid := pid) (core := (wm[10]'(by omega)).key) (auth := (wm[6]'(by omega)).key) rfl
      ((hMetaWr _).mpr (.inl rfl)) ((hMetaWr _).mpr (.inr (.inl rfl)))
      ((hMetaWr _).mpr (.inr (.inr (.inr rfl)))) ((hMetaWr _).mpr (.inr (.inr (.inl rfl))))
      (hMidDex.symm ▸ ledger.dexOwner) (hMidPfl.symm ▸ hQ.2.2.2.2.2.1)
      (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
      (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
      (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
      (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
      (hMidV.symm ▸ ledger.transfer.srcOwner) (hMidDst.symm ▸ ledger.transfer.dstOwner)
      (hMidV.symm ▸ ledger.transfer.srcSize ▸ by decide)
      (hMidDst.symm ▸ ledger.transfer.dstSize ▸ by decide)
      (hMidV.symm ▸ UInt64.le_iff_toNat_le.mpr ledger.transfer.debit)
      (hMidDst.symm ▸ ledger.transfer.credit)

private theorem bind_same_first {α β : Type} (m₁ m₂ : SolanaM α) (f : α → SolanaM β) (s₁ s₂ : SvmState)
    (h : m₁ s₁ = m₂ s₂) : (m₁ >>= f) s₁ = (m₂ >>= f) s₂ := by
  change (match m₁ s₁ with | .ok a s => f a s | .err e s => .err e s) =
    (match m₂ s₂ with | .ok a s => f a s | .err e s => .err e s)
  rw [h]

private theorem withdrawVault_route_linked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) (sp : UInt64)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let clk : SolanaM UInt64 := fun s =>
      withdrawClock (UInt64.ofNat wm.length) (S.slots.slotPtr 0) (S.slots.slotPtr 5) (S.slots.slotPtr 10)
        (swapCpi runtime linked s)
    PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp)) =
      (withdrawAction (UInt64.ofNat wm.length)).run clk
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) (vEntry S sp) := by
  dsimp only
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let s0 := vEntry S sp
  let st := swapCpi runtime linked s0
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  obtain ⟨hLen9, hRead, _, _, _⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hFull := withdrawVault_required S (by omega) hLen
  have hDec0 := Query.decodeSlots S.slots (l := 9) (withdrawVaultIndex hLen) hFull (t := s0) (fun _ _ => rfl) hLen9
  have hDecSt := Query.decodeSlots S.slots (l := 9) (withdrawVaultIndex hLen) hFull (t := st) (fun _ _ => rfl) hLen9
  have hEnough : decide ((Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len ≥ 9) = true := by
    apply decide_eq_true
    apply UInt64.le_iff_toNat_le.mpr
    have hIxEq : (Query.slotCursor S.slots (withdrawVaultIndex hLen)).ix.len.toNat = ix.size :=
      S.slots.ixSlice_len_toNat
    rw [hIxEq]
    exact hLen9
  have hQ0 : (withdrawAction (UInt64.ofNat wm.length)).read.run
      (Query.slotCursor S.slots (withdrawVaultIndex hLen)) s0 = .ok rd s0 := by
    change withdrawQuery.run (Query.slotCursor S.slots (withdrawVaultIndex hLen)) s0 = .ok rd s0
    rw [withdrawQuery.valid hDec0 (withdrawVault_bounded (UInt64.ofNat wm.length) _ hLen9)]
    change Query.result s0 ((withdrawAction (UInt64.ofNat wm.length)).read.eval _) = _
    rw [hRead]
    rfl
  have hQSt : (withdrawAction (UInt64.ofNat wm.length)).read.run
      (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st = .ok rd st := by
    change withdrawQuery.run (Query.slotCursor S.slots (withdrawVaultIndex hLen)) st = .ok rd st
    rw [withdrawQuery.valid hDecSt (withdrawVault_bounded (UInt64.ofNat wm.length) _ hLen9)]
    change Query.result st ((withdrawAction (UInt64.ofNat wm.length)).read.eval _) = _
    rw [hRead]
    rfl
  refine (withdrawVault_route_mem (n := 11 + m) S (by omega) hLen tag sp (st := st) rfl).trans ?_
  unfold Query.CpiUpdate2.run
  rw [bind_ok (require_succeeds _ _ _ hEnough), bind_ok (require_succeeds _ _ _ hEnough),
    bind_ok hQSt, bind_ok hQ0]
  exact bind_same_first _ _ _ _ _ rfl

private def vaultTrailViews (S : Prefix (11 + m) c wm sg ix pid) : List AccountView :=
  List.ofFn fun k : Fin m => S.slots.slotPtr (11 + k.val)

private theorem routeViews_eq_vault (S : Prefix (11 + m) c wm sg ix pid) :
    routeViews S (vaultRoute m) =
      [S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6, S.slots.slotPtr 3,
       S.slots.slotPtr 7, S.slots.slotPtr 8, S.slots.slotPtr 9] ++ vaultTrailViews S := by
  apply List.ext_getElem
  · simp only [routeViews, vaultTrailViews, List.length_ofFn, List.length_append, List.length_cons, List.length_nil]
  · intro i h1 h2
    simp only [routeViews, List.getElem_ofFn, vaultRoute]
    by_cases h7 : i < 7
    · rw [dite_eq_left h7, List.getElem_append_left (show i < [_, _, _, _, _, _, _].length by
        simp only [List.length_cons, List.length_nil]
        omega)]
      rcases vaultRoute_lt7_cases i h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    · rw [dite_eq_right h7, List.getElem_append_right (show [_, _, _, _, _, _, _].length ≤ i by
        simp only [List.length_cons, List.length_nil]
        omega)]
      simp only [vaultTrailViews, List.getElem_ofFn, List.length_cons, List.length_nil]

private theorem routeEntries_eq_vault (S : Prefix (11 + m) c wm sg ix pid) :
    routeEntries S (vaultRoute m) =
      withdrawEntries (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 3)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) ++
      (vaultTrailViews S).map (fun v => (v, (0 : UInt8), (0 : UInt8))) := by
  apply List.ext_getElem
  · simp only [routeEntries, withdrawEntries, vaultTrailViews, List.length_ofFn, List.length_append,
      List.length_cons, List.length_nil, List.length_map]
  · intro i h1 h2
    simp only [routeEntries, List.getElem_ofFn, vaultRoute]
    by_cases h7 : i < 7
    · rw [dite_eq_left h7, List.getElem_append_left (show i < (withdrawEntries ..).length by
        simp only [withdrawEntries, List.length_cons, List.length_nil]
        omega)]
      rcases vaultRoute_lt7_cases i h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    · rw [dite_eq_right h7, List.getElem_append_right (show (withdrawEntries ..).length ≤ i by
        simp only [withdrawEntries, List.length_cons, List.length_nil]
        omega)]
      simp only [List.getElem_map, vaultTrailViews, List.getElem_ofFn, withdrawEntries,
        List.length_cons, List.length_nil]

/-- Staged-CPI context right before `cpiVaultTransfer7`, shared by `vault_core_inputs`,
    `vault_after_run`, and `withdrawVault_cpi_writeback` for both idle (`m = 0`) and open (`m > 0`) portfolios. -/
private structure VaultStagedCtx (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (sp : UInt64) (v : SvmState) : Prop where
  vRoom : StackRoom v 1209
  frameSV : MemStackOr (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) v
    (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  cfgSV : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) v
  validSt : ValidSerializedInput (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
    ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size)
  hLenS : 11 + m ≤ S.slots.specs.length
  ndM : ∀ j (hj : j < 11 + m), (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false
  vReg : Region ACC_MEM_LO S.slots.specs 0 (S.slots.dataPtr 0) PvOff.size
  rReg : Region ACC_MEM_LO S.slots.specs 1 (S.slots.dataPtr 1) PvRecOff.size
  headers : ∀ j, j < 11 + m →
    inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
      (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1))
  txInv : TxInv c wm sg ix pid (linkedCore reg (d + 1) fb (caller :: stack) linked) linked v
  distinct : (List.map (accKey v) (routeViews S (vaultRoute m))).Nodup
  slots : ∀ e ∈ routeEntries S (vaultRoute m), AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0)

private abbrev vaultCallLayout (S : Prefix (11 + m) c wm sg ix pid) (sp : UInt64) : CpiBufLayout :=
  TypedVaultCpiForward.layout (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
    (S.slots.slotPtr 3) (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
    (sp - 1208) (vaultTrailViews S)

private theorem vaultCallIdx (S : Prefix (11 + m) c wm sg ix pid) :
    ∀ z ∈ routeViews S (vaultRoute m), ∃ j : Fin (7 + m), S.slots.slotPtr (vaultRoute m j).1.val = z :=
  fun _ hz => List.mem_ofFn.mp hz

private theorem VaultStagedCtx.callHdrs {S : Prefix (11 + m) c wm sg ix pid} {hLenM : 11 + m ≤ wm.length}
    {sp : UInt64} {v : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v) :
    ∀ z ∈ routeViews S (vaultRoute m), inAccMem z 88 := fun z hz =>
  let ⟨j, eq⟩ := vaultCallIdx S z hz
  eq ▸ (ctx.headers _ (vaultRoute m j).1.isLt).1

private theorem VaultStagedCtx.geometry {S : Prefix (11 + m) c wm sg ix pid} {hLenM : 11 + m ≤ wm.length}
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m))) :
    CpiSlotsGeom
      (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr (routeViews S (vaultRoute m)))
      (routeViews S (vaultRoute m)) :=
  serialized_geometry ctx.validSt (v := v) (views := routeViews S (vaultRoute m))
    (fun z hz => let ⟨j, eq⟩ := vaultCallIdx S z hz
      ⟨_, Nat.lt_of_lt_of_le (vaultRoute m j).1.isLt ctx.hLenS, ctx.ndM _ (vaultRoute m j).1.isLt, eq.symm⟩)
    (fun z hz => by
      obtain ⟨j, rfl⟩ := vaultCallIdx S z hz
      exact (HdrEq.of_avoids ctx.frameSV (ctx.headers _ (vaultRoute m j).1.isLt).1
        (ctx.headers _ (vaultRoute m j).1.isLt).2).dataLen)
    ctx.distinct wire.infosEnd

private theorem vault_cpi_preamble
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (hPflSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m))) :
    let inv := (vaultCallLayout S v.stackSp).call.inv u
    let resList := expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr (routeViews S (vaultRoute m))
    resolveCpiInfos u.mem inv = some resList ∧
    (resList.map (cpiInfoKey u.mem)).Nodup ∧
    memReadPubkey u.mem inv.progKeyPtr = (wm[10]'(by omega)).key ∧
    resList.length = 7 + m ∧
    resList.length ≤ 255 ∧
    isIndirectReentrancy inv (caller :: stack) (wm[10]'(by omega)).key = false ∧
    (∀ info ∈ inv.infos, info.dataLen = memReadU64 u.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  let bM := bundleM S hLenM
  let st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)
  have hMap : (routeEntries S (vaultRoute m)).map Prod.fst = routeViews S (vaultRoute m) := by
    simp [routeEntries, routeViews, List.map_ofFn, Function.comp_def]
  obtain ⟨res, nd⟩ := CpiSlotEffect.ordered wire ctx.vRoom.2 ctx.callHdrs hMap ctx.distinct
  have hp := ctx.headers 10 (by omega)
  have hKeyInv : memReadPubkey u.mem ((vaultCallLayout S v.stackSp).call.inv u).progKeyPtr =
      (wm[10]'(by omega)).key :=
    ((wire.programKey_inAccMem hp.1 ctx.vRoom.2).trans
      (HdrEq.of_avoids ctx.frameSV hp.1 hp.2).key).trans (AccountImage.of_input bM (st := st) rfl ⟨10, by omega⟩ rfl).1
  have hInfoLen : (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr
      (routeViews S (vaultRoute m))).length = 7 + m := by
    have hl : ∀ (base : Ptr) (vs : List AccountView), (expectedCpiInfosList v base vs).length = vs.length := by
      intro base vs
      induction vs generalizing base with
      | nil => rfl
      | cons _ _ ih => simp [expectedCpiInfosList, ih]
    rw [hl]
    simp [routeViews]
  have hCount : (expectedCpiInfosList v (vaultCallLayout S v.stackSp).call.infosPtr
      (routeViews S (vaultRoute m))).length ≤ 255 := by
    have := ledger.mktLimit
    omega
  have hStackOk : isIndirectReentrancy ((vaultCallLayout S v.stackSp).call.inv u) (caller :: stack)
      (wm[10]'(by omega)).key = false := by
    change ((caller :: stack).contains (wm[10]'(by omega)).key && (wm[10]'(by omega)).key != caller) = false
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    by_cases eq : (wm[10]'(by omega)).key = caller
    · exact .inr eq
    · have hNoRe := ledger.noReentry
      exact .inl (by simp [eq, hNoRe])
  have hSizes := info_sizes wire ctx.vRoom.2 ctx.callHdrs (by
    intro z hz
    obtain ⟨j, rfl⟩ := vaultCallIdx S z hz
    obtain ⟨hdr, clean⟩ := ctx.headers _ (vaultRoute m j).1.isLt
    rw [(HdrEq.of_avoids ctx.frameSV hdr clean).dataLen]
    have img := (AccountImage.of_input bM (st := st) rfl (vaultRoute m j).1 rfl).2
    apply UInt64.le_iff_toNat_le.mpr
    rw [show S.slots.slotPtr (vaultRoute m j).1.val = bM.slotPtr (vaultRoute m j).1.val from rfl, img.size]
    unfold vaultRoute
    by_cases h7 : j.val < 7
    · simp only [h7, ↓reduceDIte]
      rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
      all_goals simp only [h]
      · exact ledger.dexSize.symm ▸ by decide
      · exact hPflSz.symm ▸ by decide
      · exact ledger.authMax
      · exact ledger.transfer.dstSize.symm ▸ by decide
      · exact ledger.transfer.mintSize.symm ▸ by decide
      · exact ledger.transfer.srcSize.symm ▸ by decide
      · exact ledger.tokenMax
    · simp only [h7, ↓reduceDIte]
      exact ledger.trailMax ⟨j.val - 7, by omega⟩)
  exact ⟨res, nd, hKeyInv, hInfoLen, hCount, hStackOk, hSizes⟩

private theorem vault_core_forwarded
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) inner linked' ret = some cs)
    (j : Fin (7 + m)) :
    let e := vaultRoute m j
    let bM := bundleM S hLenM
    let st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)
    Forwarded st u cs (S.slots.slotPtr e.1.val)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) j.val)
      e.2.1 e.2.2 ∧
    accKey st (S.slots.slotPtr e.1.val) = bM.key e.1 ∧
    AccountImage st (S.slots.slotPtr e.1.val) (bM.acct e.1) := by
  obtain ⟨hdr, clean⟩ := ctx.headers (vaultRoute m j).1.val (vaultRoute m j).1.isLt
  have hMap : (routeEntries S (vaultRoute m)).map Prod.fst = routeViews S (vaultRoute m) := by
    simp [routeEntries, routeViews, List.map_ofFn, Function.comp_def]
  exact ⟨Forwarded.of_ordered wire ctx.vRoom.2 priv hMap ctx.callHdrs ctx.distinct hRun
    (Forwarded.route_entry (fun r : Fin (11 + m) => S.slots.slotPtr r.val) (vaultRoute m) rfl j)
    (HdrEq.of_avoids ctx.frameSV hdr clean) ctx.slots,
    AccountImage.of_input (bundleM S hLenM)
      (st := swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))
      rfl (vaultRoute m j).1 rfl⟩

private theorem vault_core_image
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v u cs : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true)
    {inner : VerifyCpiHandler} {linked' : List (List UInt8)}
    {ret : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    (hRun : marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) inner linked' ret = some cs)
    (j : Fin (7 + m)) (ne0 : (vaultRoute m j).1.val ≠ 0) (ne1 : (vaultRoute m j).1.val ≠ 1)
    {len : UInt64} (sz : ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat) :
    AccountImage cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) j.val)
      ((bundleM S hLenM).acct (vaultRoute m j).1) := by
  obtain ⟨f, _, img⟩ := vault_core_forwarded S hLenM ctx wire priv hRun j
  let idx := (vaultRoute m j).1
  have regJ := record ctx.validSt (Nat.lt_of_lt_of_le idx.isLt ctx.hLenS) (ctx.ndM idx.val idx.isLt)
    (UInt64.le_of_eq (img.length sz).symm)
  have clean : Avoids (S.slots.dataPtr idx.val) len (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    Avoids.spans₂ (regJ.disjoint ctx.vReg ctx.validSt ne0) (regJ.disjoint ctx.rReg ctx.validSt ne1)
  have hBefore : AccMemUnchanged
      (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) u
      (S.slots.dataPtr idx.val) len := fun ptr within =>
    (ctx.frameSV.accMemUnchanged regJ.span clean ptr within).trans
      (wire.above ptr (Nat.le_trans ctx.vRoom.2 (Nat.le_trans regJ.span.1 within.1))).symm
  exact f.image img sz ⟨Nat.le_trans (by decide) regJ.span.1, regJ.span.2⟩ hBefore

private theorem vaultRoute_idx (m : Nat) :
    vaultRoute m ⟨0, by omega⟩ = (⟨4, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨1, by omega⟩ = (⟨5, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨2, by omega⟩ = (⟨6, by omega⟩, 0, 1) ∧
    vaultRoute m ⟨3, by omega⟩ = (⟨3, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨4, by omega⟩ = (⟨7, by omega⟩, 0, 0) ∧
    vaultRoute m ⟨5, by omega⟩ = (⟨8, by omega⟩, 1, 0) ∧
    vaultRoute m ⟨6, by omega⟩ = (⟨9, by omega⟩, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [vaultRoute]

private theorem collat_checks_of_forwarded
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    {s u cs : SvmState} {vs : List SerializedAccSpec}
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (hPflOwn : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key)
    (hPflSz : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat)
    (hPflMag : (pflOf c (wm[5]'(by omega)).key).magic = MAGIC_PORTFOLIO)
    (hCapFit : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64)
    (posPay : 0 < pay)
    (layout : CalleeEntry cs vs 9) (vlen : vs.length = 7 + m)
    (hFwd : ∀ j : Fin (7 + m), let e := vaultRoute m j
      let bM := bundleM S hLenM
      Forwarded s u cs (S.slots.slotPtr e.1.val) (accPtr ACC_MEM_LO vs j.val) e.2.1 e.2.2 ∧
      accKey s (S.slots.slotPtr e.1.val) = bM.key e.1 ∧
      AccountImage s (S.slots.slotPtr e.1.val) (bM.acct e.1))
    (hImgOf : ∀ j : Fin (7 + m), (vaultRoute m j).1.val ≠ 0 → (vaultRoute m j).1.val ≠ 1 → ∀ {len : UInt64},
      ((bundleM S hLenM).acct (vaultRoute m j).1).data.size = len.toNat →
      AccountImage cs (accPtr ACC_MEM_LO vs j.val) ((bundleM S hLenM).acct (vaultRoute m j).1))
    (hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) = (wm[10]'(by omega)).key)
    (hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO vs + 8 + 1) = pay)
    (callerPid : cs.callerProgramId = pubkeyToBytes (wm[10]'(by omega)).key)
    (hBudget : cs.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId)) :
    PromiseCoreDebitFwd.CollatChecks cs vs ∧ PromiseCoreDebitFwd.Payment cs vs := by
  have hGe7 : 7 ≤ vs.length := by omega
  have hLt7 (r : Nat) (hr : r < 7) : r < vs.length := by omega
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ := vaultRoute_idx m
  have hKeyEq (j : Fin (7 + m)) : accKey cs (accPtr ACC_MEM_LO vs j.val) =
      (bundleM S hLenM).key (vaultRoute m j).1 :=
    (hFwd j).1.key.trans (hFwd j).2.1
  have hImgDex : AccountImage cs (accPtr ACC_MEM_LO vs 0) (c.acctOrEmpty (wm[4]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨0, by omega⟩).1 = c.acctOrEmpty (wm[4]'(by omega)).key := by
      rw [r0]
      rfl
    exact hEq ▸ hImgOf ⟨0, by omega⟩ (by simp [r0]) (by simp [r0]) (len := Dex.size)
      (hEq.symm ▸ ledger.dexSize)
  have hImgPfl : AccountImage cs (accPtr ACC_MEM_LO vs 1) (c.acctOrEmpty (wm[5]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨1, by omega⟩).1 = c.acctOrEmpty (wm[5]'(by omega)).key := by
      rw [r1]
      rfl
    exact hEq ▸ hImgOf ⟨1, by omega⟩ (by simp [r1]) (by simp [r1]) (len := PflOff.size)
      (hEq.symm ▸ hPflSz)
  have hImgDst : AccountImage cs (accPtr ACC_MEM_LO vs 3) (c.acctOrEmpty (wm[3]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨3, by omega⟩).1 = c.acctOrEmpty (wm[3]'(by omega)).key := by
      rw [r3]
      rfl
    exact hEq ▸ hImgOf ⟨3, by omega⟩ (by simp [r3]) (by simp [r3]) (len := 165)
      (hEq.symm ▸ ledger.transfer.dstSize)
  have hImgMint : AccountImage cs (accPtr ACC_MEM_LO vs 4) (c.acctOrEmpty (wm[7]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨4, by omega⟩).1 = c.acctOrEmpty (wm[7]'(by omega)).key := by
      rw [r4]
      rfl
    exact hEq ▸ hImgOf ⟨4, by omega⟩ (by simp [r4]) (by simp [r4]) (len := 82)
      (hEq.symm ▸ ledger.transfer.mintSize)
  have hImgV : AccountImage cs (accPtr ACC_MEM_LO vs 5) (c.acctOrEmpty (wm[8]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨5, by omega⟩).1 = c.acctOrEmpty (wm[8]'(by omega)).key := by
      rw [r5]
      rfl
    exact hEq ▸ hImgOf ⟨5, by omega⟩ (by simp [r5]) (by simp [r5]) (len := 165)
      (hEq.symm ▸ ledger.transfer.srcSize)
  have rDex := hImgDex.recordRegion layout (hLt7 0 (by decide)) ledger.dexSize
  have rPfl := hImgPfl.recordRegion layout (hLt7 1 (by decide)) hPflSz
  have hK0 : accKey cs (accPtr ACC_MEM_LO vs 0) = (wm[4]'(by omega)).key :=
    (hKeyEq ⟨0, by omega⟩).trans (by
      rw [r0]
      rfl)
  have hK2 : accKey cs (accPtr ACC_MEM_LO vs 2) = (wm[6]'(by omega)).key :=
    (hKeyEq ⟨2, by omega⟩).trans (by
      rw [r2]
      rfl)
  have hK4 : accKey cs (accPtr ACC_MEM_LO vs 4) = (wm[7]'(by omega)).key :=
    (hKeyEq ⟨4, by omega⟩).trans (by
      rw [r4]
      rfl)
  have hK5 : accKey cs (accPtr ACC_MEM_LO vs 5) = (wm[8]'(by omega)).key :=
    (hKeyEq ⟨5, by omega⟩).trans (by
      rw [r5]
      rfl)
  have hTokKey : accKey cs (accPtr ACC_MEM_LO vs 6) = splTokenProgId :=
    ((hKeyEq ⟨6, by omega⟩).trans (by
      rw [r6]
      rfl)).trans ledger.tokenProg
  have hDexMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO vs 0)) = MAGIC_DEX := by
    have eq1 := rb_u32_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans ledger.dexMagic
  have hPflMagCs : cs.readU32 (dataPtr (accPtr ACC_MEM_LO vs 1)) = MAGIC_PORTFOLIO := by
    have eq1 := rb_u32_of_mem (hImgPfl.data hPflSz) rPfl.span (off := 0) (by decide)
    rw [u64_add_0] at eq1
    exact eq1.symm.trans hPflMag
  have hCapCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.capitalOff) =
      (pflOf c (wm[5]'(by omega)).key).capital :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.capitalOff) (by decide)).symm
  have hLkCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.totalLockedMmOff) =
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.totalLockedMmOff) (by decide)).symm
  have hImCs : cs.readU64 (dataPtr (accPtr ACC_MEM_LO vs 1) + PortfolioHeader.totalImOff) =
      (pflOf c (wm[5]'(by omega)).key).totalIm :=
    (rb_u64_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.totalImOff) (by decide)).symm
  have hTotFit : ((pflOf c (wm[5]'(by omega)).key).capital - pay).toNat +
      (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64 := by
    have hLe : pay.toNat ≤ (pflOf c (wm[5]'(by omega)).key).capital.toNat :=
      UInt64.le_iff_toNat_le.mp ledger.pflCapital
    rw [UInt64.toNat_sub_of_le _ _ ledger.pflCapital]
    have hCF : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
        (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64 := hCapFit
    dsimp only [pflOf] at hCF hLe ⊢
    omega
  have hMargin : (pflOf c (wm[5]'(by omega)).key).totalIm ≤
      (pflOf c (wm[5]'(by omega)).key).capital - pay + (pflOf c (wm[5]'(by omega)).key).totalLockedMm := by
    rcases ledger.pflExitGate with h0 | hLe5
    · rw [h0]
      exact UInt64.zero_le
    · refine UInt64.le_trans hLe5 (UInt64.le_iff_toNat_le.mpr ?_)
      have h5 : (5 : UInt64).toNat = 5 := rfl
      rw [UInt64.toNat_div, h5]
      exact Nat.div_le_self _ 5
  have hWr0 : cs.readU8 (accPtr ACC_MEM_LO vs 0 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨0, by omega⟩).1.write (by simp [r0])
  have hWr1 : cs.readU8 (accPtr ACC_MEM_LO vs 1 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨1, by omega⟩).1.write (by simp [r1])
  have hWr3 : cs.readU8 (accPtr ACC_MEM_LO vs 3 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨3, by omega⟩).1.write (by simp [r3])
  have hWr5 : cs.readU8 (accPtr ACC_MEM_LO vs 5 + ABI.accIsWritableOffset) ≠ 0 :=
    (hFwd ⟨5, by omega⟩).1.write (by simp [r5])
  have hSg2 : cs.readU8 (accPtr ACC_MEM_LO vs 2 + ABI.accIsSignerOffset) ≠ 0 :=
    (hFwd ⟨2, by omega⟩).1.sign (by simp [r2])
  have hOwn0 : readPubkey cs (ownerPtr (accPtr ACC_MEM_LO vs 0)) =
      readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) :=
    hImgDex.owner.trans (ledger.dexOwner.trans hProgEq.symm)
  have hOwn1 : readPubkey cs (ownerPtr (accPtr ACC_MEM_LO vs 1)) =
      readPubkey cs (afterAccsPtr ACC_MEM_LO vs + 8 + 9) :=
    hImgPfl.owner.trans (hPflOwn.trans hProgEq.symm)
  refine ⟨⟨layout.valid, hGe7, fun j hj => layout.full j (hLt7 j hj), hSg2,
    fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact hWr0
      · exact hWr1,
    fun j hj => match j, hj with
      | 0, _ => hOwn0
      | 1, _ => hOwn1,
    hImgDex.length ledger.dexSize, hDexMagCs, hImgPfl.length hPflSz, hPflMagCs,
    hK0.trans (ledger.pflDex.symm.trans
      (rb_pubkey_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.dexOff) (by decide))),
    hK2.trans (ledger.pflOwner.symm.trans
      (rb_pubkey_of_mem (hImgPfl.data hPflSz) rPfl.span (off := PortfolioHeader.ownerOff) (by decide))),
    hTokKey,
    hK4.trans (ledger.dexMint.symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.quoteMintOff) (by decide))),
    hK5.trans (ledger.dexVault.symm.trans
      (rb_pubkey_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultPdaOff) (by decide))),
    hImgMint.owner.trans ledger.transfer.mintOwner, hImgV.owner.trans ledger.transfer.srcOwner,
    layout.distinctKeys (hLt7 3 (by decide)) (hLt7 5 (by decide)) (by decide), hAmt ▸ posPay,
    hAmt ▸ hCapCs ▸ ledger.pflCapital, hAmt ▸ hCapCs ▸ hLkCs ▸ hTotFit, hAmt ▸ hCapCs ▸ hLkCs ▸ hImCs ▸ hMargin,
    hAmt ▸ (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.totalCapitalOff) (by decide)) ▸
      ledger.dexTotalCap,
    hAmt ▸ (rb_u64_of_mem (hImgDex.data ledger.dexSize) rDex.span (off := Dex.vaultBalanceOff) (by decide)) ▸
      ledger.dexBalance,
    ledger.collatFresh cs vs layout.valid hGe7 (fun j hj => layout.full j (hLt7 j hj)) hImgPfl⟩, ?_⟩
  refine ⟨layout.transfer (hLt7 6 (by decide)) (hLt7 5 (by decide)) (hLt7 4 (by decide)) (hLt7 3 (by decide))
    (hLt7 5 (by decide)) (by decide) hTokKey hWr5 hWr3 hImgV hImgMint hImgDst ?_ hBudget hDirect, ?_,
    hK5.symm ▸ ledger.vaultCurve⟩
  · rw [hK4, hK5, hAmt, (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.decimalsOff) (by decide)).symm]
    exact ledger.transfer
  · rw [show readPubkey cs (keyPtr (accPtr ACC_MEM_LO vs 0)) = (wm[4]'(by omega)).key from hK0,
      (rb_u8_of_mem (hImgDex.data ledger.dexSize) (off := Dex.vaultBumpOff) (by decide)).symm, callerPid, hK5]
    exact ledger.vaultPda

private theorem vault_core_inputs
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    {sp : UInt64} {v u : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hAlloc : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (wire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)))
    (bytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (priv : cpiPrivilegesValid u.mem ((vaultCallLayout S v.stackSp).call.inv u) = true) :
    PromiseCoreDebitFwd.CollatInputs reg d fb caller (wm[10]'(by omega)).key stack linked u.mem
      ((vaultCallLayout S v.stackSp).call.inv u) := by
  intro cs hRun
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  obtain ⟨res, nd, _, hInfoLen, _, _, _⟩ := vault_cpi_preamble S hLenM ledger hQ.2.2.2.2.2.2.1 ctx wire
  have layout : CalleeEntry cs (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) 9 := by
    have l := CalleeEntry.of_marshal hRun res nd
    rw [wire.dataLen] at l
    exact l
  have vlen : (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)).length = 7 + m := by
    rw [cpiCalleeAccSpecs_length res, hInfoLen]
  obtain ⟨_, _, _, callerPid, txAlloc, _⟩ := marshalCpiCalleeStateWith_elim hRun
  have hProgEq : readPubkey cs (afterAccsPtr ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) + 8 + 9) =
      (wm[10]'(by omega)).key := by
    have pg := marshalCpiCalleeState_progId hRun
    rw [wire.dataLen] at pg
    exact pg
  have hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO
      (cpiCalleeAccSpecs u.mem ((vaultCallLayout S v.stackSp).call.inv u)) + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans bytes)).2
  have hDirect : ¬ cs.linkedCalleeProgs.contains (pubkeyToBytes splTokenProgId) := by
    have hLnk : cs.linkedCalleeProgs = linked := by
      unfold marshalCpiCalleeStateWith at hRun
      split at hRun
      · cases hRun
        rfl
      · cases hRun
    exact hLnk ▸ ledger.directToken
  exact collat_checks_of_forwarded S hLenM ledger hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2.1 hQ.2.2.2.2.2.2.2.1
    hQ.2.2.2.2.2.2.2.2.1 posPay layout vlen (vault_core_forwarded S hLenM ctx wire priv hRun)
    (fun j h0 h1 => vault_core_image S hLenM ctx wire priv hRun j h0 h1)
    hProgEq hAmt callerPid (txAlloc ▸ hAlloc) hDirect

/-- Exact two-level CPI writeback proof for `PercolatorVault` Op 3 (`WithdrawVault`), delegating
    committed-slot and forwarded-route memory transport to
    `HandlerCpiForwarded.CpiWriteback.of_forwarded_words2_spl` + `collat_linked_paid_exact` +
    `coreCollatContract` for both idle (`m = 0`) and open (`m > 0`) portfolios. -/
theorem withdrawVault_cpi_writeback
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {mid v u t post : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty) mid)
    (hVFrame : MemStackOr mid v (fun _ => False))
    (hPostMem : post.mem = t.mem)
    (hSpec : CpiForwardSpec v u t (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208)
    (hBytes : memReadBytes u.mem ((vaultCallLayout S v.stackSp).call.inv u).dataPtr 9 =
      [IxOp.withdrawCollateral] ++ u64ToLeBytes pay)
    (hULinked : u.linkedCalleeProgs = v.linkedCalleeProgs) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
      (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
        (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
        (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) loc
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key (loc.apply c.acctOrEmpty) pay) mid post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let loc := vaultWithdrawLocal c wm sg ix pid hLen
  let midDb := loc.apply c.acctOrEmpty
  let bM := bundleM S hLenM
  let L := vaultCallLayout S v.stackSp
  let inv := L.call.inv u
  let cSpecs := cpiCalleeAccSpecs u.mem inv
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  have hPflSz := hQ.2.2.2.2.2.2.1
  obtain ⟨res, nd, hKeyInv, hInfoLen, hCount, hStackOk, hSizes⟩ :=
    vault_cpi_preamble S hLenM ledger hPflSz ctx hSpec.wire
  have hBounds := marshal_bounds res nd hCount
    (hSpec.wire.dataLen ▸ (by decide : (9 : UInt64) ≤ MAX_ACCOUNT_DATA_LEN))
    (fun i hi => (hSizes i (hSpec.wire.infos.symm ▸ hi)).2)
  have hChild : ∃ cs, marshalCpiCalleeStateWith (wm[10]'(by omega)).key u.mem inv
      (fun m i => (nested reg (d + 1) fb (caller :: stack) linked (wm[10]'(by omega)).key inv m i).1)
      linked (fun m i => (nested reg (d + 1) fb (caller :: stack) linked (wm[10]'(by omega)).key inv m i).2) =
      some cs := by
    unfold marshalCpiCalleeStateWith
    rw [(cpiCalleeMarshalBoundsBool_eq_true_iff ..).mpr hBounds, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  obtain ⟨cs, hRun⟩ := hChild
  obtain ⟨hChecks, hPay⟩ := vault_core_inputs S hLenM en posPay ledger ctx (cpiStep_txAlloc_le hSpec.ok.run)
    hSpec.wire hBytes hSpec.ok.privileges cs hRun
  obtain ⟨tCal, hRunOk, hDataFrame, hSplFrame, hDebitV, hCreditD⟩ :=
    collat_linked_paid_exact res nd cfg.dispatch hKeyInv hStackOk hSpec.ok.privileges hRun
      (stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy)
      hSpec.wire.dataLen (amount_packet hBytes).1 hChecks hPay
  have hPropEq : proposal L.call u = commitCpiCalleeWritable u.mem inv tCal := by
    have h1 := hSpec.ok.success
    rw [hSpec.wire.handler, ctx.cfgSV.handler] at h1
    exact (Prod.mk.inj (h1.symm.trans hRunOk)).2
  have hCom : cpiModeOf u inv = .committed :=
    cpiModeOf_committed ((isProgInv_iff_readPubkey (wm[10]'(by omega)).key u inv).mpr hKeyInv)
      (by
        rw [hULinked, ctx.cfgSV.linked]
        exact member)
  have hAmtCs : cs.readU64 (afterAccsPtr ACC_MEM_LO cSpecs + 8 + 1) = pay :=
    (amount_packet ((marshal_packet hRun (n := 9) (by
      rw [hSpec.wire.dataLen]
      exact (by decide : 9 ≤ (9 : UInt64).toNat))).trans hBytes)).2
  obtain ⟨r0, r1, _, r3, _, r5, _⟩ := vaultRoute_idx m
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :
      (wm[i]'(Nat.lt_of_lt_of_le hi hLenM)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    prefix_key_ne S hLenM hi hj hne
  have hMidOther (j : Nat) (hj : j < 11 + m) (h0 : j ≠ 0) (h1 : j ≠ 1) :
      midDb (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key = c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    localModel_apply_other hLen en (hKn j 0 hj (by omega) h0) (hKn j 1 hj (by omega) h1)
  have hMidDex := hMidOther 4 (by omega) (by decide) (by decide)
  have hMidPfl := hMidOther 5 (by omega) (by decide) (by decide)
  have hMidV := hMidOther 8 (by omega) (by decide) (by decide)
  have hMidDst := hMidOther 3 (by omega) (by decide) (by decide)
  have hImgDex : AccountImage cs (accPtr ACC_MEM_LO cSpecs 0) (c.acctOrEmpty (wm[4]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨0, by omega⟩).1 = c.acctOrEmpty (wm[4]'(by omega)).key := by
      rw [r0]
      rfl
    exact hEq ▸ vault_core_image S hLenM ctx hSpec.wire hSpec.ok.privileges hRun ⟨0, by omega⟩
      (by simp [r0]) (by simp [r0]) (len := Dex.size) (hEq.symm ▸ ledger.dexSize)
  have hImgPfl : AccountImage cs (accPtr ACC_MEM_LO cSpecs 1) (c.acctOrEmpty (wm[5]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨1, by omega⟩).1 = c.acctOrEmpty (wm[5]'(by omega)).key := by
      rw [r1]
      rfl
    exact hEq ▸ vault_core_image S hLenM ctx hSpec.wire hSpec.ok.privileges hRun ⟨1, by omega⟩
      (by simp [r1]) (by simp [r1]) (len := PflOff.size) (hEq.symm ▸ hPflSz)
  have hImgDst : AccountImage cs (accPtr ACC_MEM_LO cSpecs 3) (c.acctOrEmpty (wm[3]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨3, by omega⟩).1 = c.acctOrEmpty (wm[3]'(by omega)).key := by
      rw [r3]
      rfl
    exact hEq ▸ vault_core_image S hLenM ctx hSpec.wire hSpec.ok.privileges hRun ⟨3, by omega⟩
      (by simp [r3]) (by simp [r3]) (len := 165) (hEq.symm ▸ ledger.transfer.dstSize)
  have hImgV : AccountImage cs (accPtr ACC_MEM_LO cSpecs 5) (c.acctOrEmpty (wm[8]'(by omega)).key) := by
    have hEq : (bundleM S hLenM).acct (vaultRoute m ⟨5, by omega⟩).1 = c.acctOrEmpty (wm[8]'(by omega)).key := by
      rw [r5]
      rfl
    exact hEq ▸ vault_core_image S hLenM ctx hSpec.wire hSpec.ok.privileges hRun ⟨5, by omega⟩
      (by simp [r5]) (by simp [r5]) (len := 165) (hEq.symm ▸ ledger.transfer.srcSize)
  have hFwd : ForwardedCpi S hLenM (vaultRoute m) loc mid v u t post cs tCal L.call
      (S.slots.slotPtr 10) ⟨v.stackSp - 1208 + 1120, 9⟩ 1208 9 :=
    { spec := hSpec, vRoom := ctx.vRoom.2, vFrame := hVFrame, postMem := hPostMem, propEq := hPropEq,
      committed := hCom, validCs := hChecks.valid, dataFrame := hDataFrame, routeInj := vaultRoute_inj m,
      vHeaders := fun i => HdrEq.of_avoids ctx.frameSV (ctx.headers i.val i.isLt).1 (ctx.headers i.val i.isLt).2,
      geom := ctx.geometry hSpec.wire, midEnc := hMidEnc,
      wrCaller := fun j _ hwMeta =>
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid bM.hB ctx.txInv.cfg.privileges
          (Nat.lt_of_lt_of_le (vaultRoute m j).1.isLt bM.hLen) (bM.hNonDup (vaultRoute m j).1 rfl)).mpr hwMeta }
  have hDexStg := collatStaged_mem_dex hChecks.valid hChecks.len hChecks.nd hChecks.dexSize hChecks.pflSize
  have hPflStg := collatStaged_mem_pfl hChecks.valid hChecks.len hChecks.nd hChecks.dexSize hChecks.pflSize
  have hReg0 := record hChecks.valid (Nat.lt_of_lt_of_le (by decide : 0 < 7) hChecks.len)
    (hChecks.nd 0 (by decide)) (UInt64.le_of_eq hChecks.dexSize.symm)
  have hReg1 := record hChecks.valid (Nat.lt_of_lt_of_le (by decide : 1 < 7) hChecks.len)
    (hChecks.nd 1 (by decide)) (UInt64.le_of_eq hChecks.pflSize.symm)
  have hCsDexTot := (rb_u64_of_mem (fun r hr => hImgDex.bytes r (ledger.dexSize.symm ▸ hr)) hReg0.span
    (off := Dex.totalCapitalOff) (by decide)).symm
  have hCsDexBal := (rb_u64_of_mem (fun r hr => hImgDex.bytes r (ledger.dexSize.symm ▸ hr)) hReg0.span
    (off := Dex.vaultBalanceOff) (by decide)).symm
  have hCsPflCap := (rb_u64_of_mem (fun r hr => hImgPfl.bytes r (hPflSz.symm ▸ hr)) hReg1.span
    (off := PortfolioHeader.capitalOff) (by decide)).symm
  let vTot := byteArrayReadU64 (midDb (wm[4]'(by omega)).key).data Dex.totalCapitalOff.toNat - pay
  let vBal := byteArrayReadU64 (midDb (wm[4]'(by omega)).key).data Dex.vaultBalanceOff.toNat - pay
  let vCap := byteArrayReadU64 (midDb (wm[5]'(by omega)).key).data PortfolioHeader.capitalOff.toNat - pay
  have hRk0 : routeKey hLenM (vaultRoute m) ⟨0, by omega⟩ = (wm[4]'(by omega)).key := by simp [routeKey, r0]
  have hRk1 : routeKey hLenM (vaultRoute m) ⟨1, by omega⟩ = (wm[5]'(by omega)).key := by simp [routeKey, r1]
  have hRk3 : routeKey hLenM (vaultRoute m) ⟨3, by omega⟩ = (wm[3]'(by omega)).key := by simp [routeKey, r3]
  have hRk5 : routeKey hLenM (vaultRoute m) ⟨5, by omega⟩ = (wm[8]'(by omega)).key := by simp [routeKey, r5]
  have hW : Words2SplCallee c hLenM (vaultRoute m) loc cs (collatStaged cs cSpecs) tCal cSpecs
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨3, by omega⟩ Dex.size PflOff.size 165 165
      Dex.totalCapitalOff vTot Dex.vaultBalanceOff vBal PortfolioHeader.capitalOff vCap pay :=
    { distinct := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      wrOnly := fun j hWr => by
        unfold vaultRoute at hWr
        by_cases h7 : j.val < 7
        · simp only [h7, ↓reduceDIte] at hWr
          rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
          all_goals simp only [h] at hWr
          · exact .inl (Fin.ext h)
          · exact .inr (.inl (Fin.ext h))
          · exact absurd rfl hWr
          · exact .inr (.inr (.inr (Fin.ext h)))
          · exact absurd rfl hWr
          · exact .inr (.inr (.inl (Fin.ext h)))
          · exact absurd rfl hWr
        · simp only [h7, ↓reduceDIte] at hWr
          exact absurd rfl hWr
      sizes := ⟨by
          rw [hRk0]
          change (midDb _).data.size = _
          rw [hMidDex]
          exact ledger.dexSize,
        by
          rw [hRk1]
          change (midDb _).data.size = _
          rw [hMidPfl]
          exact hPflSz,
        by
          rw [hRk5]
          change (midDb _).data.size = _
          rw [hMidV]
          exact ledger.transfer.srcSize,
        by
          rw [hRk3]
          change (midDb _).data.size = _
          rw [hMidDst]
          exact ledger.transfer.dstSize⟩
      bounds := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      images := ⟨by
          rw [hRk0]
          change AccountImage cs _ (midDb _)
          rw [hMidDex]
          exact hImgDex,
        by
          rw [hRk1]
          change AccountImage cs _ (midDb _)
          rw [hMidPfl]
          exact hImgPfl,
        by
          rw [hRk5]
          change AccountImage cs _ (midDb _)
          rw [hMidV]
          exact hImgV,
        by
          rw [hRk3]
          change AccountImage cs _ (midDb _)
          rw [hMidDst]
          exact hImgDst⟩
      splFrame := hSplFrame
      debit := hAmtCs ▸ hDebitV
      credit := hAmtCs ▸ hCreditD
      stg1 := ⟨by
          rw [hDexStg.1, hCsDexTot, hAmtCs]
          dsimp only [vTot]
          rw [hMidDex],
        by
          rw [hDexStg.2.1, hCsDexBal, hAmtCs]
          dsimp only [vBal]
          rw [hMidDex],
        fun off hoff hOut1 hOut2 => by
          change (collatStaged cs cSpecs).mem _ =
            byteArrayRead (midDb (routeKey hLenM (vaultRoute m) ⟨0, by omega⟩)).data off
          rw [hRk0, hMidDex]
          exact (hDexStg.2.2 off hoff hOut1 hOut2).trans (hImgDex.bytes off (ledger.dexSize.symm ▸ hoff)).symm⟩
      stg2 := ⟨by
          rw [hPflStg.1, hCsPflCap, hAmtCs]
          dsimp only [vCap]
          rw [hMidPfl],
        fun off hoff hOut => by
          change (collatStaged cs cSpecs).mem _ =
            byteArrayRead (midDb (routeKey hLenM (vaultRoute m) ⟨1, by omega⟩)).data off
          rw [hRk1, hMidPfl]
          exact (hPflStg.2 off hoff hOut).trans (hImgPfl.bytes off (hPflSz.symm ▸ hoff)).symm⟩
      stgSrc := fun off hoff => by
        change (collatStaged cs cSpecs).mem _ =
          byteArrayRead (midDb (routeKey hLenM (vaultRoute m) ⟨5, by omega⟩)).data off
        rw [hRk5, hMidV]
        exact (collatStaged_mem_other hChecks.valid hChecks.len hChecks.nd hChecks.dexSize hChecks.pflSize
          (by decide) (by decide) (by decide) (hImgV.length (n := 165) ledger.transfer.srcSize) hoff).trans
          (hImgV.bytes off (ledger.transfer.srcSize.symm ▸ hoff)).symm
      stgDst := fun off hoff => by
        change (collatStaged cs cSpecs).mem _ =
          byteArrayRead (midDb (routeKey hLenM (vaultRoute m) ⟨3, by omega⟩)).data off
        rw [hRk3, hMidDst]
        exact (collatStaged_mem_other hChecks.valid hChecks.len hChecks.nd hChecks.dexSize hChecks.pflSize
          (by decide) (by decide) (by decide) (hImgDst.length (n := 165) ledger.transfer.dstSize) hoff).trans
          (hImgDst.bytes off (ledger.transfer.dstSize.symm ▸ hoff)).symm }
  have hNdAll (j : Fin (7 + m)) : (cSpecs[j.val]'(by
      rw [cpiCalleeAccSpecs_length res, hInfoLen]
      exact j.isLt)).isDup = false :=
    (CalleeEntry.of_marshal hRun res nd).full j.val (by
      rw [cpiCalleeAccSpecs_length res, hInfoLen]
      exact j.isLt)
  have hWb := CpiWriteback.of_forwarded_words2_spl
    (child := coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
      (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
      (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
    hFwd
    (fun q hq ndQ hNotWr => by
      have hNe4 : (wm[4]'(by omega)).key ≠ (wm[q]'hq).key := by
        have hq4 : q ≠ 4 := by
          have := hNotWr ⟨0, by omega⟩ (by simp [r0])
          rwa [r0] at this
        exact (canonical_key_ne_of_prefix S hLenM hq ndQ (by omega : 4 < 11 + m) hq4).symm
      have hNe5 : (wm[5]'(by omega)).key ≠ (wm[q]'hq).key := by
        have hq5 : q ≠ 5 := by
          have := hNotWr ⟨1, by omega⟩ (by simp [r1])
          rwa [r1] at this
        exact (canonical_key_ne_of_prefix S hLenM hq ndQ (by omega : 5 < 11 + m) hq5).symm
      have hNe3 : (wm[3]'(by omega)).key ≠ (wm[q]'hq).key := by
        have hq3 : q ≠ 3 := by
          have := hNotWr ⟨3, by omega⟩ (by simp [r3])
          rwa [r3] at this
        exact (canonical_key_ne_of_prefix S hLenM hq ndQ (by omega : 3 < 11 + m) hq3).symm
      have hNe8 : (wm[8]'(by omega)).key ≠ (wm[q]'hq).key := by
        have hq8 : q ≠ 8 := by
          have := hNotWr ⟨5, by omega⟩ (by simp [r5])
          rwa [r5] at this
        exact (canonical_key_ne_of_prefix S hLenM hq ndQ (by omega : 8 < 11 + m) hq8).symm
      have hNotT := trail_metaIsWritable_false (vaultTrailKeys hLenM) (wm[q]'hq).key
      simp only [metaIsWritable] at hNotT
      simp only [coreCollatScope, coreCollatMetas, metaIsWritable, List.any_append, List.any_cons,
        List.any_nil, hNotT, Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨hNe4, hNe5, hNe3, hNe8⟩)
    hNdAll hW
  dsimp only
  rw [hRk0, hRk1, hRk3, hRk5] at hWb
  exact hWb

private theorem mid_mem_frame
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {sp : UInt64} {wClk : SvmState}
    (hClkMem : MemStackOr (vEntry S sp) wClk (fun _ => False))
    (rd : WithdrawRead) (plan : WithdrawPlan) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let st := swapCpi runtime linked (vEntry S sp)
    let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk
      (withdrawVaultWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words
    MemStackOr st mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨_, _, _, _⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hQ := eval_query_facts S hLenM hEv
  have hValid0 : ValidSerializedInput (vEntry S sp) ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    Contract.stack_input sp S.slots.validInput
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNd (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  let bM := bundleM S hLenM
  have hVImg := (AccountImage.of_input bM (st := vEntry S sp) rfl ⟨0, by omega⟩ rfl).2
  have hRImg := (AccountImage.of_input bM (st := vEntry S sp) rfl ⟨1, by omega⟩ rfl).2
  have hVReg := record hValid0 (Nat.lt_of_lt_of_le (by omega : 0 < 11 + m) hLenS) (hNd 0 (by omega))
    (UInt64.le_of_eq (hVImg.length hQ.2.1).symm)
  have hRReg := record hValid0 (Nat.lt_of_lt_of_le (by omega : 1 < 11 + m) hLenS) (hNd 1 (by omega))
    (UInt64.le_of_eq (hRImg.length hQ.2.2.2.1).symm)
  have hFitV : ∀ g ∈ (withdrawVaultWrites rd c.slot plan).words, g.1.toNat + 8 ≤ PvOff.size.toNat := by
    intro g hg
    change g ∈ [(PvOff.totalPendingShares, plan.newVaultPend), (PvOff.totalShares, plan.newTotSh)] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    all_goals
      dsimp only
      decide
  have hFitR : ∀ g ∈ (withdrawReceiptWrites rd c.slot plan).words, g.1.toNat + 8 ≤ PvRecOff.size.toNat := by
    intro g hg
    change g ∈ [(PvRecOff.cumShareSlots, plan.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, plan.newRecSh), (PvRecOff.minShares, plan.newMin),
      (PvRecOff.pendingWithdrawShares, plan.newRecPend), (PvRecOff.withdrawRequestSlot, plan.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, plan.newUnlock), (PvRecOff.exitCapPayout, plan.newExitCap)] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only
      decide
  have hW1 := (writeWords_frame (base := S.slots.dataPtr 0) (sz := PvOff.size.toNat) (t := wClk)
    (fs := (withdrawVaultWrites rd c.slot plan).words) hVReg.span.2 hFitV).2
  have hW2 := (writeWords_frame (base := S.slots.dataPtr 1) (sz := PvRecOff.size.toNat)
    (t := Contract.writeWords (S.slots.dataPtr 0) wClk (withdrawVaultWrites rd c.slot plan).words)
    (fs := (withdrawReceiptWrites rd c.slot plan).words) hRReg.span.2 hFitR).2
  have hMidFrame : MemStackOr wClk
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk
        (withdrawVaultWrites rd c.slot plan).words (withdrawReceiptWrites rd c.slot plan).words)
      (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    (hW1.weaken fun _ hx => .inl hx).trans_same (hW2.weaken fun _ hx => .inr hx)
  exact (hClkMem.weaken fun _ h => h.elim).trans_same hMidFrame

private theorem writeWords_cfg {base : Ptr} {t : SvmState} {fs : Contract.Words} :
    (Contract.writeWords base t fs).stackSp = t.stackSp ∧
    (Contract.writeWords base t fs).txDataAllocated = t.txDataAllocated ∧
    CfgEq t (Contract.writeWords base t fs) := by
  induction fs generalizing t with
  | nil => exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | cons f tl ih =>
    obtain ⟨hSp, hAl, hCfg⟩ := ih (t := t.writeU64 (base + f.1) f.2)
    exact ⟨hSp, hAl, CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfg⟩

private theorem peel_nBox {s : SvmState} {val : UInt64} (room : StackRoom s 1273) :
    ∃ t, StackRoom t 1265 ∧ MemStackOr s t (fun _ => False) ∧ CfgEq s t ∧
      t.txDataAllocated = s.txDataAllocated ∧
      ∀ k : UInt64 → SolanaM Unit,
        (do
          let nBox ← stackAlloc 8
          storeU64 nBox 0 val
          let nMkts ← loadU64 nBox 0
          k nMkts) s = k val t := by
  have lo := room.1
  have hi := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  let s1 : SvmState := { s with stackSp := s.stackSp - 8 }
  let t : SvmState := s1.writeU64 (s1.stackSp + 0) val
  have hAlloc : stackAlloc 8 s = .ok (s.stackSp - 8) s1 := by
    have hF := (fwd_stackAlloc 8 s (room.mono (by decide))).run
    simpa only [show ((8 + 7 : UInt64) &&& (18446744073709551608 : UInt64)) = 8 from by decide] using hF
  have hLoad : t.readU64 (s1.stackSp + 0) = val := SvmState.readU64_writeU64_same s1 (s1.stackSp + 0) val
  have hFrame : MemStackOr s t (fun _ => False) := by
    intro z hz
    have hGe : STACK_MEM_HI.toNat ≤ z.toNat := Nat.le_of_not_lt fun hLt => hz (.inl hLt)
    refine SymExec.mem_writeU64_of_not_wspan _ _ fun hw => ?_
    have hNW : (s1.stackSp + 0).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_0]
      change (s.stackSp - 8).toNat + 8 ≤ 2 ^ 64
      have : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      omega
    have hs := (SymExec.WSpan.iff_inSpan (len := (8 : UInt64)) hNW).mp hw
    rw [u64_add_0] at hs
    change (s.stackSp - 8).toNat ≤ z.toNat ∧ z.toNat < (s.stackSp - 8).toNat + (8 : UInt64).toNat at hs
    omega
  refine ⟨t, ⟨by
      change 1265 ≤ (s.stackSp - 8).toNat
      omega,
    by
      change (s.stackSp - 8).toNat ≤ _
      omega⟩,
    hFrame, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun k => ?_⟩
  simp only [Bind.bind, SolanaM.bind, hAlloc, storeU64, loadU64]
  change k (t.readU64 (s1.stackSp + 0)) t = k val t
  rw [hLoad]

private theorem mem_slot0_of_hdr {s v : SvmState} {W : Ptr → Prop} {a : AccountView}
    (fr : MemStackOr s v W) (hIn : inAccMem a 88) (hAv : Avoids a 88 W) :
    v.mem a = s.mem a := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h0 : inSpan a 88 a := ⟨Nat.le_refl _, by omega⟩
  exact fr a fun bad => bad.elim (Nat.not_lt_of_ge hIn.1) (hAv a h0)

private theorem walk_trail_views
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    {sp : UInt64} {v : SvmState}
    (ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v) :
    CpiTrail.Walk v (if m > 0 then S.slots.slotPtr 11 else 0) (vaultTrailViews S) := by
  by_cases hm : m > 0
  · simp only [hm, ↓reduceIte]
    suffices ∀ (k : Nat) (hk : k ≤ m),
        CpiTrail.Walk v (S.slots.slotPtr (11 + (m - k)))
          (List.ofFn fun i : Fin k => S.slots.slotPtr (11 + (m - k) + i.val)) by
      simpa only [Nat.sub_self, Nat.add_zero, vaultTrailViews] using this m (Nat.le_refl m)
    intro k
    induction k with
    | zero => exact fun _ => .done
    | succ k ih =>
      intro hk
      have hIdx : 11 + (m - (k + 1)) < 11 + m := by omega
      have hIdxS : 11 + (m - (k + 1)) < S.slots.specs.length := Nat.lt_of_lt_of_le hIdx ctx.hLenS
      have hHdr := HdrEq.of_avoids ctx.frameSV (ctx.headers _ hIdx).1 (ctx.headers _ hIdx).2
      have hMarkEq := mem_slot0_of_hdr ctx.frameSV (ctx.headers _ hIdx).1 (ctx.headers _ hIdx).2
      have hMarkSt : (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)).mem
          (S.slots.slotPtr (11 + (m - (k + 1)))) = ABI.nonDupMarker := by
        have hSv := ctx.validSt.slotsValid _ hIdxS
        simp only [ValidAccSlot, ctx.ndM _ hIdx, Bool.false_eq_true, ↓reduceIte] at hSv
        exact hSv.1
      have hNcV : AccountView.nextCursor (S.slots.slotPtr (11 + (m - (k + 1)))) v =
          .ok (S.slots.slotPtr (11 + (m - (k + 1)) + 1)) v := by
        refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
        rw [show v.readU8 (S.slots.slotPtr (11 + (m - (k + 1)))) =
            (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)).readU8
              (S.slots.slotPtr (11 + (m - (k + 1)))) from hMarkEq, hHdr.dataLen]
        exact ((nextCursor_ok_iff ..).mp (ctx.validSt.nextCursor_at hIdxS)).2
      have hSuccEq : 11 + (m - (k + 1)) + 1 = 11 + (m - k) := by omega
      have hListEq : (List.ofFn fun i : Fin (k + 1) => S.slots.slotPtr (11 + (m - (k + 1)) + i.val)) =
          S.slots.slotPtr (11 + (m - (k + 1))) ::
            (List.ofFn fun i : Fin k => S.slots.slotPtr (11 + (m - k) + i.val)) := by
        rw [List.ofFn_succ]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn, Fin.val_succ]
          congr 1
          omega
      rw [hListEq]
      exact .step (ctx.headers _ hIdx).1 (hMarkEq.trans hMarkSt) (hSuccEq ▸ hNcV) (ih (by omega))
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact .done

private theorem readU64_of_readChainAcct
    {post : SvmState} {key : Pubkey} {slot : AccountView} {exe : Bool} {acct : ChainAcct}
    (hEq : readChainAcctFromSlot post key slot exe = acct)
    (hSz : acct.data.size = PflOff.size.toNat)
    (hSpan : SpanValid (dataPtr slot) PflOff.size)
    {off : UInt64} (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
    post.readU64 (dataPtr slot + off) = byteArrayReadU64 acct.data off.toNat := by
  have hLenEq : (post.readU64 (slot + ABI.accDataLenOffset)).toNat = PflOff.size.toNat := by
    have hD := congrArg (fun a => a.data.size) hEq
    simp only [readChainAcctFromSlot, readByteArray_size] at hD
    exact hD.trans hSz
  have hBytes : ∀ k, k < PflOff.size.toNat → byteArrayRead acct.data k = post.mem (dataPtr slot + UInt64.ofNat k) := by
    intro k hk
    have hD := congrArg (fun a => byteArrayRead a.data k) hEq
    simp only [readChainAcctFromSlot] at hD
    exact hD.symm.trans (byteArrayRead_readByteArray post (dataPtr slot) _ k (hLenEq.symm ▸ hk))
  exact (rb_u64_of_mem hBytes hSpan ho).symm

private theorem vault_after_run
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) {pay : UInt64}
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    (posPay : 0 < pay)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64} {wClk : SvmState}
    (hClkRoom : StackRoom wClk 1273)
    (hClkMem : MemStackOr (vEntry S sp) wClk (fun _ => False))
    (hClkCfg : CfgEq (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp)) wClk)
    (hClkAlloc : wClk.txDataAllocated = 0)
    {rd : WithdrawRead} {plan : WithdrawPlan} {fs₁ fs₂ : Contract.Words}
    (hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
      (Query.inputs c wm sg ix pid (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM))) c.slot =
      .ok (rd, plan, fs₁, fs₂))
    (hPayEq : plan.payout = pay) (hPartial : plan.newRecSh ≠ 0)
    (hMidEnc : Contract.Encodes c ⟨pid, wm, sg⟩
      ((vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).apply c.acctOrEmpty)
      ((withdrawAction (UInt64.ofNat wm.length)).midState S.slots
        (withdrawVaultIndex (Nat.le_trans (Nat.le_add_right 11 m) hLenM)) wClk fs₁ fs₂)) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    ∃ post,
      (withdrawAction (UInt64.ofNat wm.length)).after rd c.slot plan
        (Query.slotCursor S.slots (withdrawVaultIndex hLen)) mid = .ok () post ∧
      Query.CpiUpdate2.CpiWriteback c ⟨pid, wm, sg⟩
        (coreCollatScope (wm[10]'(by omega)).key (wm[4]'(by omega)).key (wm[5]'(by omega)).key
          (wm[6]'(by omega)).key (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key
          (wm[9]'(by omega)).key (vaultTrailKeys hLenM)) loc
        (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
          (wm[8]'(by omega)).key (wm[3]'(by omega)).key (loc.apply c.acctOrEmpty) pay) mid post := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let bM := bundleM S hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hQ := eval_query_facts S hLenM hEv
  let mid := (withdrawAction (UInt64.ofNat wm.length)).midState S.slots (withdrawVaultIndex hLen) wClk fs₁ fs₂
  have hW1Cfg := writeWords_cfg (base := S.slots.dataPtr 0) (t := wClk) (fs := fs₁)
  have hW2Cfg := writeWords_cfg (base := S.slots.dataPtr 1) (t := Contract.writeWords (S.slots.dataPtr 0) wClk fs₁)
    (fs := fs₂)
  have hMidRoom : StackRoom mid 1273 := by
    change StackRoom
      (Contract.writeWords (S.slots.dataPtr 1) (Contract.writeWords (S.slots.dataPtr 0) wClk fs₁) fs₂) 1273
    exact ⟨hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.1, hW2Cfg.1.symm ▸ hW1Cfg.1.symm ▸ hClkRoom.2⟩
  have hMidAlloc : mid.txDataAllocated = 0 := hW2Cfg.2.1.trans (hW1Cfg.2.1.trans hClkAlloc)
  have hMidCfg : CfgEq st mid := (hClkCfg.trans hW1Cfg.2.2).trans hW2Cfg.2.2
  have hMidFrame : MemStackOr st mid (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) := by
    have hm := mid_mem_frame (reg := reg) (d := d) (fb := fb) (linked := linked) (caller := caller) (stack := stack)
      S hLenM en hClkMem rd plan
    dsimp only [withdrawAction] at hFs1 hFs2
    dsimp only at hm
    rw [hFs1, hFs2] at hm
    exact hm
  let nVal := if rd.preIm == 0 then UInt64.ofNat wm.length - 11 else (UInt64.ofNat wm.length - 12) >>> 1
  obtain ⟨mid1, hMid1Room, hMid1Frame, hMid1Cfg, hMid1Alloc, hPeelN⟩ := peel_nBox (val := nVal) (s := mid) hMidRoom
  obtain ⟨v, hVRoom, hVFrame1, hVCfg1, hVTab, hStage⟩ :=
    stage_forward 1208 (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6) (S.slots.slotPtr 3)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) hMid1Room
  have hVFrame : MemStackOr mid v (fun _ => False) := hMid1Frame.trans_same hVFrame1
  have hVAlloc : v.txDataAllocated = 0 := by
    have h0 := hStage (fun _ => pure ())
    cases h0
    exact hMid1Alloc.trans hMidAlloc
  have hFrameSV : MemStackOr st v (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    hMidFrame.trans_same (hVFrame.weaken fun _ h => h.elim)
  have hCfgSV : CfgEq st v := (hMidCfg.trans hMid1Cfg).trans hVCfg1
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := vEntry S sp) rfl (Contract.stack_input sp S.slots.validInput)
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNdM (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(Nat.lt_of_lt_of_le hj hLenS)).isDup = false :=
    of_decide_eq_true (S.full ⟨j, Nat.lt_of_lt_of_le hj hLenM⟩ hj)
  have hVReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 0 < 11 + m) hLenS) (hNdM 0 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).2.length hQ.2.1).symm)
  have hRReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 1 < 11 + m) hLenS) (hNdM 1 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨1, by omega⟩ rfl).2.length hQ.2.2.2.1).symm)
  have hHeaders (j : Nat) (hj : j < 11 + m) :
      inAccMem (S.slots.slotPtr j) 88 ∧ Avoids (S.slots.slotPtr j) 88
        (vaultLocalWrites (S.slots.slotPtr 0) (S.slots.slotPtr 1)) :=
    ⟨(slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj)).1.mono (Nat.le_add_right ..),
      (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hVReg).or
        (header_avoids hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdM j hj) hRReg)⟩
  have hTxInv : TxInv c wm sg ix pid runtime linked v := by
    refine ⟨S.bounds, hVRoom.2, CfgEq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hCfgSV, ?_⟩
    intro q hdr
    refine hFrameSV q fun bad => ?_
    rcases bad with low | hit
    · exact Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
        (CpiCallerFrame.CallerHeaderByte.input_le hValidSt hdr)) low
    · apply CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots bM (dirty := [0, 1]) _ hdr
      rcases hit with hv | hr
      · refine ⟨⟨0, by omega⟩, by simp, rfl, hv.1, ?_⟩
        have hEq0 : (bM.acct ⟨0, by omega⟩).data.size = PvOff.size.toNat := hQ.2.1
        exact Nat.lt_of_lt_of_le hv.2 (Nat.add_le_add_left (hEq0.symm ▸ Nat.le_add_right ..) _)
      · refine ⟨⟨1, by omega⟩, by simp, rfl, hr.1, ?_⟩
        have hEq1 : (bM.acct ⟨1, by omega⟩).data.size = PvRecOff.size.toNat := hQ.2.2.2.1
        exact Nat.lt_of_lt_of_le hr.2 (Nat.add_le_add_left (hEq1.symm ▸ Nat.le_add_right ..) _)
  have hDistinct : (List.map (accKey v) (routeViews S (vaultRoute m))).Nodup := by
    let idxs : List (Fin (11 + m)) := List.ofFn fun j : Fin (7 + m) => (vaultRoute m j).1
    have hMapEq : List.map (accKey v) (routeViews S (vaultRoute m)) =
        idxs.map (fun i => accKey v (bM.slotPtr i.val)) := by
      simp only [idxs, routeViews, List.map_ofFn, Function.comp_def, TxSlotBundle.slotPtr, TxSlotBundle.specs]
    have hIdxsNd : idxs.Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hlt hEq
      have hi' : i < 7 + m := by simpa [idxs] using hi
      have hj' : j < 7 + m := by simpa [idxs] using hj
      have h1 : (vaultRoute m ⟨i, hi'⟩).1 = (vaultRoute m ⟨j, hj'⟩).1 := by
        simpa [idxs] using hEq
      exact Nat.ne_of_lt hlt (congrArg Fin.val (vaultRoute_inj m h1))
    rw [hMapEq]
    exact CpiFunding.callerDistinct bM hTxInv hIdxsNd (fun _ _ => rfl)
  have hSlots : ∀ e ∈ routeEntries S (vaultRoute m), AgaveAuto.CallerSlotConsistent v e.1 (e.2.1 != 0) := by
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    apply CpiFunding.callerSlot bM hTxInv (i := (vaultRoute m j).1) rfl
    by_cases write : ((vaultRoute m j).2.1 != 0) = true
    · have hEx : (bM.acct (vaultRoute m j).1).executable = false := by
        unfold vaultRoute at write ⊢
        by_cases h7 : j.val < 7
        · simp only [h7, ↓reduceDIte] at write ⊢
          rcases vaultRoute_lt7_cases j.val h7 with h | h | h | h | h | h | h
          all_goals simp only [h] at write ⊢
          · exact ledger.dexNonExec
          · exact ledger.pflNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.dstNonExec
          · exact absurd write (by decide)
          · exact ledger.transfer.srcNonExec
          · exact absurd write (by decide)
        · simp only [h7, ↓reduceDIte] at write
          exact absurd write (by decide)
      simp only [write, Bool.not_true, Bool.false_or, Bool.not_eq_true']
      exact hEx
    · have hF : ((vaultRoute m j).2.1 != 0) = false := Bool.eq_false_iff.mpr write
      simp [hF]
  let ctx : VaultStagedCtx (reg := reg) (d := d) (fb := fb) (linked := linked)
      (caller := caller) (stack := stack) S hLenM sp v :=
    ⟨hVRoom, hFrameSV, hCfgSV, hValidSt, hLenS, hNdM, hVReg, hRReg, hHeaders, hTxInv, hDistinct, hSlots⟩
  have hMktEq : nVal = UInt64.ofNat m := by
    apply UInt64.toNat_inj.mp
    dsimp only [nVal]
    rw [hQ.2.2.2.2.2.2.2.2.2.2.1, ← ledger.mktCountEq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
  have hMktLe : nVal ≤ MAX_LEGS := by
    rw [hMktEq]
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
      exact ledger.mktLimit)
  have hWLt : wm.length < 2 ^ 64 := by
    have := hValidSt.lenLt64
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using this
  have hNGe : UInt64.ofNat wm.length ≥ 11 + nVal := by
    rw [hMktEq]
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWLt]
    have hm := ledger.mktLimit
    have hAdd : ((11 : UInt64) + UInt64.ofNat m).toNat = 11 + m := by
      rw [u64_add_toNat_noWrap (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        change 11 + m < 2 ^ 64
        omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [hAdd]
    exact hLenM
  have hBg : CpiScratchBudget v 1208 (v.stackSp - 1208) :=
    .of_room (hVRoom.mono (by decide)) (UInt64.lt_iff_toNat_lt.mpr hVRoom.1)
  have hWrV (a : AccountView) (ha : a ∈ [S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 3, S.slots.slotPtr 8]) :
      SplTokenSpecs.accCallerWritable v a = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have hWrIdx (j : Fin (11 + m)) (hw : metaIsWritable wm (bM.key j) = true) :
        SplTokenSpecs.accCallerWritable v (S.slots.slotPtr j.val) = true :=
      (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c wm sg ix pid bM.hB hTxInv.cfg.privileges
        (Nat.lt_of_lt_of_le j.isLt bM.hLen) (bM.hNonDup j rfl)).mpr hw
    rcases ha with rfl | rfl | rfl | rfl
    · exact hWrIdx ⟨4, by omega⟩ ledger.wrDex
    · exact hWrIdx ⟨5, by omega⟩ ledger.wrPfl
    · exact hWrIdx ⟨3, by omega⟩ ledger.wrDest
    · exact hWrIdx ⟨8, by omega⟩ ledger.wrDexVault
  have hKey0 : inAccMem (keyPtr (S.slots.slotPtr 0)) 32 := by
    have h0 := (hHeaders 0 (by omega)).1
    have h01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := h0.1
    have h02 : (S.slots.slotPtr 0).toNat + 88 < 2 ^ 64 := h0.2
    have hK : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ⟨by omega, by omega⟩
  have hK0V : readPubkey v (keyPtr (S.slots.slotPtr 0)) = (wm[0]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 0 (by omega)).1 (hHeaders 0 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨0, by omega⟩ rfl).1
  have hK6V : accKey v (S.slots.slotPtr 6) = (wm[6]'(by omega)).key :=
    (HdrEq.of_avoids hFrameSV (hHeaders 6 (by omega)).1 (hHeaders 6 (by omega)).2).key.trans
      (AccountImage.of_input bM (st := st) rfl ⟨6, by omega⟩ rfl).1
  have hAcc : TypedVaultCpiForward.Accounts (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 3) (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9)
      v (vaultTrailViews S) (keyPtr (S.slots.slotPtr 0)) rd.bump :=
    { mems := by
        rw [← routeViews_eq_vault S]
        exact ctx.callHdrs
      caller := fun a ha => by
        rw [← routeViews_eq_vault S] at ha
        obtain ⟨j, rfl⟩ := vaultCallIdx S a ha
        exact CpiFunding.callerAccount bM hTxInv (i := (vaultRoute m j).1) rfl
      distinct := by
        rw [← routeViews_eq_vault S]
        exact hDistinct
      slots := by
        rw [← routeEntries_eq_vault S]
        exact hSlots
      writable := hWrV
      pid := by
        rw [hCfgSV.caller]
        rfl
      key := hKey0
      pda := by
        rw [hK0V, hK6V, hQ.2.2.2.2.2.2.2.2.2.1, hCfgSV.caller]
        exact ledger.authPda
      curve := hK6V.symm ▸ ledger.authCurve
      base := hTxInv.cfg.untracked rfl }
  have hTrailLen : (vaultTrailViews S).length = nVal.toNat := by
    rw [hMktEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
    simp [vaultTrailViews]
  obtain ⟨u, hWireRaw, hBytes, hKept, hUAllocEq, hRunCpi⟩ :=
    transfer (program := S.slots.slotPtr 10) (amount := pay) (cur := if m > 0 then S.slots.slotPtr 11 else 0)
      (n := nVal) hBg hVTab hAcc (walk_trail_views S hLenM ctx) hTrailLen hMktLe
  have hWire : CpiInvokeSpec v u (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hWireRaw
  have hAdmitted : Admitted v u (vaultCallLayout S v.stackSp).call := by
    unfold Admitted
    intro inv priv
    obtain ⟨res, nd, hKeyInv, _, hCount, hStackOk, hSizes⟩ :=
      vault_cpi_preamble S hLenM ledger hQ.2.2.2.2.2.2.1 ctx hWire
    have hAllocU : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
      rw [hUAllocEq, hVAlloc]
      exact UInt64.zero_le
    obtain ⟨prop, hLens, hRunOk, hCommit, hGrowth, hTxAlloc⟩ :=
      collat_invoke (reg := reg) (d := d) (fb := fb) (caller := caller) (pid := (wm[10]'(by omega)).key)
        (stack := stack) (linked := linked) (vs := routeViews S (vaultRoute m))
        cfg.dispatch hKeyInv priv (stack_policy d linked cfg.covered cfg.token cfg.system cfg.policy)
        hWire.dataLen (amount_packet hBytes).1 res hWire.infos nd (ctx.geometry hWire) hStackOk hCount hSizes
        (vault_core_inputs S hLenM en posPay ledger ctx hAllocU hWire hBytes priv)
    refine ⟨prop, hLens, ?_, fun _ => hCommit, ?_⟩
    · rw [hCfgSV.handler]
      exact hRunOk
    · change u.txDataAllocated ≤ MAX_TX_DATA_ALLOC at hTxAlloc
      rw [hGrowth, u64_add_0, ← hUAllocEq]
      exact ⟨UInt64.le_refl _, hTxAlloc⟩
  obtain ⟨post, hCpiOk, hSpecRaw⟩ := hRunCpi hAdmitted
  have hSpec : CpiForwardSpec v u post (vaultCallLayout S v.stackSp).call (S.slots.slotPtr 10)
      ⟨v.stackSp - 1208 + 1120, 9⟩ (routeEntries S (vaultRoute m)) (routeViews S (vaultRoute m)) 1208 := by
    simpa only [routeEntries_eq_vault S, routeViews_eq_vault S] using hSpecRaw
  have hWb := withdrawVault_cpi_writeback S hLenM en posPay ledger cfg member ctx hMidEnc hVFrame rfl
    hSpec hBytes hKept.2.2
  have hPostPfl : readChainAcctFromSlot post (wm[5]'(by omega)).key (S.slots.slotPtr 5)
      (c.acctOrEmpty (wm[5]'(by omega)).key).executable =
      (coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
        (wm[8]'(by omega)).key (wm[3]'(by omega)).key
        ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) pay).apply
        ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) (wm[5]'(by omega)).key := by
    have h5Lt : 5 < ({ program := pid, metas := wm, signers := sg } : Scope).metas.length := by
      change 5 < wm.length
      omega
    rcases hWb 5 h5Lt ledger.wrPfl (hNdM 5 (by omega)) with ⟨hNotWr, _⟩ | hEq
    · exfalso
      have hWr := (coreCollat_metaWr_iff (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[6]'(by omega)).key
        (wm[3]'(by omega)).key (wm[7]'(by omega)).key (wm[8]'(by omega)).key (wm[9]'(by omega)).key
        (vaultTrailKeys hLenM) (wm[5]'(by omega)).key).mpr (.inr (.inl rfl))
      exact Bool.noConfusion (hWr.symm.trans hNotWr)
    · exact hEq
  have hPflReg := record hValidSt (Nat.lt_of_lt_of_le (by omega : 5 < 11 + m) hLenS) (hNdM 5 (by omega))
    (UInt64.le_of_eq ((AccountImage.of_input bM (st := st) rfl ⟨5, by omega⟩ rfl).2.length hQ.2.2.2.2.2.2.1).symm)
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :
      (wm[i]'(Nat.lt_of_lt_of_le hi hLenM)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    prefix_key_ne S hLenM hi hj hne
  have hMidOther (j : Nat) (hj : j < 11 + m) (h0 : j ≠ 0) (h1 : j ≠ 1) :
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key =
        c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    localModel_apply_other hLen en (hKn j 0 hj (by omega) h0) (hKn j 1 hj (by omega) h1)
  have hMidDex := hMidOther 4 (by omega) (by decide) (by decide)
  have hMidPfl := hMidOther 5 (by omega) (by decide) (by decide)
  have hMidV := hMidOther 8 (by omega) (by decide) (by decide)
  have hMidDst := hMidOther 3 (by omega) (by decide) (by decide)
  have hPostPflSz : ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) pay).apply
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) (wm[5]'(by omega)).key).data.size =
      PflOff.size.toNat :=
    ((coreCollatContract (wm[4]'(by omega)).key (wm[5]'(by omega)).key (wm[7]'(by omega)).key
      (wm[8]'(by omega)).key (wm[3]'(by omega)).key
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) pay).metadata
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) (wm[5]'(by omega)).key).2.2.2.trans
      (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
  have hGate : pvRequireExitGate (S.slots.dataPtr 5) pay post = .ok () post :=
    collat_post_pfl_exit_gate
      (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ hQ.2.2.2.2.2.2.1)
      (hMidV.symm ▸ ledger.transfer.srcSize) (hMidDst.symm ▸ ledger.transfer.dstSize)
      (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
      (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
      (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
      (fun off ho => readU64_of_readChainAcct hPostPfl hPostPflSz hPflReg.span ho)
      (by
        rw [hMidPfl]
        exact hQ.2.2.2.2.2.2.2.2.1)
      (by
        rw [hMidPfl]
        exact ledger.pflCapital)
      (by
        rw [hMidPfl]
        exact ledger.pflExitGate)
  refine ⟨post, ?_, hWb⟩
  dsimp only [withdrawAction, withdrawAfter]
  rw [beq_false_of_ne hPartial, hPayEq]
  simp only [Bool.false_eq_true, posPay, ↓reduceIte]
  refine (hPeelN _).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hMktLe))).trans ?_
  refine (bind_ok (require_succeeds _ _ _ (decide_eq_true hNGe))).trans ?_
  unfold stage at hStage
  refine (hStage _).trans ?_
  by_cases hm : m > 0
  · have hPosN : nVal > 0 := by
      rw [hMktEq]
      exact UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ledger.mktLimit (by decide))]
        exact hm)
    have hGt11 : UInt64.ofNat wm.length > 11 :=
      UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWLt]
        change 11 < wm.length
        omega)
    simp only [hm, ↓reduceIte] at hCpiOk
    rw [show (decide (UInt64.ofNat wm.length > 11) && decide (nVal > 0)) = true from
      (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hGt11, decide_eq_true hPosN⟩]
    simp only [↓reduceIte]
    have hHdr10 := HdrEq.of_avoids hFrameSV (hHeaders 10 (by omega)).1 (hHeaders 10 (by omega)).2
    have hMark10 := mem_slot0_of_hdr hFrameSV (hHeaders 10 (by omega)).1 (hHeaders 10 (by omega)).2
    have hNc10 : AccountView.nextCursor (S.slots.slotPtr 10) v = .ok (S.slots.slotPtr 11) v := by
      refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
      rw [show v.readU8 (S.slots.slotPtr 10) = st.readU8 (S.slots.slotPtr 10) from hMark10, hHdr10.dataLen]
      exact ((nextCursor_ok_iff ..).mp (hValidSt.nextCursor_at (by omega))).2
    exact (bind_ok hNc10).trans ((bind_ok hCpiOk).trans hGate)
  · have hm0 : m = 0 := by omega
    have hVal0 : nVal = 0 := by
      rw [hMktEq, hm0]
      rfl
    have hNotPos : ¬ (nVal > 0) := by
      rw [hVal0]
      decide
    simp only [hm, ↓reduceIte] at hCpiOk
    rw [hVal0] at hCpiOk
    rw [show (decide (UInt64.ofNat wm.length > 11) && decide (nVal > 0)) = false from by
      rw [decide_eq_false hNotPos, Bool.and_false]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (bind_ok hCpiOk).trans hGate

/-- Full `Query.CpiUpdate2.verify_cpi` instantiation for positive-payout partial `WithdrawVault`,
    discharging both `after_req` and `after_ok` strictly from pre-state `VaultCoreLedger` facts
    with zero `Admitted`, `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises.
    Covers BOTH idle (`m = 0`) and open (`0 < m ≤ 8`) portfolios. -/
theorem withdrawVault_cpi_validates
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    {sp : UInt64}
    (clk : VaultClockWitness S (linkedCore reg (d + 1) fb (caller :: stack) linked) linked sp) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    (vaultWithdrawFull c wm sg ix pid hLenM pay).Validates
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c
      (PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked (vEntry S sp))) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let st := swapCpi runtime linked (vEntry S sp)
  let hFull := withdrawVault_required S (by omega) hLen
  by_cases en : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty
  · have hGrantsBody := grants_and_body_enabled S hLenM en ledger
    refine (withdrawAction (UInt64.ofNat wm.length)).verify_cpi
      (prog := fun s => PercolatorVault.dispatch ACC_MEM_LO (swapCpi runtime linked s))
      (withdrawVault_safe _) (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen)
      hFull sp c.slot clk.exec
      (withdrawVault_route_linked (reg := reg) (d := d) (fb := fb) (linked := linked)
        (caller := caller) (stack := stack) S hLenM tag sp en)
      (fun _ _ _ _ _ _ _ => hGrantsBody)
      (fun rd plan fs₁ fs₂ hEv _ _ => by
        have hQ := eval_query_facts S hLenM hEv
        have hPayPlan : plan.payout = pay := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hPayEq.symm
        have hPartPlan : plan.newRecSh ≠ 0 := by
          rw [hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          intro h0
          have hSub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hPartial)
          have hLt : (ixReq ix).toNat < (recOf c (wm[1]'(by omega)).key).shares.toNat :=
            UInt64.lt_iff_toNat_lt.mp hPartial
          have hZ : ((recOf c (wm[1]'(by omega)).key).shares - ixReq ix).toNat = 0 := congrArg UInt64.toNat h0
          omega
        have midEnc := ((withdrawAction (UInt64.ofNat wm.length)).run_to_mid (withdrawVault_safe _)
          (withdrawVault_bounded _) S.slots (withdrawVaultIndex hLen) hFull sp c.slot clk.exec hEv).2
        exact vault_after_run S hLenM en posPay ledger cfg member clk.room clk.exec.mem clk.cfg clk.alloc
          hEv hPayPlan hPartPlan midEnc)
  · have hErr : ∃ e, (withdrawAction (UInt64.ofNat wm.length)).eval
        (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot = .error e := by
      cases hEv : (withdrawAction (UInt64.ofNat wm.length)).eval
          (Query.inputs c wm sg ix pid (withdrawVaultIndex hLen)) c.slot with
      | error e => exact ⟨e, rfl⟩
      | ok r =>
        exact absurd ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
          (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
          (withdrawVaultIndex hLen) c.slot).mpr ⟨r, hEv⟩) en
    obtain ⟨e, hEv⟩ := hErr
    have hRunSt := withdrawVault_route_mem (n := 11 + m) S (by omega) hLen tag sp (st := st) rfl
    obtain ⟨t, hErrRun⟩ := (withdrawAction (UInt64.ofNat wm.length)).run_error (withdrawVault_bounded _)
      (x := Query.inputs c wm sg ix pid (withdrawVaultIndex hLen))
      (p := Query.slotCursor S.slots (withdrawVaultIndex hLen)) S.slots.ixSlice_len_toNat
      (Query.decodeSlots (t := st) S.slots (withdrawVaultIndex hLen) hFull (fun _ _ => rfl)) clk.exec.run hEv
    dsimp only
    change (vaultWithdrawFull c wm sg ix pid hLenM pay).Validates _ _ _ (PercolatorVault.dispatch ACC_MEM_LO st)
    rw [hRunSt, hErrRun]
    exact .err fun hEn => en ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
      (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
      (withdrawVaultIndex hLen) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length))
        (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid)
        (withdrawVaultIndex hLen) c.slot).mp hEn.1))

private theorem local_burns_apply
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty) :
    let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
    let loc := vaultWithdrawLocal c wm sg ix pid hLen
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    (∀ x, (loc.apply c.acctOrEmpty x).lamports = (c.acctOrEmpty x).lamports) ∧
    metaIsWritable wm vault = true ∧ metaIsWritable wm receipt = true ∧
    (c.acctOrEmpty vault).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat ∧
    (c.acctOrEmpty pfl).data.size = PflOff.size.toNat ∧
    (recOf c receipt).owner = owner ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty vault).data PvOff.totalShares.toNat =
      (vaultOf c vault).totalShares - ixReq ix ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat =
      (vaultOf c vault).totalPending -
        (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.shares.toNat =
      (recOf c receipt).shares - ixReq ix ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat =
      (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.cumShareSlots.toNat =
      pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares (recOf c receipt).pending c.slot
        (recOf c receipt).lastAccrual ∧
    byteArrayReadU64 (loc.apply c.acctOrEmpty receipt).data PvRecOff.lastAccrualSlot.toNat = c.slot := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  obtain ⟨⟨rd, plan, fs₁, fs₂⟩, hEv⟩ := (Query.CpiUpdate2.localModel_enabled
    (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _) (c := c) (ms := wm) (sg := sg)
    (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en
  have hSafe := withdrawVault_safe (UInt64.ofNat wm.length) _ _ _ _ _ _ hEv
  have hQ := eval_query_facts S hLenM hEv
  obtain ⟨_, _, _, hFs1, hFs2⟩ := (Query.CpiUpdate2.eval_ok ..).mp hEv
  have hNeVR : (wm[0]'(by omega)).key ≠ (wm[1]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat := hQ.2.1
  have hSzR : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat := hQ.2.2.2.1
  have hSzP : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat := hQ.2.2.2.2.2.2.1
  have hOwnR : (recOf c (wm[1]'(by omega)).key).owner = (wm[2]'(by omega)).key := hQ.2.2.2.2.1
  have hLocEq : vaultWithdrawLocal c wm sg ix pid hLen =
      .seq (Contract.words (wm[0]'(by omega)).key fs₁) (Contract.words (wm[1]'(by omega)).key fs₂) := by
    unfold vaultWithdrawLocal Query.CpiUpdate2.localModel
    rw [hEv]
    rfl
  have hW1 : fs₁ = [(PvOff.totalPendingShares, plan.newVaultPend), (PvOff.totalShares, plan.newTotSh)] :=
    hFs1.symm
  have hW2 : fs₂ = [(PvRecOff.cumShareSlots, plan.newCum), (PvRecOff.lastAccrualSlot, c.slot),
      (PvRecOff.shares, plan.newRecSh), (PvRecOff.minShares, plan.newMin),
      (PvRecOff.pendingWithdrawShares, plan.newRecPend), (PvRecOff.withdrawRequestSlot, plan.newReqSlot),
      (PvRecOff.withdrawUnlockSlot, plan.newUnlock), (PvRecOff.exitCapPayout, plan.newExitCap)] :=
    hFs2.symm
  have hSzPatch (ba : ByteArray) (off : Nat) (v : UInt64) : (patch ba off (u64ToLeBytes v)).size = ba.size :=
    patch_size ..
  have hAppV : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[0]'(by omega)).key =
      (Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty (wm[0]'(by omega)).key := by
    rw [hLocEq]
    exact words_apply_other _ _ _ _ hNeVR
  have hAppR : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[1]'(by omega)).key =
      (Contract.words (wm[1]'(by omega)).key fs₂).apply c.acctOrEmpty (wm[1]'(by omega)).key := by
    rw [hLocEq]
    have hOth := words_apply_other (wm[0]'(by omega)).key (wm[1]'(by omega)).key fs₁ c.acctOrEmpty hNeVR.symm
    change Contract.apply (Contract.words (wm[1]'(by omega)).key fs₂)
      ((Contract.words (wm[0]'(by omega)).key fs₁).apply c.acctOrEmpty) (wm[1]'(by omega)).key = _
    rw [hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte, hOth]
  have hFitV (off : UInt64) (h : off.toNat + 8 ≤ PvOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvOff.size.toNat) : off.toNat + 8 ≤ ba.size := by
    rw [hB]
    exact h
  have hFitR (off : UInt64) (h : off.toNat + 8 ≤ PvRecOff.size.toNat) (ba : ByteArray)
      (hB : ba.size = PvRecOff.size.toNat) : off.toNat + 8 ≤ ba.size := by
    rw [hB]
    exact h
  refine ⟨fun x => ?_, hSafe.2.1, hSafe.2.2.2.2.1, hSzV, hSzR, hSzP, hOwnR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLocEq]
    simp only [Contract.apply, Contract.words_lamports]
  · rw [hAppV, hW1]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ (by rw [hSzPatch, hSzV]))
  · rw [hAppV, hW1]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [byteArrayReadU64_patch_disjoint (hFitV _ (by decide) _ (by rw [hSzPatch, hSzV])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitV _ (by decide) _ hSzV)
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    iterate 5 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    iterate 3 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    rw [← hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    iterate 7 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ hSzR)
  · rw [hAppR, hW2]
    simp only [Contract.words, Contract.apply, ↓reduceIte]
    iterate 6 rw [byteArrayReadU64_patch_disjoint (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR])) (by decide)]
    exact Contract.byteArrayReadU64_patch_u64 (hFitR _ (by decide) _ (by simp only [hSzPatch, hSzR]))

private theorem live_of_data_pos {c : Chain} {k : Pubkey} (funded : LedgerFunds c)
    (hsz : 0 < (c.acctOrEmpty k).data.size) : (c.acctOrEmpty k).lamports ≠ 0 := by
  cases ha : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, ha] at hsz
  | some a =>
    simpa [Chain.acctOrEmpty, ha] using funded.live k a ha

private theorem splOwner_patch_64 (a : ChainAcct) (v : UInt64) (hSz : a.data.size = 165) :
    ({ a with data := patch a.data 64 (u64ToLeBytes v) } : ChainAcct).splOwner = a.splOwner := by
  simp only [ChainAcct.splOwner, byteArrayReadPubkey]
  have hF (off : Nat) (h : off + 8 ≤ 64) :
      byteArrayReadU64 (patch a.data 64 (u64ToLeBytes v)) off = byteArrayReadU64 a.data off :=
    byteArrayReadU64_patch_disjoint (by
      rw [hSz]
      omega) (Or.inl h)
  simp only [hF 32 (by decide), hF 40 (by decide), hF 48 (by decide), hF 56 (by decide)]

/-- Full 7-effect settlement theorem for positive-payout partial `WithdrawVault` (`#200`, `#230`),
    covering BOTH idle (`m = 0`, via `collatFresh_of_idle`) and open (`0 < m ≤ 8`) portfolios
    strictly from pre-state `VaultCoreLedger` + `VaultClockWitness` facts (zero `Admitted`,
    `CalleeFunds`, post-call `ExitGate`, or `CoreRely` premises):
    1. Vault `totalShares` and `totalPending` debit cleanly.
    2. Receipt `shares`, `pending`, `cum`, and `lastAccrual` update cleanly.
    3. Core DEX `totalCapital` and `vaultBalance` debit `pay`, and `vaultPfl.capital` debits `pay`.
    4. DEX-vault SPL balance debits `pay`, and recipient SPL balance credits `pay` (in both
       `UInt64` and exact `Nat`), tied to `dest.splOwner = owner = receipt.owner`.
    5. `LedgerFunds` is preserved (`CpiUpdate2.ledger_cpi`) and every third-party owner outside
       `{pid, core, splTokenProgId}` satisfies `Contract.Protects` (`CpiUpdate2.protects_cpi`). -/
theorem withdrawVault_cpi_settled
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3)
    (en : (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty)
    {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (funded : LedgerFunds c)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (clk : VaultClockWitness S (linkedCore reg (d + 1) fb (caller :: stack) linked) linked STACK_MEM_HI)
    (hPidTok : pid ≠ splTokenProgId) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
    let c' := executeChainTxn c pid prog wm sg ix
    let vault := (wm[0]'(by omega)).key
    let receipt := (wm[1]'(by omega)).key
    let owner := (wm[2]'(by omega)).key
    let dest := (wm[3]'(by omega)).key
    let dex := (wm[4]'(by omega)).key
    let pfl := (wm[5]'(by omega)).key
    let dexVault := (wm[8]'(by omega)).key
    let core := (wm[10]'(by omega)).key
    Contract.succeeded
      (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) = true ∧
    c'.accts = (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c ∧
    (vaultOf c' vault).totalShares = (vaultOf c vault).totalShares - ixReq ix ∧
    (vaultOf c' vault).totalPending = (vaultOf c vault).totalPending -
      (if ixReq ix ≥ (recOf c receipt).pending then (recOf c receipt).pending else ixReq ix) ∧
    (recOf c' receipt).shares = (recOf c receipt).shares - ixReq ix ∧
    (recOf c' receipt).pending =
      (if ixReq ix ≥ (recOf c receipt).pending then 0 else (recOf c receipt).pending - ixReq ix) ∧
    (recOf c' receipt).cum = pvAccrueCum (recOf c receipt).cum (recOf c receipt).shares
      (recOf c receipt).pending c.slot (recOf c receipt).lastAccrual ∧
    (recOf c' receipt).lastAccrual = c.slot ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.totalCapitalOff.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
    byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat =
      byteArrayReadU64 (c.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat - pay ∧
    (c'.acctOrEmpty dexVault).splAmount = (c.acctOrEmpty dexVault).splAmount - pay ∧
    (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay ∧
    (c'.acctOrEmpty dest).splAmount.toNat = (c.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
    (c'.acctOrEmpty dest).splOwner = owner ∧ (recOf c receipt).owner = owner ∧
    LedgerFunds c' ∧
    (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts) := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
  let c' := executeChainTxn c pid prog wm sg ix
  let vault := (wm[0]'(by omega)).key
  let receipt := (wm[1]'(by omega)).key
  let owner := (wm[2]'(by omega)).key
  let dest := (wm[3]'(by omega)).key
  let dex := (wm[4]'(by omega)).key
  let pfl := (wm[5]'(by omega)).key
  let auth := (wm[6]'(by omega)).key
  let mint := (wm[7]'(by omega)).key
  let dexVault := (wm[8]'(by omega)).key
  let core := (wm[10]'(by omega)).key
  have hCoreTok : core ≠ splTokenProgId := fun h => cfg.token (List.mem_cons.mpr (Or.inl h.symm))
  have hVal := withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clk
  have hRef := Contract.refines (prog := prog) (ix := ix) hVal
  have hEnLoc : (vaultWithdrawLocal c wm sg ix pid hLen).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
      (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr
      ((Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
        (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mp en)
  have hEnFull : (vaultWithdrawFull c wm sg ix pid hLenM pay).Enabled (vaultWithdrawPda pid core auth dexVault)
      ⟨pid, wm, sg⟩ c.acctOrEmpty :=
    ⟨hEnLoc, grants_and_body_enabled S hLenM en ledger⟩
  have hSucc : Contract.succeeded (prog ACC_MEM_LO (serializeTx c wm sg ix pid)) = true := hRef.1.mpr hEnFull
  have hAccts : c'.accts = (vaultWithdrawFull c wm sg ix pid hLenM pay).commit ⟨pid, wm, sg⟩ c := by
    have h2 := hRef.2
    rw [hSucc] at h2
    exact h2
  obtain ⟨hLocLam, hWrV, hWrR, hSzV, hSzR, hSzP, hOwnR, hVSh, hVPend, hRSh, hRPend, hRCum, hRLast⟩ :=
    local_burns_apply S hLenM en
  have hKn (i j : Nat) (hi : i < 11 + m) (hj : j < 11 + m) (hne : i ≠ j) :
      (wm[i]'(Nat.lt_of_lt_of_le hi hLenM)).key ≠ (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    prefix_key_ne S hLenM hi hj hne
  have hMidOther (j : Nat) (hj : j < 11 + m) (h0 : j ≠ 0) (h1 : j ≠ 1) :
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key =
        c.acctOrEmpty (wm[j]'(Nat.lt_of_lt_of_le hj hLenM)).key :=
    localModel_apply_other hLen en (hKn j 0 hj (by omega) h0) (hKn j 1 hj (by omega) h1)
  have hMidDex : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dex = c.acctOrEmpty dex :=
    hMidOther 4 (by omega) (by decide) (by decide)
  have hMidPfl : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty pfl = c.acctOrEmpty pfl :=
    hMidOther 5 (by omega) (by decide) (by decide)
  have hMidDV : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dexVault = c.acctOrEmpty dexVault :=
    hMidOther 8 (by omega) (by decide) (by decide)
  have hMidDst : (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dest = c.acctOrEmpty dest :=
    hMidOther 3 (by omega) (by decide) (by decide)
  have hFullLam (key : Pubkey) :
      ((vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty key).lamports =
        (c.acctOrEmpty key).lamports := by
    simp only [vaultWithdrawFull, coreCollatContract, Contract.apply, splTransfer_lamports, Contract.words_lamports]
    exact hLocLam key
  have hC'Acct (key : Pubkey) (hWr : metaIsWritable wm key = true) (hLive : (c.acctOrEmpty key).lamports ≠ 0) :
      c'.acctOrEmpty key = (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty key :=
    commit_acctOrEmpty_live hAccts hWr (hFullLam key) hLive
  have hLiveV : (c.acctOrEmpty vault).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzV]
    decide)
  have hLiveR : (c.acctOrEmpty receipt).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzR]
    decide)
  have hLiveDex : (c.acctOrEmpty dex).lamports ≠ 0 := live_of_data_pos funded (by
    rw [ledger.dexSize]
    decide)
  have hLivePfl : (c.acctOrEmpty pfl).lamports ≠ 0 := live_of_data_pos funded (by
    rw [hSzP]
    decide)
  have hLiveDV : (c.acctOrEmpty dexVault).lamports ≠ 0 :=
    live_of_data_pos funded (by
      rw [ledger.transfer.srcSize]
      decide)
  have hLiveDst : (c.acctOrEmpty dest).lamports ≠ 0 :=
    live_of_data_pos funded (by
      rw [ledger.transfer.dstSize]
      decide)
  have hEff := PromiseCoreDebitFwd.coreCollatContract_apply_effects
    (db := (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)
    (dex := dex) (pfl := pfl) (mint := mint) (vault := dexVault) (dst := dest) (amt := pay)
    (hMidDex.symm ▸ ledger.dexSize) (hMidPfl.symm ▸ hSzP)
    (hMidDV.symm ▸ ledger.transfer.srcSize) (hMidDst.symm ▸ ledger.transfer.dstSize)
    (hKn 4 5 (by omega) (by omega) (by decide)) (hKn 8 3 (by omega) (by omega) (by decide))
    (hKn 8 4 (by omega) (by omega) (by decide)) (hKn 8 5 (by omega) (by omega) (by decide))
    (hKn 3 4 (by omega) (by omega) (by decide)) (hKn 3 5 (by omega) (by omega) (by decide))
  have hFullVault : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty vault =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty vault :=
    hEff.2.2.2.2.2.2.2 vault
      (hKn 0 4 (by omega) (by omega) (by decide)) (hKn 0 5 (by omega) (by omega) (by decide))
      (hKn 0 8 (by omega) (by omega) (by decide)) (hKn 0 3 (by omega) (by omega) (by decide))
  have hFullRec : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty receipt =
      (vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty receipt :=
    hEff.2.2.2.2.2.2.2 receipt
      (hKn 1 4 (by omega) (by omega) (by decide)) (hKn 1 5 (by omega) (by omega) (by decide))
      (hKn 1 8 (by omega) (by omega) (by decide)) (hKn 1 3 (by omega) (by omega) (by decide))
  have hDestCredit : (c'.acctOrEmpty dest).splAmount = (c.acctOrEmpty dest).splAmount + pay := by
    rw [hC'Acct dest ledger.wrDest hLiveDst]
    exact hEff.2.2.2.2.2.2.1.trans (by rw [hMidDst])
  have hDestCreditNat : (c'.acctOrEmpty dest).splAmount.toNat =
      (c.acctOrEmpty dest).splAmount.toNat + pay.toNat := by
    rw [hDestCredit, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt ledger.transfer.credit
  let dW := Contract.words dex
    [(Dex.totalCapitalOff,
      byteArrayReadU64 ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dex).data
        Dex.totalCapitalOff.toNat - pay),
     (Dex.vaultBalanceOff,
      byteArrayReadU64 ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dex).data
        Dex.vaultBalanceOff.toNat - pay)]
  let pW := Contract.words pfl
    [(PortfolioHeader.capitalOff,
      byteArrayReadU64 ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty pfl).data
        PortfolioHeader.capitalOff.toNat - pay)]
  have hPreDV : pW.apply (dW.apply ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)) dexVault =
      c.acctOrEmpty dexVault := by
    rw [words_apply_other pfl dexVault _ _ (hKn 8 5 (by omega) (by omega) (by decide)),
      words_apply_other dex dexVault _ _ (hKn 8 4 (by omega) (by omega) (by decide)), hMidDV]
  have hPreDst : pW.apply (dW.apply ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)) dest =
      c.acctOrEmpty dest := by
    rw [words_apply_other pfl dest _ _ (hKn 3 5 (by omega) (by omega) (by decide)),
      words_apply_other dex dest _ _ (hKn 3 4 (by omega) (by omega) (by decide)), hMidDst]
  have hDestOwn : (c'.acctOrEmpty dest).splOwner = owner := by
    rw [hC'Acct dest ledger.wrDest hLiveDst]
    have hEqDst : (vaultWithdrawFull c wm sg ix pid hLenM pay).apply c.acctOrEmpty dest =
        { c.acctOrEmpty dest with
          data := patch (c.acctOrEmpty dest).data 64 (u64ToLeBytes ((c.acctOrEmpty dest).splAmount + pay)) } := by
      change (Contract.words dest
        [(64, ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dest).splAmount + pay)]).apply
        ((Contract.words dexVault
          [(64, ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty dexVault).splAmount - pay)]).apply
          (pW.apply (dW.apply ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)))) dest = _
      have hNe38 : dest ≠ dexVault := hKn 3 8 (by omega) (by omega) (by decide)
      simp only [Contract.words, Contract.apply, hNe38, hPreDst, hMidDst, ↓reduceIte]
      rfl
    rw [hEqDst]
    exact (splOwner_patch_64 _ _ ledger.transfer.dstSize).trans ledger.destOwner
  have hSafeBody : (coreCollatContract dex pfl mint dexVault dest
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) pay).SplNativeSafe
      (coreCollatScope core dex pfl auth dest mint dexVault (wm[9]'(by omega)).key (vaultTrailKeys hLenM))
      ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty) := by
    refine .seq (.foreign ⟨hCoreTok, hCoreTok, hCoreTok⟩)
      (.seq (.foreign ⟨hCoreTok, hCoreTok⟩) (.invoke ?_))
    have hSplEq : Contract.splTransfer ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)
          dexVault dest pay =
        Contract.splTransfer (pW.apply (dW.apply ((vaultWithdrawLocal c wm sg ix pid hLen).apply c.acctOrEmpty)))
          dexVault dest pay := by
      simp only [Contract.splTransfer, hMidDV, hMidDst, hPreDV, hPreDst]
    rw [hSplEq]
    exact Contract.splTransfer_splNativeSafe
      (by
        intro hNat
        rw [hPreDV] at hNat
        have hN := hNat.2.2
        rw [ledger.transfer.srcNative] at hN
        exact absurd hN (by decide))
      (by
        intro hNat
        rw [hPreDst] at hNat
        have hN := hNat.2.2
        rw [ledger.transfer.dstNative] at hN
        exact absurd hN (by decide))
  have hLedger : LedgerFunds c' :=
    (withdrawAction (UInt64.ofNat wm.length)).ledger_cpi (prog := prog) (withdrawVaultIndex hLen) c.slot
      hVal hPidTok hSafeBody funded
  have hProt : ∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
      Contract.Protects foreignOwner c c'.accts := fun foreignOwner hP hC hT =>
    (withdrawAction (UInt64.ofNat wm.length)).protects_cpi (owner := foreignOwner) (prog := prog)
      (withdrawVaultIndex hLen) c.slot hVal hP (PromiseCoreDebitFwd.coreCollatContract_foreign hC hT) funded
  refine ⟨hSucc, hAccts, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDestCredit, hDestCreditNat, hDestOwn, hOwnR,
    hLedger, hProt⟩
  · show byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalShares.toNat = _
    rw [(hC'Acct vault hWrV hLiveV).trans hFullVault]
    exact hVSh
  · show byteArrayReadU64 (c'.acctOrEmpty vault).data PvOff.totalPendingShares.toNat = _
    rw [(hC'Acct vault hWrV hLiveV).trans hFullVault]
    exact hVPend
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.shares.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRSh
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.pendingWithdrawShares.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRPend
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.cumShareSlots.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRCum
  · show byteArrayReadU64 (c'.acctOrEmpty receipt).data PvRecOff.lastAccrualSlot.toNat = _
    rw [(hC'Acct receipt hWrR hLiveR).trans hFullRec]
    exact hRLast
  · rw [hC'Acct dex ledger.wrDex hLiveDex]
    exact hEff.1.trans (by rw [hMidDex])
  · rw [hC'Acct dex ledger.wrDex hLiveDex]
    exact hEff.2.1.trans (by rw [hMidDex])
  · rw [hC'Acct pfl ledger.wrPfl hLivePfl]
    exact hEff.2.2.1.trans (by rw [hMidPfl])
  · rw [hC'Acct dexVault ledger.wrDexVault hLiveDV]
    exact hEff.2.2.2.2.2.1.trans (by rw [hMidDV])

/-- Certified-ELF lift for positive-payout partial `WithdrawVault` (`#230`) via `HandlerCertified`:
    at the actual entry stack `sp`, the pinned `percolator_vault.so` binary realizes `vaultWithdrawFull`
    deterministically and without trapping, committing the exact two-level CPI database. -/
theorem withdrawVault_cpi_checked
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (tag : byteArrayRead ix 0 = 3) {pay : UInt64} (posPay : 0 < pay)
    (hPayEq : pay = vaultWithdrawPayout c (wm[0]'(by omega)).key (wm[1]'(by omega)).key (wm[5]'(by omega)).key ix)
    (hPartial : ixReq ix < (recOf c (wm[1]'(by omega)).key).shares)
    (ledger : VaultCoreLedger S hLenM stack linked pay)
    (cfg : Registered (wm[10]'(by omega)).key reg fb caller stack)
    (member : pubkeyToBytes (wm[10]'(by omega)).key ∈ linked)
    (art : CheckedArtifact expectedElfSize expectedSha256Hex) {lowerPriv : Input → Ptr → Prop}
    {inp : Input} {sp : UInt64} (ptr : inp.ptr = ACC_MEM_LO)
    (clkSp : VaultClockWitness S (linkedCore reg (d + 1) fb (caller :: stack) linked) linked sp)
    (clkHi : VaultClockWitness S (linkedCore reg (d + 1) fb (caller :: stack) linked) linked STACK_MEM_HI)
    (obs : CheckedCursorRuntimeObligations art PercolatorVault.dispatch lowerPriv inp
      (swapCpi (linkedCore reg (d + 1) fb (caller :: stack) linked) linked (vEntry S sp))) :
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    Contract.CheckedResult art inp (vaultWithdrawFull c wm sg ix pid hLenM pay)
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c ∧
    ∀ z, MachineHalts art.result.insns art.result.optProg.rodata inp z →
      (z.retCode == 0) = Contract.succeeded
        (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi c wm sg ix pid runtime linked)) ∧
      Contract.machineAccounts c ⟨pid, wm, sg⟩ z =
        (executeChainTxn c pid (fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s)) wm sg ix).accts := by
  let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
  have hValSp := withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clkSp
  have hValHi := withdrawVault_cpi_validates (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S hLenM tag posPay hPayEq hPartial ledger cfg member clkHi
  have hChecked : Contract.CheckedResult art inp (vaultWithdrawFull c wm sg ix pid hLenM pay)
      (vaultWithdrawPda pid (wm[10]'(by omega)).key (wm[6]'(by omega)).key (wm[8]'(by omega)).key)
      ⟨pid, wm, sg⟩ c := by
    refine Contract.Validates.checked_result art (.inl obs) S.slots.hB ?_
    rw [ptr]
    exact hValSp
  have hModel := Contract.refines (prog := fun p s => PercolatorVault.dispatch p (swapCpi runtime linked s))
    (ix := ix) hValHi
  exact ⟨hChecked, fun _ halt => hChecked.agrees hModel halt⟩

/-- Static pre-state local checks for `WithdrawVault` excluding the delayed-queue obligations
    (`0 < pending`, `burnSh ≤ pending`, `unlock ≤ slot`, `burnSh ≤ shares`) that
    `vault_request_matures_after_delay` establishes from a committed `RequestWithdrawVault`. -/
structure VaultWithdrawBase (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (hLen : 11 ≤ wm.length) : Prop where
  ixLen : 9 ≤ ix.size
  signed : (wm[2]'(by omega)).key ∈ sg
  wrVault : metaIsWritable wm (wm[0]'(by omega)).key = true
  wrRec : metaIsWritable wm (wm[1]'(by omega)).key = true
  wrOwner : metaIsWritable wm (wm[2]'(by omega)).key = true
  vaultOwner : (c.acctOrEmpty (wm[0]'(by omega)).key).owner = pid
  vaultSize : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat
  vaultMagic : (vaultOf c (wm[0]'(by omega)).key).magic = MAGIC_PVAULT
  vaultPerc : (vaultOf c (wm[0]'(by omega)).key).percProg = (wm[10]'(by omega)).key
  vaultDex : byteArrayReadPubkey (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.dex.toNat =
    (wm[4]'(by omega)).key
  tokProg : (wm[9]'(by omega)).key = splTokenProgId ∨ (wm[9]'(by omega)).key = splToken2022ProgId
  recOwner : (c.acctOrEmpty (wm[1]'(by omega)).key).owner = pid
  recSize : (c.acctOrEmpty (wm[1]'(by omega)).key).data.size = PvRecOff.size.toNat
  recMagic : (recOf c (wm[1]'(by omega)).key).magic = MAGIC_PVREC
  recVault : (recOf c (wm[1]'(by omega)).key).vault = (wm[0]'(by omega)).key
  recHolder : (recOf c (wm[1]'(by omega)).key).owner = (wm[2]'(by omega)).key
  vaultPfl : (vaultOf c (wm[0]'(by omega)).key).portfolio = (wm[5]'(by omega)).key
  pflOwner : (c.acctOrEmpty (wm[5]'(by omega)).key).owner = (wm[10]'(by omega)).key
  pflSize : (c.acctOrEmpty (wm[5]'(by omega)).key).data.size = PflOff.size.toNat
  pflMagic : (pflOf c (wm[5]'(by omega)).key).magic = MAGIC_PORTFOLIO
  lockupFit : (recOf c (wm[1]'(by omega)).key).lastDeposit.toNat +
    (byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat).toNat < 2 ^ 64
  lockupDone : (recOf c (wm[1]'(by omega)).key).lastDeposit +
    byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat ≤ c.slot
  sameSlotOk : (pflOf c (wm[5]'(by omega)).key).totalIm = 0 ∨
    (recOf c (wm[1]'(by omega)).key).lastDeposit < c.slot
  pendCover : (if ixReq ix ≥ (recOf c (wm[1]'(by omega)).key).pending
      then (recOf c (wm[1]'(by omega)).key).pending else ixReq ix) ≤
    (vaultOf c (wm[0]'(by omega)).key).totalPending
  burnPos : 0 < ixReq ix
  totCover : (recOf c (wm[1]'(by omega)).key).shares ≤ (vaultOf c (wm[0]'(by omega)).key).totalShares
  deadKeep : DEAD_PV_SHARES ≤ (vaultOf c (wm[0]'(by omega)).key).totalShares - ixReq ix
  capFit : (pflOf c (wm[5]'(by omega)).key).capital.toNat +
    (pflOf c (wm[5]'(by omega)).key).totalLockedMm.toNat < 2 ^ 64
  liveFit : (ixReq ix).toNat *
      ((pflOf c (wm[5]'(by omega)).key).capital + (pflOf c (wm[5]'(by omega)).key).totalLockedMm).toNat /
      (vaultOf c (wm[0]'(by omega)).key).totalShares.toNat < 2 ^ 64
  capQuotFit :
    let needCap := pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
      (recOf c (wm[1]'(by omega)).key).shares (ixReq ix) (recOf c (wm[1]'(by omega)).key).pending
    (if needCap != 0 then ixReq ix else (0 : UInt64)).toNat * (recOf c (wm[1]'(by omega)).key).exitCap.toNat /
      (if needCap != 0 then (recOf c (wm[1]'(by omega)).key).pending else (1 : UInt64)).toNat < 2 ^ 64

/-- Pre-state enablement of `vaultWithdrawLocal` from `VaultWithdrawBase` plus distinctness and
    delayed-queue checks. -/
theorem vaultWithdrawLocal_enabled_of_base
    (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (base : VaultWithdrawBase c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM))
    (hBurnLeSh : ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).shares)
    (hDelayOk : (vaultOf c (wm[0]'(by omega)).key).delay = 0 ∨
      ((0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending ∧
       ixReq ix ≤ (recOf c (wm[1]'(by omega)).key).pending ∧
       (recOf c (wm[1]'(by omega)).key).unlock ≤ c.slot)) :
    (vaultWithdrawLocal c wm sg ix pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty := by
  let hLen : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  apply (Query.CpiUpdate2.localModel_enabled (withdrawAction (UInt64.ofNat wm.length)) (withdrawVault_safe _)
    (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawVaultIndex hLen) c.slot).mpr
  have hNeVR : (wm[0]'(by omega)).key ≠ (wm[1]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hNeRO : (wm[1]'(by omega)).key ≠ (wm[2]'(by omega)).key :=
    prefix_key_ne S hLenM (by omega) (by omega) (by decide)
  have hTotPos : (vaultOf c (wm[0]'(by omega)).key).totalShares ≠ 0 := by
    intro h0
    have h1 := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hBurnLeSh base.totCover)
    have h2 := UInt64.lt_iff_toNat_lt.mp base.burnPos
    have h3 : (vaultOf c (wm[0]'(by omega)).key).totalShares.toNat = 0 := congrArg UInt64.toNat h0
    omega
  have hPendDenPos : (if pvNeedCap (vaultOf c (wm[0]'(by omega)).key).delay
      (recOf c (wm[1]'(by omega)).key).shares (ixReq ix) (recOf c (wm[1]'(by omega)).key).pending != 0
      then (recOf c (wm[1]'(by omega)).key).pending else (1 : UInt64)) ≠ 0 := by
    split
    · rename_i hNeed
      have hPPos : (0 : UInt64) < (recOf c (wm[1]'(by omega)).key).pending := by
        by_cases hD : (vaultOf c (wm[0]'(by omega)).key).delay > 0
        · rcases hDelayOk with hD0 | ⟨hPos, _, _⟩
          · exfalso
            rw [hD0] at hD
            exact absurd hD (by decide)
          · exact hPos
        · unfold pvNeedCap at hNeed
          simp only [hD, ↓reduceIte] at hNeed
          split at hNeed
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            exact hCond.1.2
          · exact absurd hNeed (by decide)
      intro h0
      have hLt := UInt64.lt_iff_toNat_lt.mp hPPos
      have hZ : (recOf c (wm[1]'(by omega)).key).pending.toNat = 0 := congrArg UInt64.toNat h0
      omega
    · decide
  let rd : WithdrawRead :=
    ⟨ixReq ix,
     byteArrayReadU64 (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.lockupSlots.toNat,
     (vaultOf c (wm[0]'(by omega)).key).totalPending,
     (vaultOf c (wm[0]'(by omega)).key).totalShares,
     (vaultOf c (wm[0]'(by omega)).key).delay,
     byteArrayRead (c.acctOrEmpty (wm[0]'(by omega)).key).data PvOff.pdaBump.toNat,
     (recOf c (wm[1]'(by omega)).key).lastDeposit,
     (recOf c (wm[1]'(by omega)).key).pending,
     (recOf c (wm[1]'(by omega)).key).shares,
     (recOf c (wm[1]'(by omega)).key).unlock,
     (recOf c (wm[1]'(by omega)).key).requestSlot,
     (recOf c (wm[1]'(by omega)).key).exitCap,
     (recOf c (wm[1]'(by omega)).key).minShares,
     (recOf c (wm[1]'(by omega)).key).lastAccrual,
     (recOf c (wm[1]'(by omega)).key).cum,
     (pflOf c (wm[5]'(by omega)).key).totalIm,
     (pflOf c (wm[5]'(by omega)).key).capital,
     (pflOf c (wm[5]'(by omega)).key).totalLockedMm⟩
  let pendDec := if rd.burnSh ≥ rd.pendingSh then rd.pendingSh else rd.burnSh
  let newVaultPend := rd.curPend - pendDec
  let cap := rd.freeCap + rd.lockedMm
  let livePayout := proRata rd.burnSh cap rd.totSh
  let needCap := pvNeedCap rd.delay rd.curSh rd.burnSh rd.pendingSh
  let capNum := if needCap != 0 then rd.burnSh else 0
  let capDen := if needCap != 0 then rd.pendingSh else 1
  let usedCap := proRata capNum rd.exitCap capDen
  let payout := if rd.delay > 0 then (if livePayout ≤ usedCap then livePayout else usedCap) else livePayout
  let plan := mkWithdrawPlan rd c.slot newVaultPend payout usedCap
  refine ⟨(rd, plan, (withdrawVaultWrites rd c.slot plan).words, (withdrawReceiptWrites rd c.slot plan).words),
    (Query.CpiUpdate2.eval_ok ..).mpr ⟨base.ixLen, ?_, ?_, rfl, rfl⟩⟩
  · svm_query_ok [withdrawAction, withdrawQuery, pvCheckTokenProg]
    refine ⟨decide_eq_true base.signed, base.wrVault, base.wrRec, base.wrOwner,
      by simp only [Query.inputs, withdrawVaultIndex, hNeVR, decide_false, Bool.not_false],
      by simp only [Query.inputs, withdrawVaultIndex, hNeRO, decide_false, Bool.not_false],
      ⟨decide_eq_true base.vaultOwner, congrArg UInt64.ofNat base.vaultSize, base.vaultMagic⟩,
      decide_eq_true base.vaultPerc.symm, decide_eq_true base.vaultDex.symm,
      base.tokProg, decide_eq_true base.recOwner, congrArg UInt64.ofNat base.recSize, base.recMagic,
      decide_eq_true base.recVault, decide_eq_true base.recHolder, decide_eq_true base.vaultPfl.symm,
      decide_eq_true base.pflOwner, congrArg UInt64.ofNat base.pflSize, base.pflMagic, rfl⟩
  · dsimp only [withdrawAction, withdrawCompute, withdrawComputeSpec]
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_pure, Query.exists_unit]
    have hSame : (rd.preIm == 0 || decide (c.slot > rd.lastDepSlot)) = true := by
      rcases base.sameSlotOk with h0 | hLt
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hLt))
    have hDelay1 : (rd.delay == 0 || decide (rd.pendingSh > 0)) = true := by
      rcases hDelayOk with h0 | ⟨hPos, _, _⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hPos))
    have hDelay2 : (rd.delay == 0 || decide (rd.burnSh ≤ rd.pendingSh)) = true := by
      rcases hDelayOk with h0 | ⟨_, hLe, _⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hLe))
    have hDelay3 : (rd.delay == 0 || decide (c.slot ≥ rd.unlockSlot)) = true := by
      rcases hDelayOk with h0 | ⟨_, _, hMat⟩
      · exact (Bool.or_eq_true _ _).mpr (Or.inl (beq_iff_eq.mpr h0))
      · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hMat))
    have hReq (b : Bool) (e : UInt64) (hb : b = true) : (Query.Scalar.require b e).eval = .ok () := by
      simp only [Query.Scalar.require, hb, ↓reduceIte]
    refine ⟨rd.lastDepSlot + rd.lockup, ?_, hReq _ _ (decide_eq_true base.lockupDone), hReq _ _ hSame,
      newVaultPend, ?_, hReq _ _ ?_, cap, ?_, livePayout, ?_,
      hReq _ _ hDelay1, hReq _ _ hDelay2, hReq _ _ hDelay3, usedCap, ?_, rfl⟩
    · simp only [Query.Scalar.add, rd, base.lockupFit, ↓reduceIte]
    · simp only [Query.Scalar.sub, pendDec, newVaultPend, rd, base.pendCover, ↓reduceIte]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨base.burnPos, hBurnLeSh⟩, base.totCover⟩, base.deadKeep⟩
    · simp only [Query.Scalar.add, cap, rd, base.capFit, ↓reduceIte]
    · dsimp only [Query.Scalar.mulDiv, livePayout, proRata, cap, rd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hTotPos, base.liveFit⟩)]
      rfl
    · dsimp only [Query.Scalar.mulDiv, usedCap, proRata, capNum, capDen, needCap, rd]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hPendDenPos, base.capQuotFit⟩)]
      rfl

/-- End-to-end delayed vault settlement from pre-state ledger facts (`#230`):
    composes Op 5 (`RequestWithdrawVault`, via `vault_request_matures_after_delay`), monotonic
    cooldown wait (`advanceSlot`), and matured positive-payout partial Op 3 (`WithdrawVault`, via
    `withdrawVault_cpi_settled`), deriving the receipt's pending shares, unlock slot, and share
    cover directly from the committed request ticket with zero `Admitted`, `CalleeFunds`, post-call
    `ExitGate`, or `CoreRely` premises. -/
theorem delayed_settlement_of_ledger
    {P : AgavePolicy} {c : Chain} {vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
    {ixReq0 : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) [owner] ixReq0 pid)
    (signed : P.Signed [owner])
    (fundedReq : Funded c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)))
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false
        (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tagReq : byteArrayRead ixReq0 0 = 5) (lenReq : 9 ≤ ixReq0.size)
    (posReq : 0 < ixReq ixReq0) (leReq : ixReq ixReq0 ≤ (recOf c receipt).shares)
    (totReq : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (deadReq : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ixReq0)
    (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ixReq0).toNat < 2 ^ 64) :
    let RM := exitMetas vault receipt owner false (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
    let ticket := requested c vault pfl ixReq0 (recOf c receipt)
    let runtime := linkedCore reg (d + 1) fb (caller :: stack) linked
    ∃ t next, ExitStep P pid PercolatorVault.dispatch S exitD t ∧
      next = advanceSlot (commitTx c RM [owner] t) (c.slot + (vaultOf c vault).delay) ∧
      c.slot.toNat ≤ next.slot.toNat ∧
      recOf next receipt = ticket ∧
      0 < (recOf next receipt).pending ∧
      (recOf next receipt).unlock ≤ next.slot ∧
      ∀ {m : Nat} {wm : List TxAccMeta} {sg : List Pubkey} {ixW : ByteArray}
        (S2 : Prefix (11 + m) next wm sg ixW pid) (hLenM : 11 + m ≤ wm.length),
        let prog : Ptr → SolanaM Unit := fun ptr s => PercolatorVault.dispatch ptr (swapCpi runtime linked s)
        let c' := executeChainTxn next pid prog wm sg ixW
        let dest := (wm[3]'(by omega)).key
        let dex := (wm[4]'(by omega)).key
        let dexVault := (wm[8]'(by omega)).key
        let core := (wm[10]'(by omega)).key
        let pay := vaultWithdrawPayout next vault receipt pfl ixW
        (wm[0]'(by omega)).key = vault →
        (wm[1]'(by omega)).key = receipt →
        (wm[2]'(by omega)).key = owner →
        (wm[5]'(by omega)).key = pfl →
        byteArrayRead ixW 0 = 3 →
        VaultWithdrawBase next wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM) →
        ixReq ixW ≤ ixReq ixReq0 →
        ixReq ixW < (recOf next receipt).shares →
        0 < pay →
        LedgerFunds next →
        VaultCoreLedger S2 hLenM stack linked pay →
        Registered core reg fb caller stack →
        pubkeyToBytes core ∈ linked →
        VaultClockWitness S2 runtime linked STACK_MEM_HI →
        pid ≠ splTokenProgId →
        Contract.succeeded
          (PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithLinkedCpi next wm sg ixW pid runtime linked)) = true ∧
        c'.accts = (vaultWithdrawFull next wm sg ixW pid hLenM pay).commit ⟨pid, wm, sg⟩ next ∧
        (vaultOf c' vault).totalShares = (vaultOf next vault).totalShares - ixReq ixW ∧
        (vaultOf c' vault).totalPending = (vaultOf next vault).totalPending -
          (if ixReq ixW ≥ (recOf next receipt).pending then (recOf next receipt).pending else ixReq ixW) ∧
        (recOf c' receipt).shares = (recOf next receipt).shares - ixReq ixW ∧
        (recOf c' receipt).pending =
          (if ixReq ixW ≥ (recOf next receipt).pending then 0 else (recOf next receipt).pending - ixReq ixW) ∧
        (recOf c' receipt).cum = pvAccrueCum (recOf next receipt).cum (recOf next receipt).shares
          (recOf next receipt).pending next.slot (recOf next receipt).lastAccrual ∧
        (recOf c' receipt).lastAccrual = next.slot ∧
        byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.totalCapitalOff.toNat =
          byteArrayReadU64 (next.acctOrEmpty dex).data Dex.totalCapitalOff.toNat - pay ∧
        byteArrayReadU64 (c'.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat =
          byteArrayReadU64 (next.acctOrEmpty dex).data Dex.vaultBalanceOff.toNat - pay ∧
        byteArrayReadU64 (c'.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat =
          byteArrayReadU64 (next.acctOrEmpty pfl).data PortfolioHeader.capitalOff.toNat - pay ∧
        (c'.acctOrEmpty dexVault).splAmount = (next.acctOrEmpty dexVault).splAmount - pay ∧
        (c'.acctOrEmpty dest).splAmount = (next.acctOrEmpty dest).splAmount + pay ∧
        (c'.acctOrEmpty dest).splAmount.toNat = (next.acctOrEmpty dest).splAmount.toNat + pay.toNat ∧
        (c'.acctOrEmpty dest).splOwner = owner ∧ (recOf next receipt).owner = owner ∧
        LedgerFunds c' ∧
        (∀ foreignOwner, pid ≠ foreignOwner → core ≠ foreignOwner → splTokenProgId ≠ foreignOwner →
          Contract.Protects foreignOwner next c'.accts) := by
  intro RM ticket runtime
  obtain ⟨t, next, step, wait, later, stored, hPendPos, hMature⟩ :=
    vault_request_matures_after_delay S signed fundedReq R N F navFit tagReq lenReq posReq leReq totReq
      deadReq idle due fitPend
  refine ⟨t, next, step, wait, later, stored, hPendPos, hMature, ?_⟩
  intro m wm sg ixW S2 hLenM prog c' dest dex dexVault core pay hV hR hO hP tagW base hBurnLeReq
    hPartial hPayPos funded ledger cfg member clk hPidTok
  have hPendEq : (recOf next receipt).pending = ixReq ixReq0 := by
    rw [stored]
    rfl
  have hBurnLePend : ixReq ixW ≤ (recOf next (wm[1]'(by omega)).key).pending := by
    rw [hR, hPendEq]
    exact hBurnLeReq
  have hEn : (vaultWithdrawLocal next wm sg ixW pid (Nat.le_trans (Nat.le_add_right 11 m) hLenM)).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ next.acctOrEmpty :=
    vaultWithdrawLocal_enabled_of_base S2 hLenM base (UInt64.le_of_lt (hR.symm ▸ hPartial))
      (Or.inr ⟨hR.symm ▸ hPendPos, hBurnLePend, hR.symm ▸ hMature⟩)
  have hPayEq : pay = vaultWithdrawPayout next (wm[0]'(by omega)).key (wm[1]'(by omega)).key
      (wm[5]'(by omega)).key ixW := by
    rw [hV, hR, hP]
  have hSet := withdrawVault_cpi_settled (reg := reg) (d := d) (fb := fb) (linked := linked)
    (caller := caller) (stack := stack) S2 hLenM tagW hEn hPayPos hPayEq (hR.symm ▸ hPartial)
    funded ledger cfg member clk hPidTok
  simpa only [hV, hR, hO, hP] using hSet

end VerifyCpiCore

end WithdrawVaultCpi

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultPayFwd.")
end Percolator.Verify.PromiseVaultPayFwd
