import Percolator.Core.Audit.Core
import Percolator.Core.Proofs.Withdraw
import Percolator.Verify.RefineWindDown
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Core.Proofs.Core

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch`:
1. `VerifiedHandler` extractors (`bounded`, `safe`, `verify_prefix`) for
   `startWindDownHandler` (Op 14), `clearMatcherHandler` (Op 22 clear), and
   `bindMatcherHandler` (Op 22 bind).
2. Direct refinement of `startWindDownHandler` to REAL `Percolator.Core.dispatch`.
3. Proofs of all 4 user promises and 4 concrete existential (`∃`) non-vacuity
   witnesses (`audit_complete : Percolator.Core.Audit.AllPromises`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. `VerifiedHandler` Bounds, Safety & `verify_prefix` Extractors -/

private theorem marketSpec_wf {ι : Type} : (marketSpec (ι := ι)).WellFormed := by
  unfold marketSpec AccountSpec.WellFormed
  simp only
  decide

private theorem portfolioSpec_wf {ι : Type} : (portfolioSpec (ι := ι)).WellFormed := by
  unfold portfolioSpec AccountSpec.WellFormed
  simp only
  decide

private theorem signerSpec_wf {ι : Type} : (signerSpec (ι := ι)).WellFormed := by
  unfold signerSpec AccountSpec.WellFormed
  simp only
  decide

theorem startWindDown_bounded : startWindDownHandler.toUpdate.Bounded := by
  refine startWindDownHandler.bounded (fun p hp => by
    simp only [startWindDownHandler, List.mem_singleton] at hp
    rw [hp]
    exact marketSpec_wf) ?_
  intro x _ hSat _
  have hM := hSat (0, marketSpec) (by simp [startWindDownHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hM.fits (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => ⟨hM.fits (by decide) (by decide),
    fun _ _ => ⟨hM.fits (by decide) (by decide),
    fun _ _ => ⟨hM.fits (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

theorem startWindDown_safe : startWindDownHandler.toUpdate.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

theorem startWindDown_verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix 1 c ms sg ix pid)
    (hLen : 1 ≤ ms.length) (sp : UInt64) {clock : SolanaM UInt64} {slot : UInt64} {w : SvmState}
    (time : TxExecState (fun _ => False) clock { S.slots.sPre with stackSp := sp } slot w) :
    let idx := prefixIndex 1 hLen
    let i := idx startWindDownHandler.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (startWindDownHandler.model x slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp }
      (startWindDownHandler.entry clock PErr.aliasedAccounts ACC_MEM_LO)
      (dirtyData S.slots [i])
      (startWindDownHandler.toUpdate.Written x slot (S.slots.dataPtr i) S.slots.sPre) :=
  startWindDownHandler.verify_prefix startWindDown_safe startWindDown_bounded S
    PErr.aliasedAccounts sp slot hLen time

theorem clearMatcher_bounded : clearMatcherHandler.toUpdate.Bounded := by
  refine clearMatcherHandler.bounded (fun p hp => by
    simp only [clearMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact portfolioSpec_wf
    · exact signerSpec_wf) ?_
  intro x _ hSat _
  have hP := hSat (0, portfolioSpec) (by simp [clearMatcherHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hP.fits (by decide) (by decide), trivial⟩,
    fun _ _ => trivial⟩⟩⟩

theorem clearMatcher_safe : clearMatcherHandler.toUpdate.Safe :=
  clearMatcherHandler.safe (specT := portfolioSpec) (by simp [clearMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [clearMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

theorem clearMatcher_verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix 2 c ms sg ix pid)
    (hLen : 2 ≤ ms.length) (sp : UInt64) :
    let idx := prefixIndex 2 hLen
    let i := idx clearMatcherHandler.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (clearMatcherHandler.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp }
      (clearMatcherHandler.entry VerifiedHandler.noClock PErr.aliasedAccounts ACC_MEM_LO)
      (dirtyData S.slots [i])
      (clearMatcherHandler.toUpdate.Written x 0 (S.slots.dataPtr i) S.slots.sPre) :=
  clearMatcherHandler.verify_prefix clearMatcher_safe clearMatcher_bounded S
    PErr.aliasedAccounts sp 0 hLen (VerifiedHandler.noClock_exec _)

theorem bindMatcher_bounded : bindMatcherHandler.toUpdate.Bounded := by
  refine bindMatcherHandler.bounded (fun p hp => by
    simp only [bindMatcherHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact portfolioSpec_wf
    · exact signerSpec_wf) ?_
  intro x _ hSat _
  have hP := hSat (0, portfolioSpec) (by simp [bindMatcherHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hP.fits (by decide) (by decide), trivial⟩,
    fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩

theorem bindMatcher_safe : bindMatcherHandler.toUpdate.Safe :=
  bindMatcherHandler.safe (specT := portfolioSpec) (by simp [bindMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [bindMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

theorem bindMatcher_verify_prefix {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : StrictInput.Prefix 3 c ms sg ix pid)
    (hLen : 3 ≤ ms.length) (sp : UInt64) :
    let idx := prefixIndex 3 hLen
    let i := idx bindMatcherHandler.target
    let x := Query.inputs c ms sg ix pid idx
    Verified (bindMatcherHandler.model x 0) (fun _ _ => False) ⟨pid, ms, sg⟩ c
      { S.slots.sPre with stackSp := sp }
      (bindMatcherHandler.entry VerifiedHandler.noClock PErr.aliasedAccounts ACC_MEM_LO)
      (dirtyData S.slots [i])
      (bindMatcherHandler.toUpdate.Written x 0 (S.slots.dataPtr i) S.slots.sPre) :=
  bindMatcherHandler.verify_prefix bindMatcher_safe bindMatcher_bounded S
    PErr.aliasedAccounts sp 0 hLen (VerifiedHandler.noClock_exec _)

/-! ### 2. `startWindDownHandler` Refinement to REAL `Percolator.Core.dispatch` (Op 14) -/

private theorem age_iff (now last limit : UInt64) :
    ((if now ≥ last then now - last else 0) > limit) ↔ last.toNat + limit.toNat < now.toNat := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split
  · rw [UInt64.toNat_sub_of_le _ _ ‹_›]
    omega
  · change limit.toNat < 0 ↔ _
    have h := mt UInt64.le_iff_toNat_le.mpr (show ¬last ≤ now from ‹¬now ≥ last›)
    omega

private theorem startWindDown_eval_ok_iff (x : Query.Inputs (Fin 1)) (slot : UInt64)
    (fs : Contract.Words) :
    startWindDownHandler.toUpdate.eval x slot = .ok fs ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = Market.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_MARKET ∧
      byteArrayRead (x.acct 0).data Market.statusOff.toNat = STATUS_ACTIVE ∧
      (byteArrayReadU64 (x.acct 0).data Market.lastOracleSlotOff.toNat).toNat +
        (byteArrayReadU64 (x.acct 0).data Market.maxStalenessOff.toNat).toNat < slot.toNat ∧
      fs = [(Market.magicOff,
        (byteArrayReadU64 (x.acct 0).data 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))] := by
  rw [Query.Update.eval_ok]
  simp only [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff, startWindDownHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, ⟨w0, last, limit⟩, ⟨⟨hSat, _⟩, hRead⟩, w0', hComp, rfl⟩
    svm_query_ok [Scalar.eval_ok_require] at hRead hComp
    obtain ⟨_, hSz, hSt, hTup⟩ := hRead
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hTup
    obtain ⟨hAge, hw0'⟩ := hComp
    subst hw0'
    refine ⟨hIx, hSat.writable rfl, hSat.owner, hSz, hSat.tag 0 MAGIC_MARKET rfl, hSt,
      (age_iff slot _ _).mp hAge, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSt, hAge, rfl⟩
    refine ⟨hIx, (byteArrayReadU64 (x.acct 0).data 0,
      byteArrayReadU64 (x.acct 0).data Market.lastOracleSlotOff.toNat,
      byteArrayReadU64 (x.acct 0).data Market.maxStalenessOff.toNat), ⟨⟨?_, fun _ => trivial⟩, ?_⟩, _, ?_, rfl⟩
    · exact
        { writable := fun _ => hWr
          signer   := fun h => by cases h
          owner    := hOwn
          minSize  := fun _ => by
            rw [hSz]
            exact UInt64.le_refl _
          magic    := fun _ _ h => by cases h
          tag      := fun off exp h => by
            simp only [marketSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact hMag }
    · svm_query_ok [Market.magicOff]
      exact ⟨trivial, hSz, hSt, rfl⟩
    · svm_query_ok [Scalar.eval_ok_require]
      exact (age_iff slot _ _).mpr hAge

/-- Masking byte 4 of any `UInt64` word to `STATUS_WINDDOWN` changes only byte 4 of `u64ToLeBytes`. -/
private theorem u64ToLeBytes_mask_byte4 (w : UInt64) :
    let w' := (w &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
      (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))
    u64ToLeBytes w' =
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
       STATUS_WINDDOWN,
       (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  intro w'
  have hMask : ~~~((0xFF : UInt64) <<< (Market.statusOff * 8)) = 0xFFFFFF00FFFFFFFF := by decide
  have hSet : STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8) = 0x0000000100000000 := by decide
  have hW' : w' = (w &&& 0xFFFFFF00FFFFFFFF) ||| 0x0000000100000000 := by
    simp only [w', hMask, hSet]
  unfold u64ToLeBytes
  rw [hW']
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hbi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [STATUS_WINDDOWN]

/-- Byte-level equivalence: writing the masked word 0 equals patching only byte 4 (`Market.statusOff`). -/
private theorem patch_status_eq_writeWord0 (d : ByteArray) :
    patch d Market.statusOff.toNat [STATUS_WINDDOWN] =
      patch d 0 (u64ToLeBytes
        ((byteArrayReadU64 d 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
          (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))) := by
  let mem : UInt64 → UInt8 := fun p => byteArrayRead d p.toNat
  have hMemU64 : memReadU64 mem 0 = byteArrayReadU64 d 0 := by
    rfl
  have hRd8 : u64ToLeBytes (byteArrayReadU64 d 0) =
      [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
       byteArrayRead d 4, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7] := by
    rw [← hMemU64, ← memReadBytes_8_eq_u64ToLeBytes mem 0]
    rfl
  unfold u64ToLeBytes at hRd8
  simp only [List.cons.injEq, and_true] at hRd8
  obtain ⟨hb0, hb1, hb2, hb3, _, hb5, hb6, hb7⟩ := hRd8
  have hEq : u64ToLeBytes
      ((byteArrayReadU64 d 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) |||
        (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8))) =
      [byteArrayRead d 0, byteArrayRead d 1, byteArrayRead d 2, byteArrayRead d 3,
       STATUS_WINDDOWN, byteArrayRead d 5, byteArrayRead d 6, byteArrayRead d 7] := by
    rw [u64ToLeBytes_mask_byte4, hb0, hb1, hb2, hb3, hb5, hb6, hb7]
  rw [hEq]
  apply ByteArray.ext
  apply Array.ext
  · simp [patch]
  · intro i hi1 _
    simp only [patch, Array.getElem_ofFn]
    have hi : i < d.size := by simpa [patch] using hi1
    have hRd (j : Nat) (hj : j < d.size) : byteArrayRead d j = d[j] := by
      simp [byteArrayRead, hj]
    by_cases h8 : i < 8
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [Market.statusOff, hRd _ hi]
    · have hGe4 : Market.statusOff.toNat ≤ i := by
        simp [Market.statusOff]
        omega
      simp only [hGe4, ↓reduceIte, Nat.zero_le, Market.statusOff]
      rw [List.getElem?_eq_none (by
        simp
        omega), List.getElem?_eq_none (by
        simp
        omega)]

/-- **Direct Refinement:** `startWindDownHandler.model` refines REAL compiled `Percolator.Core.dispatch`
    on any valid serialized Op 14 transaction (`LocalTxSetup`). -/
theorem startWindDown_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 1 ≤ ms.length)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 1 hLen)
    (startWindDownHandler.model x c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  intro x
  have hRef := windDown_refines S (Nat.lt_of_lt_of_le Nat.zero_lt_one hLen) hTag
  let idxW : Unit → Fin ms.length := fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hLen⟩
  let xW := Query.inputs c ms sg ix pid idxW
  have hEnH : (startWindDownHandler.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs, startWindDownHandler.toUpdate.eval x c.slot = .ok fs :=
    startWindDownHandler.toUpdate.enabled startWindDown_safe (prefixIndex 1 hLen) c.slot
  have hEnW : (Core.SimpleOps.windDownAction.model xW c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ v, Core.SimpleOps.windDownAction.eval xW c.slot = .ok v :=
    Core.SimpleOps.windDownAction.enabled Percolator.Verify.WindDown.layout idxW
  have hEnIff :
      (startWindDownHandler.model x c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      (Core.SimpleOps.windDownAction.model xW c.slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
    rw [hEnH, hEnW]
    constructor
    · rintro ⟨fs, hEv⟩
      obtain ⟨_, hWr, hOwn, hSz, hMag, hSt, hStale, _⟩ := (startWindDown_eval_ok_iff x c.slot fs).mp hEv
      refine ⟨STATUS_WINDDOWN, (Percolator.Verify.WindDown.allowed xW c.slot STATUS_WINDDOWN).mpr ?_⟩
      exact ⟨hWr, hOwn, hSz, hMag, hSt, hStale, rfl⟩
    · rintro ⟨v, hEv⟩
      obtain ⟨hWr, hOwn, hSz, hMag, hSt, hStale, _⟩ := (Percolator.Verify.WindDown.allowed xW c.slot v).mp hEv
      exact ⟨_, (startWindDown_eval_ok_iff x c.slot _).mpr ⟨hTag.1, hWr, hOwn, hSz, hMag, hSt, hStale, rfl⟩⟩
  refine ⟨hRef.1.trans hEnIff.symm, ?_⟩
  cases hOk : Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre) with
  | false => simpa [hOk] using hRef.2
  | true =>
    have hWEn := hRef.1.mp hOk
    obtain ⟨v, hWEv⟩ := hEnW.mp hWEn
    obtain ⟨hWr, hOwn, hSz, hMag, hSt, hStale, hv⟩ := (Percolator.Verify.WindDown.allowed xW c.slot v).mp hWEv
    subst hv
    have hHEv := (startWindDown_eval_ok_iff x c.slot _).mpr ⟨hTag.1, hWr, hOwn, hSz, hMag, hSt, hStale, rfl⟩
    have hAppEq : (startWindDownHandler.model x c.slot).apply c.acctOrEmpty =
        (Core.SimpleOps.windDownAction.model xW c.slot).apply c.acctOrEmpty := by
      funext k
      rw [VerifiedHandler.model, Query.Update.model, Query.ByteUpdate.model, hHEv, hWEv]
      simp only [Query.Update.contract, Query.ByteUpdate.contract, Contract.words, Contract.apply,
        Core.SimpleOps.windDownAction, VerifiedHandler.toUpdate, startWindDownHandler, Market.magicOff]
      by_cases hk : k = x.key 0
      · subst hk
        have hKeyEq : xW.key () = x.key 0 := rfl
        have hDataEq : (x.acct 0).data = (c.acctOrEmpty (x.key 0)).data := rfl
        simp only [hKeyEq, ↓reduceIte, hDataEq, show UInt64.toNat 0 = 0 from rfl]
        rw [← patch_status_eq_writeWord0]
      · have hKeyNe : k ≠ xW.key () := hk
        simp [hk, hKeyNe]
    have hCom := hRef.2
    simp only [hOk, ↓reduceIte] at hCom ⊢
    funext k
    rw [hCom]
    change Contract.commit (Core.SimpleOps.windDownAction.model xW c.slot) ⟨pid, ms, sg⟩ c k =
      Contract.commit (startWindDownHandler.model x c.slot) ⟨pid, ms, sg⟩ c k
    simp only [Contract.commit, hAppEq]

/-! ### 3. Op 14 Promises (`StartWindDownPermissionless` & `StartWindDownRejectsFresh`) -/

private def trivPolicy : AgavePolicy :=
  ⟨fun _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => True⟩

private theorem exec_err_accts {c : Chain} {pid : Pubkey} {prog : Ptr → SolanaM Unit}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false ∧
    (executeChainTxn c pid prog ms sg ix).accts = c.accts := by
  simp [Contract.succeeded, executeChainTxn, hErr]

theorem startWindDownPermissionless_proved : StartWindDownPermissionless := by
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
    op14_startWindDown_constructive (P := trivPolicy) S hFund ⟨hIx, hOp⟩ ha hOwn hSz hMag hAct hStale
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
      ∃ fs, startWindDownHandler.toUpdate.eval
        (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot = .ok fs :=
    startWindDownHandler.toUpdate.enabled startWindDown_safe (prefixIndex 1 (by simp [ms])) c.slot
  have hDis : ¬ (startWindDownHandler.model
      (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))) c.slot).Enabled
      (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty := by
    rw [hEnH]
    rintro ⟨fs, hEval⟩
    obtain ⟨_, _, _, _, _, hAct, hStale, _⟩ := (startWindDown_eval_ok_iff ..).mp hEval
    have hEq : (Query.inputs c ms sg ix pid (prefixIndex 1 (by simp [ms]))).acct 0 =
        c.acctOrEmpty mkt.key := rfl
    rw [hEq] at hAct hStale
    rcases hBad with hNe | hLe
    · exact hNe hAct
    · exact Nat.not_lt_of_ge hLe hStale
  exact Query.Update.outcome_rollback_of_disabled hDis hRef

/-! ### 4. Op 22 Forward Step & Promises (`SetMatcherOwnerOnly` & `SetMatcherRejectsUnsigned`) -/

private theorem dispatch_op22 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre := by
  have h := dispatch_route S hIx
  rw [hOp] at h
  exact h

theorem setMatcherRejectsUnsigned_proved : SetMatcherRejectsUnsigned := by
  intro c pid pfl owner rest sg ix ms S hIx hOp hNotSig
  cases hRun : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t => exact exec_err_accts hRun
  | ok u t =>
    cases u
    rw [dispatch_op22 S hIx hOp] at hRun
    unfold Core.SimpleOps.handleSetPortfolioMatcher at hRun
    obtain ⟨_, _, hUnp, _⟩ := (bind_ok_iff ..).mp hRun
    obtain ⟨rfl, b, _⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound S.bounds hUnp
    have hKey : b.ownerKey = owner.key := rfl
    exact False.elim (hNotSig (hKey ▸ b.owner_signer))

theorem setMatcher_backward_proved :
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → Live c ms →
      0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
      coreOk c pid ms sg ix = true →
      ∃ pfl owner, ms[0]? = some pfl ∧ ms[1]? = some owner ∧
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).owner = owner.key ∧
        owner.key ∈ sg := by
  intro c pid ms sg ix S hLive hIx hOp hOk
  cases hRun : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t =>
    simp [coreOk, Contract.succeeded, hRun] at hOk
  | ok u t =>
    cases u
    rw [dispatch_op22 S hIx hOp] at hRun
    have hFund : ExistingFunded c ms := fun k hw a ha => hLive k hw a ha
    obtain ⟨b, old, hOld, hOwn, hSig, _⟩ :=
      (Percolator.Verify.AbstractSimpleSpecs.setPortfolioMatcher_effect S.bounds hFund hRun).1
    have hLen : 2 ≤ ms.length := b.tx.hLen
    refine ⟨ms[0]'(by omega), ms[1]'(by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), ?_, ?_⟩
    · have hk0 : (ms[0]'(by omega)).key = b.pflKey := rfl
      have hk1 : (ms[1]'(by omega)).key = b.ownerKey := rfl
      rw [hk0, hk1, acctOrEmpty_of_lookup hOld]
      exact hOwn
    · exact hSig

private theorem copy_matcherCtx_succeeds (base src : Ptr) (s : SvmState) :
    ∃ t, PortfolioHeader.copy_matcherCtx base src s = .ok () t := by
  unfold PortfolioHeader.copy_matcherCtx pubkeyCopy
  simp only [Bind.bind, SolanaM.bind, rawLoadU64, rawStoreU64]
  exact ⟨_, rfl⟩

/-- Forward execution of Op 22 (`handleSetPortfolioMatcher`) on 3 accounts `[pfl, owner, matcher]`. -/
theorem setMatcher_forward_proved :
    ∀ c pid pflKey ownerKey matcherKey ix a,
      let ms := bindMatcherMetas pflKey ownerKey matcherKey
      LocalTxSetup c ms [ownerKey] ix pid →
      0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
      c.accts pflKey = some a → a.owner = pid → a.lamports ≠ 0 →
      a.data.size = PflOff.size.toNat →
      (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
      (PortfolioHeader.readBytes a.data).owner = ownerKey →
      coreOk c pid ms [ownerKey] ix = true ∧
      (∃ a', (runCore c pid ms [ownerKey] ix).accts pflKey = some a' ∧
        PortfolioHeader.readBytes a'.data =
          { PortfolioHeader.readBytes a.data with matcherCtx := matcherKey } ∧
        portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes a.data) ∧
      (∀ k, k ≠ pflKey → (runCore c pid ms [ownerKey] ix).accts k = c.accts k) := by
  intro c pid pflKey ownerKey matcherKey ix a ms S hIx hOp ha hOwn hLam hSz hMag hPflOwn
  have hLen3 : 3 ≤ ms.length := by simp [ms, bindMatcherMetas]
  have hLen2 : 2 ≤ ms.length := by omega
  let idx := prefixIndex 3 hLen3
  have hDec := Query.decodeSlots S.slots idx (fun _ => S.nonDup _) (MemStackOr.refl _ _) hIx
  have hLook : c.acctOrEmpty pflKey = a := acctOrEmpty_of_lookup ha
  have hAcc0 : (Query.inputs c ms [ownerKey] ix pid idx).acct 0 = a := hLook
  have hSlot0 : (Query.slotCursor S.slots idx).slot 0 = S.slots.slotPtr 0 := rfl
  have hSlot1 : (Query.slotCursor S.slots idx).slot 1 = S.slots.slotPtr 1 := rfl
  have hStepUnp : Lifecycle.SetPortfolioMatcherBaseAccs.unpack ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.ixSlice, S.slots.progIdPtr) S.slots.sPre := by
    unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack
    have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen2 (fun i hi => S.nonDup ⟨i, by omega⟩)
    rw [bind_ok hp.run]
    dsimp only
    have hIs : AccountView.isSigner (S.slots.slotPtr 1) S.slots.sPre = .ok true S.slots.sPre := by
      have h := hDec.signer 1
      change AccountView.isSigner (S.slots.slotPtr 1) S.slots.sPre = .ok (ownerKey ∈ [ownerKey]) S.slots.sPre at h
      simpa using h
    have hSg : (checkSigner (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre := by
      unfold checkSigner AccountView.requireSigner
      rw [bind_ok hIs]
      rfl
    rw [bind_ok hSg]
    rfl
  have hStepWr : (AccountView.requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre := by
    have hW : AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre = .ok true S.slots.sPre := by
      have h := hDec.writable 0
      change AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre =
        .ok (metaIsWritable ms pflKey) S.slots.sPre at h
      simpa [ms, bindMatcherMetas, metaIsWritable] using h
    unfold AccountView.requireWritable
    rw [bind_ok hW]
    rfl
  have hStepOwnMag : checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr
      PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic S.slots.sPre = .ok () S.slots.sPre := by
    have hOwnEq : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) =
        readPubkey S.slots.sPre S.slots.progIdPtr := by
      have h1 : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) = a.owner := by
        have h := hDec.key (.owner 0) trivial
        change readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) =
          (c.acctOrEmpty pflKey).owner at h
        rw [h, hLook]
      have h2 : readPubkey S.slots.sPre S.slots.progIdPtr = pid := hDec.key .program trivial
      rw [h1, h2, hOwn]
    have hDL : AccountView.dataLen (S.slots.slotPtr 0) S.slots.sPre = .ok PflOff.size S.slots.sPre := by
      have h := hDec.size 0
      change AccountView.dataLen (S.slots.slotPtr 0) S.slots.sPre =
        .ok (UInt64.ofNat (c.acctOrEmpty pflKey).data.size) S.slots.sPre at h
      rw [h, hLook, hSz]
      rfl
    have hFit4 : Query.Fits (Query.inputs c ms [ownerKey] ix pid idx) 0 0 4 := by
      unfold Query.Fits AccountRegion.fits
      rw [hAcc0, hSz]
      decide
    have hMagR : loadU32 (S.slots.dataPtr 0) 0 S.slots.sPre = .ok MAGIC_PORTFOLIO S.slots.sPre := by
      have h := hDec.tag 0 0 hFit4
      change loadU32 (S.slots.dataPtr 0) 0 S.slots.sPre =
        .ok (byteArrayReadU32 (c.acctOrEmpty pflKey).data 0) S.slots.sPre at h
      rw [h, hLook]
      exact congrArg (fun v => SvmStep.ok v _) hMag
    unfold checkOwnedMagic checkOwned checkMagic AccountView.readDataU32
    rw [bind_assoc, bind_ok ((requireKeyEq_ok_iff ..).mpr ⟨hOwnEq, rfl⟩),
      bind_assoc, bind_ok hDL]
    simp only [SolanaM.require, beq_self_eq_true, ↓reduceIte]
    change (do let m ← loadU32 (S.slots.dataPtr 0) 0
               if (m == MAGIC_PORTFOLIO) = true then SolanaM.pure () else SolanaM.fail PErr.invalidMagic)
      S.slots.sPre = .ok () S.slots.sPre
    rw [bind_ok hMagR]
    simp [SolanaM.pure]
  have hStepOwner : PortfolioHeader.require_owner (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.ownerMismatch S.slots.sPre = .ok () S.slots.sPre := by
    apply (PortfolioHeader.require_owner_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have hFit32 : Query.Fits (Query.inputs c ms [ownerKey] ix pid idx) 0 PortfolioHeader.ownerOff 32 := by
      unfold Query.Fits AccountRegion.fits
      rw [hAcc0, hSz]
      decide
    have hFld : readPubkey S.slots.sPre
        (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) = ownerKey := by
      have h := hDec.key (.field 0 PortfolioHeader.ownerOff) hFit32
      change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
        byteArrayReadPubkey (c.acctOrEmpty pflKey).data PortfolioHeader.ownerOff.toNat at h
      rw [h, hLook]
      exact hPflOwn
    have hK1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = ownerKey :=
      hDec.key (.account 1) trivial
    change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1))
    rw [hFld, hK1]
  have hStepNum : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok 3 S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) _ = _
    rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hStepNext : AccountView.nextCursor (S.slots.slotPtr 1) S.slots.sPre =
      .ok (S.slots.slotPtr 2) S.slots.sPre :=
    S.slots.nextCursor_at (i := 1) (by omega)
  have hStepNd2 : isNonDupAcc (S.slots.slotPtr 2) S.slots.sPre = .ok true S.slots.sPre := by
    have hReq := S.slots.validInput.requireNonDup_at (k := 2)
      (by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        omega)
      (S.slots.hNonDup ⟨2, by omega⟩ (S.nonDup _)) PErr.aliasedAccounts
    have hM : S.slots.sPre.mem (S.slots.slotPtr 2) = ABI.nonDupMarker :=
      ((AccountView.requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mp hReq).1
    unfold isNonDupAcc
    rw [bind_ok ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)]
    simp only [Pure.pure, SolanaM.pure]
    exact congrArg (fun b => SvmStep.ok b S.slots.sPre) (beq_iff_eq.mpr hM)
  obtain ⟨t, hCopy⟩ := copy_matcherCtx_succeeds
    (AccountView.dataPtr (S.slots.slotPtr 0)) (AccountView.keyPtr (S.slots.slotPtr 2)) S.slots.sPre
  have hRunHandle : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.SimpleOps.handleSetPortfolioMatcher
    rw [bind_ok hStepUnp]
    dsimp only
    rw [bind_ok hStepWr, bind_ok hStepOwnMag, bind_ok hStepOwner, bind_ok hStepNum]
    simp only [show ((3 : UInt64) >= 3) = true by decide, ↓reduceIte]
    rw [bind_ok hStepNext, bind_ok hStepNd2]
    rw [show SolanaM.require true PErr.aliasedAccounts = Pure.pure () from rfl, pure_bind]
    exact hCopy
  have hRun : Core.dispatch ACC_MEM_LO (serializeTx c ms [ownerKey] ix pid) = .ok () t :=
    (dispatch_op22 S hIx hOp).trans hRunHandle
  have hFund : ExistingFunded c ms := by
    intro k hWr a' ha'
    have hEqK : k = pflKey := by
      simp only [ms, bindMatcherMetas, metaIsWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hWr
      exact hWr.symm
    subst hEqK
    cases ha.symm.trans ha'
    exact hLam
  obtain ⟨b, old, hOld, _, _, a', hFound, _, _, hHdr, hSlots, hUnt⟩ :=
    (Percolator.Verify.AbstractSimpleSpecs.setPortfolioMatcher_effect S.bounds hFund hRunHandle).1
  have hbPfl : b.pflKey = pflKey := rfl
  rw [hbPfl] at hOld hFound hUnt
  cases ha.symm.trans hOld
  have hOk : coreOk c pid ms [ownerKey] ix = true := by
    simp [coreOk, Contract.succeeded, hRun]
  have hExec : runCore c pid ms [ownerKey] ix = commitTx c ms [ownerKey] t := by
    simp [runCore, executeChainTxn, hRun]
  refine ⟨hOk, ⟨a', hExec ▸ hFound, by simpa [ms, bindMatcherMetas] using hHdr, hSlots⟩,
    fun k hNe => ?_⟩
  rw [hExec]
  exact hUnt k hNe (fun _ => by
    simp [ms, bindMatcherMetas, metaIsWritable, hNe.symm])

theorem setMatcherOwnerOnly_proved : SetMatcherOwnerOnly :=
  ⟨setMatcher_forward_proved, setMatcher_backward_proved⟩

/-! ### 5. Concrete Existential Non-Vacuity Witnesses (Kernel-Pure) -/

private def witPid : Pubkey := ⟨1, 2, 3, 4⟩
private def witMktKey : Pubkey := ⟨5, 6, 7, 8⟩
private def witPflKey : Pubkey := ⟨9, 10, 11, 12⟩
private def witOwnerKey : Pubkey := ⟨13, 14, 15, 16⟩
private def witMatcherKey : Pubkey := ⟨17, 18, 19, 20⟩

private def witU64Bytes (v : UInt64) : Array UInt8 :=
  #[ (v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8
   , ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8
   , ((v >>> 32) &&& 0xFF).toUInt8, ((v >>> 40) &&& 0xFF).toUInt8
   , ((v >>> 48) &&& 0xFF).toUInt8, ((v >>> 56) &&& 0xFF).toUInt8 ]

/-- Concrete active `Market` account (`magic = MKTP`, `status = 0`, `lastOracleSlot = 0`, `maxStaleness = 0`). -/
private def witMktAcct : ChainAcct :=
  ⟨witMktKey, witPid, 1,
   ⟨#[0x4D, 0x4B, 0x54, 0x50, 0] ++ Array.replicate 459 0⟩, false⟩

/-- Concrete `Portfolio` account owned by `witOwnerKey` with `matcherCtx = Pubkey.zero`. -/
private def witPflAcct : ChainAcct :=
  let ownerBytes : Array UInt8 :=
    witU64Bytes witOwnerKey.w0 ++ witU64Bytes witOwnerKey.w1 ++
    witU64Bytes witOwnerKey.w2 ++ witU64Bytes witOwnerKey.w3
  ⟨witPflKey, witPid, 1,
   ⟨#[0x50, 0x46, 0x4C, 0x4F] ++ Array.replicate 52 0 ++ ownerBytes ++ Array.replicate 888 0⟩, false⟩

private def witStaleChain : Chain := WitnessAuto.mkChain 1 [witMktAcct]
private def witFreshChain : Chain := WitnessAuto.mkChain 0 [witMktAcct]
private def witPflChain : Chain := WitnessAuto.mkChain 1 [witPflAcct]

private theorem witMkt_props :
    witMktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes witMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes witMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes witMktAcct.data).lastOracleSlot = 0 ∧
    (Market.readBytes witMktAcct.data).maxStaleness = 0 := by
  decide +kernel

private theorem witPfl_props :
    witPflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes witPflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes witPflAcct.data).owner = witOwnerKey ∧
    (PortfolioHeader.readBytes witPflAcct.data).matcherCtx ≠ witMatcherKey := by
  decide +kernel

theorem startWindDownPermissionlessNV_proved : StartWindDownPermissionlessNV := by
  obtain ⟨hSz, hMag, hAct, hLast, hMax⟩ := witMkt_props
  have hS : LocalTxSetup witStaleChain (Impl.windDownMetas witMktKey) [] ⟨#[IxOp.startWindDown]⟩ witPid :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have ha : witStaleChain.accts witMktKey = some witMktAcct := rfl
  obtain ⟨hOk, ⟨a', hFound, hRead⟩, _⟩ := startWindDownPermissionless_proved
    witStaleChain witPid witMktKey ⟨#[IxOp.startWindDown]⟩ witMktAcct
    hS (by decide) rfl ha rfl (by decide) hSz hMag hAct
    (by
      rw [hLast, hMax]
      decide)
  exact ⟨witStaleChain, witPid, witMktKey, ⟨#[IxOp.startWindDown]⟩, witMktAcct, a',
    ha, hAct, hOk, hFound, by rw [hRead]⟩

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
    ha, hAct, hFresh, hFail, hKeep⟩

private theorem witPfl_localSetup (sg : List Pubkey) :
    LocalTxSetup witPflChain (bindMatcherMetas witPflKey witOwnerKey witMatcherKey)
      sg ⟨#[IxOp.setPortfolioMatcher]⟩ witPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide)
  intro m hm a ha
  have hEq : a = witPflAcct := by
    simp only [witPflChain, WitnessAuto.mkChain, List.find?_cons, List.find?_nil] at ha
    split at ha
    · exact (Option.some.inj ha).symm
    · cases ha
  subst hEq
  rw [witPfl_props.1]
  decide

private theorem witPfl_lookup : witPflChain.accts witPflKey = some witPflAcct := by
  have hk : (witPflAcct.key == witPflKey) = true := rfl
  change List.find? (fun a => a.key == witPflKey) [witPflAcct] = some witPflAcct
  simp [hk]

theorem setMatcherOwnerOnlyNV_proved : SetMatcherOwnerOnlyNV := by
  obtain ⟨hSz, hMag, hOwn, hNe⟩ := witPfl_props
  have hS := witPfl_localSetup [witOwnerKey]
  have ha := witPfl_lookup
  obtain ⟨hOk, ⟨a', hFound, hRead, _⟩, _⟩ := setMatcher_forward_proved
    witPflChain witPid witPflKey witOwnerKey witMatcherKey ⟨#[IxOp.setPortfolioMatcher]⟩ witPflAcct
    hS (by decide) rfl ha rfl (by decide) hSz hMag hOwn
  exact ⟨witPflChain, witPid, witPflKey, witOwnerKey, witMatcherKey,
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, a', ha, hNe, hOk, hFound, by rw [hRead]⟩

theorem setMatcherRejectsUnsignedNV_proved : SetMatcherRejectsUnsignedNV := by
  obtain ⟨_, _, hOwn, _⟩ := witPfl_props
  have hS := witPfl_localSetup []
  have ha := witPfl_lookup
  obtain ⟨hFail, hKeep⟩ := setMatcherRejectsUnsigned_proved
    witPflChain witPid ⟨witPflKey, true⟩ ⟨witOwnerKey, false⟩ [⟨witMatcherKey, false⟩]
    [] ⟨#[IxOp.setPortfolioMatcher]⟩ hS (by decide) rfl (by simp)
  exact ⟨witPflChain, witPid, witPflKey, witOwnerKey, witMatcherKey,
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, ha, hOwn, hFail, hKeep⟩

/-! ### 6. Master Audit Proof -/

theorem audit_complete : Percolator.Core.Audit.AllPromises :=
  ⟨startWindDownPermissionless_proved,
   startWindDownRejectsFresh_proved,
   setMatcherOwnerOnly_proved,
   setMatcherRejectsUnsigned_proved,
   withdrawCollateralBooksAndOwner_proved,
   withdrawCollateralIMAtCurrentMarks_proved,
   withdrawCollateralRejectsUnsigned_proved,
   startWindDownPermissionlessNV_proved,
   startWindDownRejectsFreshNV_proved,
   setMatcherOwnerOnlyNV_proved,
   setMatcherRejectsUnsignedNV_proved,
   withdrawCollateralBooksAndOwnerNV_proved,
   withdrawCollateralIMAtCurrentMarksNV_proved,
   withdrawCollateralRejectsUnsignedNV_proved⟩

end Percolator.Core.Proofs
