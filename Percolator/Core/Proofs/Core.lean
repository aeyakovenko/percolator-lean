import Percolator.Core.Audit.Core
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.BufferAndIns
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.WindDown
import Percolator.Verify.RefineWindDown
import Percolator.Verify.AbstractSimpleSpecs
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Core.Proofs.Core

Kernel-pure proofs for REAL compiled `Percolator.Core.dispatch`:
1. `VerifiedHandler` safety extractors (`startWindDown_safe`, `clearMatcher_safe`,
   `bindMatcher_safe`) for Op 14 and Op 22.
2. Direct refinement of `startWindDownHandler` to REAL `Percolator.Core.dispatch`.
3. Proofs of all `Percolator.Core.Audit` user promises and concrete existential (`∃`)
   non-vacuity witnesses (`audit_complete : Percolator.Core.Audit.AllPromises`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ExitViewAuto LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.TypedAccounts Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. `VerifiedHandler` Safety Extractors -/

theorem startWindDown_safe : startWindDownHandler.toUpdate.Safe :=
  startWindDownHandler.safe (specT := marketSpec) (by simp [startWindDownHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [startWindDownHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_singleton] at hf
      rw [hf]
      dsimp only [marketSpec]
      decide)

theorem clearMatcher_safe : clearMatcherHandler.toUpdate.Safe :=
  clearMatcherHandler.safe (specT := portfolioSpec) (by simp [clearMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [clearMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

theorem bindMatcher_safe : bindMatcherHandler.toUpdate.Safe :=
  bindMatcherHandler.safe (specT := portfolioSpec) (by simp [bindMatcherHandler]) rfl rfl
    (fun _ _ _ _ _ _ _ _ _ f hf => by
      simp only [bindMatcherHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals
        dsimp only [portfolioSpec]
        decide)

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

/-! ### 4. Op 22 Refinement (`clearMatcherHandler` & `bindMatcherHandler`) & Promises -/

private theorem dispatch_op22 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre := by
  have h := dispatch_route S hIx
  rw [hOp] at h
  exact h

private theorem writeWords_memStackOr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {b : TxSlotBundle c ms sg ix pid ms.length}
    {i : Fin ms.length} (hnd : b.nonDup i = true) {st : SvmState}
    (hPre : MemStackOr b.sPre st (dirtyData b [i])) :
    ∀ fs : Contract.Words, Contract.Fits (b.acct i).data.size fs →
      MemStackOr b.sPre (Contract.writeWords (b.dataPtr i.val) st fs) (dirtyData b [i])
  | [], _ => hPre
  | (off, v) :: rest, hFits => by
    have hSpan := (b.slot_spanValid hnd).1
    have hSzLt : (b.acct i).data.size < 2 ^ 64 := by
      have h := b.hB.2.1 (ms[i.val]) (List.getElem_mem _)
      change (b.acct i).data.size + _ < 2 ^ 64 at h
      omega
    have hDataEnd : (b.dataPtr i.val).toNat + (b.acct i).data.size < 2 ^ 64 := by
      have h2 := hSpan.2
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at h2
    have hFit0 : off.toNat + 8 ≤ (b.acct i).data.size := hFits (off, v) List.mem_cons_self
    have hOffNw : (b.dataPtr i.val + off).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    have hStep : MemStackOr b.sPre (st.writeU64 (b.dataPtr i.val + off) v) (dirtyData b [i]) := by
      intro x hx
      rw [← hPre x hx]
      exact mem_writeU64_outside_span st _ x v hOffNw fun hIn =>
        hx (.inr (TxCommitFrame.in_dirtyData (i := i) (dirty := [i]) List.mem_cons_self hnd hFit0 hIn))
    exact writeWords_memStackOr hnd hStep rest (fun f hf => hFits f (List.mem_cons_of_mem _ hf))

private theorem mkPortfolioSpecSat {ι : Type} {x : Query.Inputs ι} {i : ι}
    (hWr : x.writable i = true) (hOwn : (x.acct i).owner = x.pid)
    (hSz : UInt64.ofNat (x.acct i).data.size = PflOff.size)
    (hMag : byteArrayReadU32 (x.acct i).data 0 = MAGIC_PORTFOLIO) :
    portfolioSpec.Sat x i :=
  { writable := fun _ => hWr
    signer   := fun h => by cases h
    owner    := hOwn
    minSize  := fun _ => by
      rw [hSz]
      exact UInt64.le_refl _
    magic    := fun _ _ h => by cases h
    tag      := fun off exp h => by
      simp only [portfolioSpec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact hMag }

private theorem mkSignerSpecSat {ι : Type} {x : Query.Inputs ι} {i : ι}
    (hSig : x.signer i = true) : signerSpec.Sat x i :=
  { writable := fun h => by cases h
    signer   := fun _ => hSig
    owner    := trivial
    minSize  := fun h => by cases h
    magic    := fun _ _ h => by cases h
    tag      := fun _ _ h => by cases h }

private theorem clearMatcher_eval_ok_iff (x : Query.Inputs (Fin 2)) (fs : Contract.Words) :
    clearMatcherHandler.toUpdate.eval x 0 = .ok fs ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 1 = true ∧
      byteArrayReadPubkey (x.acct 0).data PortfolioHeader.ownerOff.toNat = x.key 1 ∧
      fs = [(PortfolioHeader.matcherCtxOff, 0),
            (PortfolioHeader.matcherCtxOff + 8, 0),
            (PortfolioHeader.matcherCtxOff + 16, 0),
            (PortfolioHeader.matcherCtxOff + 24, 0)] := by
  rw [Query.Update.eval_ok]
  simp only [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff, clearMatcherHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, _, ⟨⟨hP, hS, _⟩, hRead⟩, _, _, rfl⟩
    svm_query_ok [PortfolioHeader.ownerOff] at hRead
    obtain ⟨_, hSz, hOwnEq⟩ := hRead
    exact ⟨hIx, hP.writable rfl, hP.owner, hSz, hP.tag 0 MAGIC_PORTFOLIO rfl,
      hS.signer rfl, decide_eq_true_eq.mp hOwnEq, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSig, hOwnEq, rfl⟩
    refine ⟨hIx, (), ⟨⟨mkPortfolioSpecSat hWr hOwn hSz hMag, mkSignerSpecSat hSig, fun _ => trivial⟩, ?_⟩,
      (), rfl, rfl⟩
    svm_query_ok [PortfolioHeader.ownerOff]
    exact ⟨trivial, hSz, decide_eq_true hOwnEq⟩

private theorem bindMatcher_eval_ok_iff (x : Query.Inputs (Fin 3)) (fs : Contract.Words) :
    bindMatcherHandler.toUpdate.eval x 0 = .ok fs ↔
      1 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧
      UInt64.ofNat (x.acct 0).data.size = PflOff.size ∧
      byteArrayReadU32 (x.acct 0).data 0 = MAGIC_PORTFOLIO ∧
      x.signer 1 = true ∧
      byteArrayReadPubkey (x.acct 0).data PortfolioHeader.ownerOff.toNat = x.key 1 ∧
      fs = [(PortfolioHeader.matcherCtxOff, (x.key 2).w0),
            (PortfolioHeader.matcherCtxOff + 8, (x.key 2).w1),
            (PortfolioHeader.matcherCtxOff + 16, (x.key 2).w2),
            (PortfolioHeader.matcherCtxOff + 24, (x.key 2).w3)] := by
  rw [Query.Update.eval_ok]
  simp only [VerifiedHandler.toUpdate, guardedRead_eval_ok_iff, bindMatcherHandler,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  constructor
  · rintro ⟨hIx, k, ⟨⟨hP, hS, _⟩, hRead⟩, k', hComp, rfl⟩
    svm_query_ok [readKey, PortfolioHeader.ownerOff] at hRead
    obtain ⟨_, hSz, hOwnEq, hK⟩ := hRead
    have hKeq : k = k' := Except.ok.inj hComp
    subst hKeq
    subst hK
    exact ⟨hIx, hP.writable rfl, hP.owner, hSz, hP.tag 0 MAGIC_PORTFOLIO rfl,
      hS.signer rfl, decide_eq_true_eq.mp hOwnEq, rfl⟩
  · rintro ⟨hIx, hWr, hOwn, hSz, hMag, hSig, hOwnEq, rfl⟩
    refine ⟨hIx, x.key 2, ⟨⟨mkPortfolioSpecSat hWr hOwn hSz hMag, mkSignerSpecSat hSig, fun _ => trivial⟩, ?_⟩,
      x.key 2, rfl, rfl⟩
    svm_query_ok [readKey, PortfolioHeader.ownerOff]
    exact ⟨trivial, hSz, decide_eq_true hOwnEq⟩

private theorem zeroWordsRun_4_eq_writeWords (base off : Ptr) (s : SvmState) :
    zeroWordsRun (base + off) 4 s =
      .ok () (Contract.writeWords base s
        [(off, 0), (off + 8, 0), (off + 16, 0), (off + 24, 0)]) := by
  unfold zeroWordsRun
  rw [CPI.zeroWords]
  simp only [show ((4 : UInt64) == 0) = false by decide, ↓reduceDIte, Bool.false_eq_true,
    show (4 : UInt64) - 1 = 3 by decide, show (0 : UInt64) + 8 = 8 by decide]
  rw [CPI.zeroWords]
  simp only [show ((3 : UInt64) == 0) = false by decide, ↓reduceDIte, Bool.false_eq_true,
    show (3 : UInt64) - 1 = 2 by decide, show (8 : UInt64) + 8 = 16 by decide]
  rw [CPI.zeroWords]
  simp only [show ((2 : UInt64) == 0) = false by decide, ↓reduceDIte, Bool.false_eq_true,
    show (2 : UInt64) - 1 = 1 by decide, show (16 : UInt64) + 8 = 24 by decide]
  rw [CPI.zeroWords]
  simp only [show ((1 : UInt64) == 0) = false by decide, ↓reduceDIte, Bool.false_eq_true,
    show (1 : UInt64) - 1 = 0 by decide, show (24 : UInt64) + 8 = 32 by decide]
  rw [CPI.zeroWords]
  simp only [beq_self_eq_true, ↓reduceDIte]
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, storeU64, rawStoreU64,
    Contract.writeWords, u64_add_0, UInt64.add_assoc]

private theorem copy_matcherCtx_eq_writeWords (base src : Ptr) (s : SvmState)
    (hDst : (base + PortfolioHeader.matcherCtxOff).toNat + 32 ≤ 2 ^ 64)
    (hSrc : src.toNat + 32 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (base + PortfolioHeader.matcherCtxOff) 32 src 32) :
    let k := readPubkey s src
    PortfolioHeader.copy_matcherCtx base src s =
      .ok () (Contract.writeWords base s
        [(PortfolioHeader.matcherCtxOff, k.w0),
         (PortfolioHeader.matcherCtxOff + 8, k.w1),
         (PortfolioHeader.matcherCtxOff + 16, k.w2),
         (PortfolioHeader.matcherCtxOff + 24, k.w3)]) := by
  intro k
  unfold PortfolioHeader.copy_matcherCtx
  apply (pubkeyCopy_ok_iff _ _ _ _ hDisj hDst hSrc).mpr
  simp only [Contract.writeWords, writePubkey, UInt64.add_assoc, k]

private theorem handleSetPortfolioMatcher_prefix_ok {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : 2 ≤ ms.length) (hIx : 0 < ix.size)
    (hWr : metaIsWritable ms (ms[0]'(by omega)).key = true)
    (hOwn : (c.acctOrEmpty (ms[0]'(by omega)).key).owner = pid)
    (hSz : UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PflOff.size)
    (hMag : byteArrayReadU32 (c.acctOrEmpty (ms[0]'(by omega)).key).data 0 = MAGIC_PORTFOLIO)
    (hSig : (ms[1]'(by omega)).key ∈ sg)
    (hPflOwn : byteArrayReadPubkey (c.acctOrEmpty (ms[0]'(by omega)).key).data
      PortfolioHeader.ownerOff.toNat = (ms[1]'(by omega)).key) :
    Lifecycle.SetPortfolioMatcherBaseAccs.unpack ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.ixSlice, S.slots.progIdPtr) S.slots.sPre ∧
    (AccountView.requireWritable (S.slots.slotPtr 0)) S.slots.sPre = .ok () S.slots.sPre ∧
    checkOwnedMagic (S.slots.slotPtr 0) S.slots.progIdPtr
      PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic S.slots.sPre = .ok () S.slots.sPre ∧
    PortfolioHeader.require_owner (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.ownerMismatch S.slots.sPre = .ok () S.slots.sPre := by
  let idx := prefixIndex 2 hLen
  have hDec := Query.decodeSlots S.slots idx (fun _ => S.nonDup _) (MemStackOr.refl _ _) hIx
  have hAcc0Size : UInt64.ofNat ((Query.inputs c ms sg ix pid idx).acct 0).data.size = PflOff.size := hSz
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack
    have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen (fun i hi => S.nonDup ⟨i, by omega⟩)
    rw [bind_ok hp.run]
    dsimp only
    have hIs : AccountView.isSigner (S.slots.slotPtr 1) S.slots.sPre = .ok true S.slots.sPre := by
      have h := hDec.signer 1
      change AccountView.isSigner (S.slots.slotPtr 1) S.slots.sPre =
        .ok ((ms[1]'(by omega)).key ∈ sg) S.slots.sPre at h
      simpa [hSig] using h
    have hSg : (checkSigner (S.slots.slotPtr 1)) S.slots.sPre = .ok () S.slots.sPre := by
      unfold checkSigner AccountView.requireSigner
      rw [bind_ok hIs]
      rfl
    rw [bind_ok hSg]
    rfl
  · have hW : AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre = .ok true S.slots.sPre := by
      have h := hDec.writable 0
      change AccountView.isWritable (S.slots.slotPtr 0) S.slots.sPre =
        .ok (metaIsWritable ms (ms[0]'(by omega)).key) S.slots.sPre at h
      simpa [hWr] using h
    unfold AccountView.requireWritable
    rw [bind_ok hW]
    rfl
  · have hOwnEq : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) =
        readPubkey S.slots.sPre S.slots.progIdPtr := by
      have h1 : readPubkey S.slots.sPre (AccountView.ownerPtr (S.slots.slotPtr 0)) =
          (c.acctOrEmpty (ms[0]'(by omega)).key).owner := hDec.key (.owner 0) trivial
      have h2 : readPubkey S.slots.sPre S.slots.progIdPtr = pid := hDec.key .program trivial
      rw [h1, h2, hOwn]
    have hDL : AccountView.dataLen (S.slots.slotPtr 0) S.slots.sPre = .ok PflOff.size S.slots.sPre := by
      have h := hDec.size 0
      change AccountView.dataLen (S.slots.slotPtr 0) S.slots.sPre =
        .ok (UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size) S.slots.sPre at h
      rw [h, hSz]
    have hFit4 : Query.Fits (Query.inputs c ms sg ix pid idx) 0 0 4 := by
      unfold Query.Fits AccountRegion.fits
      rw [hAcc0Size]
      decide
    have hMagR : loadU32 (AccountView.dataPtr (S.slots.slotPtr 0)) 0 S.slots.sPre =
        .ok MAGIC_PORTFOLIO S.slots.sPre := by
      have h := hDec.tag 0 0 hFit4
      change loadU32 (AccountView.dataPtr (S.slots.slotPtr 0)) 0 S.slots.sPre =
        .ok (byteArrayReadU32 (c.acctOrEmpty (ms[0]'(by omega)).key).data 0) S.slots.sPre at h
      rw [h, hMag]
    unfold checkOwnedMagic checkOwned checkMagic AccountView.readDataU32
    rw [bind_assoc, bind_ok ((requireKeyEq_ok_iff ..).mpr ⟨hOwnEq, rfl⟩),
      bind_assoc, bind_ok hDL]
    simp only [SolanaM.require, beq_self_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure]
    have hMagR' : rawLoadU32 (S.slots.slotPtr 0 + (ABI.accDataOffset + 0)) S.slots.sPre =
        .ok MAGIC_PORTFOLIO S.slots.sPre := by
      simpa [loadU32, AccountView.dataPtr, UInt64.add_assoc] using hMagR
    rw [hMagR']
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  · apply (PortfolioHeader.require_owner_ok_iff ..).mpr
    refine ⟨?_, rfl⟩
    have hFit32 : Query.Fits (Query.inputs c ms sg ix pid idx) 0 PortfolioHeader.ownerOff 32 := by
      unfold Query.Fits AccountRegion.fits
      rw [hAcc0Size]
      decide
    have hFld : readPubkey S.slots.sPre
        (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
        (ms[1]'(by omega)).key := by
      have h := hDec.key (.field 0 PortfolioHeader.ownerOff) hFit32
      change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
        byteArrayReadPubkey (c.acctOrEmpty (ms[0]'(by omega)).key).data
          PortfolioHeader.ownerOff.toNat at h
      rw [h, hPflOwn]
    have hK1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) =
        (ms[1]'(by omega)).key := hDec.key (.account 1) trivial
    change readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1))
    rw [hFld, hK1]

private theorem handleSetPortfolioMatcher_ok_preds {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {t : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 2 ≤ ms.length) (hIx : 0 < ix.size)
    (hRun : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre = .ok () t) :
    metaIsWritable ms (ms[0]'(by omega)).key = true ∧
    (c.acctOrEmpty (ms[0]'(by omega)).key).owner = pid ∧
    UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PflOff.size ∧
    byteArrayReadU32 (c.acctOrEmpty (ms[0]'(by omega)).key).data 0 = MAGIC_PORTFOLIO ∧
    (ms[1]'(by omega)).key ∈ sg ∧
    byteArrayReadPubkey (c.acctOrEmpty (ms[0]'(by omega)).key).data
      PortfolioHeader.ownerOff.toNat = (ms[1]'(by omega)).key := by
  let idx := prefixIndex 2 hLen
  have hDec := Query.decodeSlots S.slots idx (fun _ => S.nonDup _) (MemStackOr.refl _ _) hIx
  unfold Core.SimpleOps.handleSetPortfolioMatcher at hRun
  obtain ⟨⟨_, _, _, _⟩, _, hUnp, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, b, hPfl, hOwnPtr, _, hProg⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound S.bounds hUnp
  subst hPfl hOwnPtr hProg
  have hS0 : b.tx.slotPtr 0 = S.slots.slotPtr 0 := by
    have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen (fun i hi => S.nonDup ⟨i, by omega⟩)
    unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack at hUnp
    rw [bind_ok hp.run] at hUnp
    dsimp only at hUnp
    obtain ⟨_, _, _, hRet⟩ := (bind_ok_iff ..).mp hUnp
    exact (Prod.mk.inj (SvmStep.ok.inj hRet).1).1.symm
  have hS1 : b.tx.slotPtr 1 = S.slots.slotPtr 1 := by
    have hp := TxForward.fwd_unpack2 S.slots PErr.aliasedAccounts hLen (fun i hi => S.nonDup ⟨i, by omega⟩)
    unfold Lifecycle.SetPortfolioMatcherBaseAccs.unpack at hUnp
    rw [bind_ok hp.run] at hUnp
    dsimp only at hUnp
    obtain ⟨_, _, _, hRet⟩ := (bind_ok_iff ..).mp hUnp
    exact (Prod.mk.inj (Prod.mk.inj (SvmStep.ok.inj hRet).1).2).1.symm
  have hSig : (ms[1]'(by omega)).key ∈ sg := b.owner_signer
  obtain ⟨_, _, hWrOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hWr, rfl⟩ := b.tx.lift_checkWritable (b.allNonDup 0) hWrOk
  obtain ⟨_, _, hOmOk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, old, hOld, hProgOwn, hSzNat, hMag, _⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) hOmOk
  obtain ⟨_, _, hAuthOk, _⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hAuth, _⟩ := (PortfolioHeader.require_owner_ok_iff ..).mp hAuthOk
  have hLook : c.acctOrEmpty (ms[0]'(by omega)).key = old := acctOrEmpty_of_lookup hOld
  have hSzU64 : UInt64.ofNat ((Query.inputs c ms sg ix pid idx).acct 0).data.size = PflOff.size := by
    change UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size = PflOff.size
    rw [hLook, hSzNat]
    rfl
  have hFit32 : Query.Fits (Query.inputs c ms sg ix pid idx) 0 PortfolioHeader.ownerOff 32 := by
    unfold Query.Fits AccountRegion.fits
    rw [hSzU64]
    decide
  have hFld : readPubkey S.slots.sPre
      (AccountView.dataPtr (S.slots.slotPtr 0) + PortfolioHeader.ownerOff) =
      byteArrayReadPubkey (c.acctOrEmpty (ms[0]'(by omega)).key).data PortfolioHeader.ownerOff.toNat :=
    hDec.key (.field 0 PortfolioHeader.ownerOff) hFit32
  have hK1 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) =
      (ms[1]'(by omega)).key := hDec.key (.account 1) trivial
  refine ⟨hWr, hLook ▸ hProgOwn, hSzU64, hLook ▸ hMag, hSig, ?_⟩
  rw [← hFld, ← hS0, ← hK1, ← hS1]
  exact hAuth

private theorem setMatcher_pfl_size_nat {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (h0Lt : 0 < ms.length)
    (hSz : UInt64.ofNat (S.slots.acct ⟨0, h0Lt⟩).data.size = PflOff.size) :
    (S.slots.acct ⟨0, h0Lt⟩).data.size = PflOff.size.toNat := by
  have hLt : (S.slots.acct ⟨0, h0Lt⟩).data.size < 2 ^ 64 := by
    have h := S.bounds.2.1 (ms[0]'h0Lt) (List.getElem_mem _)
    change (S.slots.acct ⟨0, h0Lt⟩).data.size + _ < 2 ^ 64 at h
    omega
  have hEq := congrArg UInt64.toNat hSz
  rw [UInt64.toNat_ofNat'] at hEq
  exact (Nat.mod_eq_of_lt hLt).symm.trans hEq

private theorem setMatcher_fits_words {sz : Nat} (hSzNat : sz = PflOff.size.toNat)
    (w0 w1 w2 w3 : UInt64) :
    Contract.Fits sz
      [(PortfolioHeader.matcherCtxOff, w0),
       (PortfolioHeader.matcherCtxOff + 8, w1),
       (PortfolioHeader.matcherCtxOff + 16, w2),
       (PortfolioHeader.matcherCtxOff + 24, w3)] := by
  intro f hf
  rw [hSzNat]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    decide

/-- **Direct Refinement (Op 22 clear branch):** `clearMatcherHandler.model` refines REAL compiled
    `Percolator.Core.dispatch` on any valid serialized 2-account Op 22 transaction (`LocalTxSetup`). -/
theorem setMatcher_clear_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : ms.length = 2) (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 2 (by omega))
    (clearMatcherHandler.model x 0).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  intro x
  have hLen2 : 2 ≤ ms.length := by omega
  have hEnIff : (clearMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs, clearMatcherHandler.toUpdate.eval x 0 = .ok fs :=
    clearMatcherHandler.toUpdate.enabled clearMatcher_safe (prefixIndex 2 hLen2) 0
  apply Contract.refines (prog := Core.dispatch) (ix := ix)
  apply Contract.Validates.of_runs
  · intro t hD
    rw [dispatch_op22 S hTag.1 hTag.2] at hD
    obtain ⟨hWr, hOwn, hSz, hMag, hSig, hPflOwn⟩ :=
      handleSetPortfolioMatcher_ok_preds S hLen2 hTag.1 hD
    exact hEnIff.mpr ⟨_, (clearMatcher_eval_ok_iff x _).mpr
      ⟨hTag.1, hWr, hOwn, hSz, hMag, decide_eq_true hSig, hPflOwn, rfl⟩⟩
  · intro hEn
    obtain ⟨fs, hEv⟩ := hEnIff.mp hEn
    obtain ⟨_, hWr, hOwn, hSz, hMag, hSig, hPflOwn, rfl⟩ := (clearMatcher_eval_ok_iff x fs).mp hEv
    obtain ⟨hStepUnp, hStepWr, hStepOwnMag, hStepOwner⟩ :=
      handleSetPortfolioMatcher_prefix_ok S hLen2 hTag.1 hWr hOwn hSz hMag (decide_eq_true_eq.mp hSig) hPflOwn
    have hStepNum : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok 2 S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) _ = _
      rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
      exact congrArg (fun n => SvmStep.ok (UInt64.ofNat n) S.slots.sPre) hLen
    have hNotGe3 : ¬ ((2 : UInt64) ≥ 3) := by decide
    let fs0 : Contract.Words :=
      [(PortfolioHeader.matcherCtxOff, 0),
       (PortfolioHeader.matcherCtxOff + 8, 0),
       (PortfolioHeader.matcherCtxOff + 16, 0),
       (PortfolioHeader.matcherCtxOff + 24, 0)]
    have hRunD : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        .ok () (Contract.writeWords (S.slots.dataPtr 0) S.slots.sPre fs0) := by
      rw [dispatch_op22 S hTag.1 hTag.2]
      unfold Core.SimpleOps.handleSetPortfolioMatcher
      rw [bind_ok hStepUnp]
      dsimp only
      rw [bind_ok hStepWr, bind_ok hStepOwnMag, bind_ok hStepOwner, bind_ok hStepNum]
      simp only [hNotGe3, ↓reduceIte]
      exact zeroWordsRun_4_eq_writeWords (S.slots.dataPtr 0) PortfolioHeader.matcherCtxOff S.slots.sPre
    have h0Lt : 0 < ms.length := by omega
    have hFits : Contract.Fits (S.slots.acct ⟨0, h0Lt⟩).data.size fs0 :=
      setMatcher_fits_words (setMatcher_pfl_size_nat S h0Lt hSz) 0 0 0 0
    refine ⟨Contract.writeWords (S.slots.dataPtr 0) S.slots.sPre fs0, hRunD, ?_⟩
    rw [VerifiedHandler.model, Query.Update.model, hEv]
    simp only [Query.Update.contract, VerifiedHandler.toUpdate, clearMatcherHandler]
    exact Contract.encode_words (i := ⟨0, h0Lt⟩) (S.nonDup ⟨0, h0Lt⟩) hFits
      (MemStackOr.refl _ _) (writeWords_memStackOr (S.nonDup ⟨0, h0Lt⟩) (MemStackOr.refl _ _) fs0 hFits) rfl

/-- **Direct Refinement (Op 22 bind branch):** `bindMatcherHandler.model` refines REAL compiled
    `Percolator.Core.dispatch` on any valid serialized `≥ 3`-account Op 22 transaction (`LocalTxSetup`). -/
theorem setMatcher_bind_handler_refines_dispatch {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hLen : 3 ≤ ms.length) (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 3 hLen)
    (bindMatcherHandler.model x 0).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts := by
  intro x
  have hLen2 : 2 ≤ ms.length := by omega
  have hEnIff : (bindMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ fs, bindMatcherHandler.toUpdate.eval x 0 = .ok fs :=
    bindMatcherHandler.toUpdate.enabled bindMatcher_safe (prefixIndex 3 hLen) 0
  apply Contract.refines (prog := Core.dispatch) (ix := ix)
  apply Contract.Validates.of_runs
  · intro t hD
    rw [dispatch_op22 S hTag.1 hTag.2] at hD
    obtain ⟨hWr, hOwn, hSz, hMag, hSig, hPflOwn⟩ :=
      handleSetPortfolioMatcher_ok_preds S hLen2 hTag.1 hD
    exact hEnIff.mpr ⟨_, (bindMatcher_eval_ok_iff x _).mpr
      ⟨hTag.1, hWr, hOwn, hSz, hMag, decide_eq_true hSig, hPflOwn, rfl⟩⟩
  · intro hEn
    obtain ⟨fs, hEv⟩ := hEnIff.mp hEn
    obtain ⟨_, hWr, hOwn, hSz, hMag, hSig, hPflOwn, rfl⟩ := (bindMatcher_eval_ok_iff x fs).mp hEv
    obtain ⟨hStepUnp, hStepWr, hStepOwnMag, hStepOwner⟩ :=
      handleSetPortfolioMatcher_prefix_ok S hLen2 hTag.1 hWr hOwn hSz hMag (decide_eq_true_eq.mp hSig) hPflOwn
    have hStepNum : Input.numAccounts ACC_MEM_LO S.slots.sPre =
        .ok (UInt64.ofNat ms.length) S.slots.sPre := by
      change SvmStep.ok (S.slots.sPre.readU64 ACC_MEM_LO) _ = _
      rw [S.slots.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length]
    have hGe3 : UInt64.ofNat ms.length ≥ 3 := by
      have hLt : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt S.bounds.1 (by decide)
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      exact hLen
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
    have hDec := Query.decodeSlots S.slots (prefixIndex 3 hLen) (fun _ => S.nonDup _) (MemStackOr.refl _ _) hTag.1
    have hK2 : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 2)) = x.key 2 :=
      hDec.key (.account 2) trivial
    have h0Lt : 0 < ms.length := by omega
    have hSzNat : (S.slots.acct ⟨0, h0Lt⟩).data.size = PflOff.size.toNat :=
      setMatcher_pfl_size_nat S h0Lt hSz
    have hFitPfl : PortfolioHeader.matcherCtxOff.toNat + 32 ≤
        (S.slots.acct ⟨0, h0Lt⟩).data.size := by
      rw [hSzNat]
      decide
    obtain ⟨hDisj0, hSrcNw⟩ := S.slots.data_disj_keyPtr (S.nonDup ⟨0, h0Lt⟩) (S.nonDup ⟨2, by omega⟩)
      (off := PortfolioHeader.matcherCtxOff) hFitPfl
    have hDstNw : (S.slots.dataPtr 0 + PortfolioHeader.matcherCtxOff).toNat + 32 ≤ 2 ^ 64 := by
      have hSzLt : (S.slots.acct ⟨0, h0Lt⟩).data.size < 2 ^ 64 := by
        rw [hSzNat]
        decide
      have hSpan := (S.slots.slot_spanValid (S.nonDup ⟨0, h0Lt⟩)).1
      have hDataEnd : (S.slots.dataPtr 0).toNat + (S.slots.acct ⟨0, h0Lt⟩).data.size < 2 ^ 64 := by
        have h2 := hSpan.2
        rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at h2
      rw [u64_add_toNat_noWrap (by omega)]
      omega
    let fs0 : Contract.Words :=
      [(PortfolioHeader.matcherCtxOff, (x.key 2).w0),
       (PortfolioHeader.matcherCtxOff + 8, (x.key 2).w1),
       (PortfolioHeader.matcherCtxOff + 16, (x.key 2).w2),
       (PortfolioHeader.matcherCtxOff + 24, (x.key 2).w3)]
    have hRunD : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
        .ok () (Contract.writeWords (S.slots.dataPtr 0) S.slots.sPre fs0) := by
      rw [dispatch_op22 S hTag.1 hTag.2]
      unfold Core.SimpleOps.handleSetPortfolioMatcher
      rw [bind_ok hStepUnp]
      dsimp only
      rw [bind_ok hStepWr, bind_ok hStepOwnMag, bind_ok hStepOwner, bind_ok hStepNum]
      simp only [hGe3, ↓reduceIte]
      rw [bind_ok hStepNext, bind_ok hStepNd2]
      rw [show SolanaM.require true PErr.aliasedAccounts = Pure.pure () from rfl, pure_bind]
      change PortfolioHeader.copy_matcherCtx (S.slots.dataPtr 0)
        (AccountView.keyPtr (S.slots.slotPtr 2)) S.slots.sPre = _
      simpa only [fs0, hK2] using copy_matcherCtx_eq_writeWords (S.slots.dataPtr 0)
        (AccountView.keyPtr (S.slots.slotPtr 2)) S.slots.sPre hDstNw hSrcNw hDisj0
    have hFits : Contract.Fits (S.slots.acct ⟨0, h0Lt⟩).data.size fs0 :=
      setMatcher_fits_words hSzNat (x.key 2).w0 (x.key 2).w1 (x.key 2).w2 (x.key 2).w3
    refine ⟨Contract.writeWords (S.slots.dataPtr 0) S.slots.sPre fs0, hRunD, ?_⟩
    rw [VerifiedHandler.model, Query.Update.model, hEv]
    simp only [Query.Update.contract, VerifiedHandler.toUpdate, bindMatcherHandler]
    exact Contract.encode_words (i := ⟨0, h0Lt⟩) (S.nonDup ⟨0, h0Lt⟩) hFits
      (MemStackOr.refl _ _) (writeWords_memStackOr (S.nonDup ⟨0, h0Lt⟩) (MemStackOr.refl _ _) fs0 hFits) rfl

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

private theorem words_apply_ne (tgt k : Pubkey) (hNe : k ≠ tgt) (db : HandlerContract.AccountDb) :
    ∀ fs : Contract.Words, (Contract.words tgt fs).apply db k = db k
  | [] => rfl
  | f :: rest => by
    have hSub := words_apply_ne tgt k hNe ((Contract.store tgt f.1.toNat (u64ToLeBytes f.2)).apply db) rest
    simp only [Contract.words, Contract.apply] at hSub ⊢
    rw [hSub]
    simp [hNe]

private theorem commit_untouched_of_handler {ι : Type} {l : UInt64} {ρ α : Type}
    (h : VerifiedHandler ι l ρ α) {x : Query.Inputs ι} {slot : UInt64}
    {s : LeanSVM.Verify.HandlerContract.Scope} {c : Chain} (hLive : Live c s.metas)
    (hEn : (h.model x slot).Enabled (fun _ _ => False) s c.acctOrEmpty)
    {k : Pubkey} (hNe : k ≠ x.key h.target) :
    (h.model x slot).commit s c k = c.accts k := by
  simp only [Contract.commit]
  by_cases hWr : metaIsWritable s.metas k = true
  · simp only [hWr, ↓reduceIte]
    have hApp : (h.model x slot).apply c.acctOrEmpty k = c.acctOrEmpty k := by
      rw [VerifiedHandler.model, Query.Update.model]
      cases hEv : h.toUpdate.eval x slot with
      | error e =>
        rw [VerifiedHandler.model, Query.Update.model, hEv] at hEn
        simp [Query.Update.contract, Contract.Enabled] at hEn
      | ok fs =>
        simp only [Query.Update.contract, VerifiedHandler.toUpdate]
        exact words_apply_ne (x.key h.target) k hNe c.acctOrEmpty fs
    rw [hApp]
    cases hc : c.accts k with
    | none => simp [Chain.acctOrEmpty, hc]
    | some ak =>
      have hLam : ak.lamports ≠ 0 := hLive k hWr ak hc
      rw [acctOrEmpty_of_lookup hc]
      simp [hLam]
  · simp [hWr]

theorem setMatcher_backward_proved :
    ∀ c pid ms sg ix,
      LocalTxSetup c ms sg ix pid → Live c ms →
      0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
      coreOk c pid ms sg ix = true →
      ∃ pfl owner a', ms[0]? = some pfl ∧ ms[1]? = some owner ∧
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).owner = owner.key ∧
        owner.key ∈ sg ∧
        (runCore c pid ms sg ix).accts pfl.key = some a' ∧
        PortfolioHeader.readBytes a'.data =
          { PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data with
            matcherCtx := (ms[2]?.map TxAccMeta.key).getD Pubkey.zero } ∧
        portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes (c.acctOrEmpty pfl.key).data ∧
        (∀ k, k ≠ pfl.key → (runCore c pid ms sg ix).accts k = c.accts k) := by
  intro c pid ms sg ix S hLive hIx hOp hOk
  cases hRun : Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err e t =>
    simp [coreOk, Contract.succeeded, hRun] at hOk
  | ok u t =>
    cases u
    have hRunH : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO S.slots.sPre = .ok () t :=
      (dispatch_op22 S hIx hOp).symm.trans hRun
    have hFund : ExistingFunded c ms := fun k hw a ha => hLive k hw a ha
    obtain ⟨b, old, hOld, hOwn, hSig, a', hFound, _, _, hHdr, hSlots, _⟩ :=
      (Percolator.Verify.AbstractSimpleSpecs.setPortfolioMatcher_effect S.bounds hFund hRunH).1
    have hLen : 2 ≤ ms.length := b.tx.hLen
    have hk0 : (ms[0]'(by omega)).key = b.pflKey := rfl
    have hk1 : (ms[1]'(by omega)).key = b.ownerKey := rfl
    have hExec : runCore c pid ms sg ix = commitTx c ms sg t := by
      simp [runCore, executeChainTxn, hRun]
    refine ⟨ms[0]'(by omega), ms[1]'(by omega), a',
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      ?_, hSig, hExec ▸ hk0 ▸ hFound, ?_, ?_, ?_⟩
    · rw [hk0, hk1, acctOrEmpty_of_lookup hOld]
      exact hOwn
    · rw [hk0, acctOrEmpty_of_lookup hOld]
      exact hHdr
    · rw [hk0, acctOrEmpty_of_lookup hOld]
      exact hSlots
    · intro k hNe
      by_cases hLen3 : 3 ≤ ms.length
      · have hRef := setMatcher_bind_handler_refines_dispatch S hLen3 ⟨hIx, hOp⟩
        have hEn := hRef.1.mp hOk
        have hCom := hRef.2
        have hOkD : Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre) = true := hOk
        rw [hOkD] at hCom
        change (executeChainTxn c pid Core.dispatch ms sg ix).accts k = c.accts k
        rw [hCom]
        exact commit_untouched_of_handler bindMatcherHandler hLive hEn hNe
      · have hLenEq2 : ms.length = 2 := by omega
        have hRef := setMatcher_clear_handler_refines_dispatch S hLenEq2 ⟨hIx, hOp⟩
        have hEn := hRef.1.mp hOk
        have hCom := hRef.2
        have hOkD : Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre) = true := hOk
        rw [hOkD] at hCom
        change (executeChainTxn c pid Core.dispatch ms sg ix).accts k = c.accts k
        rw [hCom]
        exact commit_untouched_of_handler clearMatcherHandler hLive hEn hNe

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
  have hRef := setMatcher_bind_handler_refines_dispatch S hLen3 ⟨hIx, hOp⟩
  let x := Query.inputs c ms [ownerKey] ix pid (prefixIndex 3 hLen3)
  have hLook : c.acctOrEmpty pflKey = a := acctOrEmpty_of_lookup ha
  have hX0 : x.acct 0 = a := hLook
  have hX1 : x.key 1 = ownerKey := rfl
  have hEv : bindMatcherHandler.toUpdate.eval x 0 = .ok
      [(PortfolioHeader.matcherCtxOff, (x.key 2).w0),
       (PortfolioHeader.matcherCtxOff + 8, (x.key 2).w1),
       (PortfolioHeader.matcherCtxOff + 16, (x.key 2).w2),
       (PortfolioHeader.matcherCtxOff + 24, (x.key 2).w3)] := by
    apply (bindMatcher_eval_ok_iff x _).mpr
    refine ⟨hIx, by simp [x, Query.inputs, prefixIndex, ms, bindMatcherMetas, metaIsWritable],
      hX0 ▸ hOwn, ?_, hX0 ▸ hMag,
      by simp [x, Query.inputs, prefixIndex, ms, bindMatcherMetas],
      hX0 ▸ hX1 ▸ hPflOwn, rfl⟩
    rw [hX0, hSz]
    rfl
  have hEn : (bindMatcherHandler.model x 0).Enabled (fun _ _ => False) ⟨pid, ms, [ownerKey]⟩ c.acctOrEmpty :=
    (bindMatcherHandler.toUpdate.enabled bindMatcher_safe (prefixIndex 3 hLen3) 0).mpr ⟨_, hEv⟩
  have hOk : coreOk c pid ms [ownerKey] ix = true := hRef.1.mpr hEn
  have hLive : Live c ms := by
    intro k hWr ak hak
    have hEqK : k = pflKey := by
      simp only [ms, bindMatcherMetas, metaIsWritable, List.any_cons, List.any_nil,
        Bool.or_false, Bool.and_false, Bool.and_true, beq_iff_eq] at hWr
      exact hWr.symm
    subst hEqK
    cases ha.symm.trans hak
    exact hLam
  obtain ⟨pfl, owner, a', hp0, _, _, _, hFound, hHdr, hSlots, hUnt⟩ :=
    setMatcher_backward_proved c pid ms [ownerKey] ix S hLive hIx hOp hOk
  have hpKey : pfl.key = pflKey := by
    simp [ms, bindMatcherMetas] at hp0
    rw [← hp0]
  rw [hpKey] at hFound hHdr hSlots hUnt
  rw [hLook] at hHdr hSlots
  exact ⟨hOk, ⟨a', hFound, by simpa [ms, bindMatcherMetas] using hHdr, hSlots⟩, hUnt⟩

theorem setMatcherOwnerOnly_proved : SetMatcherOwnerOnly :=
  ⟨setMatcher_forward_proved, setMatcher_backward_proved⟩

/-! ### 5. Concrete Existential Non-Vacuity Witnesses (Kernel-Pure) -/

private abbrev witPid : Pubkey := Core.Abi.abiPid
private abbrev witMktKey : Pubkey := Core.Abi.abiMktKey
private abbrev witPflKey : Pubkey := Core.Abi.abiPflKey
private abbrev witOwnerKey : Pubkey := Core.Abi.abiOwnerKey
private abbrev witMatcherKey : Pubkey := Core.Abi.abiMatcherKey
private abbrev witMktAcct : ChainAcct := Core.Abi.mkMarketAcct 0 0 0
private abbrev witPflAcct : ChainAcct := Core.Abi.mkPortfolioAcct witOwnerKey Pubkey.zero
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
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, a', hS, by decide, rfl, ha, hNe, hOk, hFound, by rw [hRead]⟩

theorem setMatcherRejectsUnsignedNV_proved : SetMatcherRejectsUnsignedNV := by
  obtain ⟨_, _, hOwn, _⟩ := witPfl_props
  have hS := witPfl_localSetup []
  have ha := witPfl_lookup
  obtain ⟨hFail, hKeep⟩ := setMatcherRejectsUnsigned_proved
    witPflChain witPid ⟨witPflKey, true⟩ ⟨witOwnerKey, false⟩ [⟨witMatcherKey, false⟩]
    [] ⟨#[IxOp.setPortfolioMatcher]⟩ hS (by decide) rfl (by simp)
  exact ⟨witPflChain, witPid, witPflKey, witOwnerKey, witMatcherKey,
    ⟨#[IxOp.setPortfolioMatcher]⟩, witPflAcct, hS, by decide, rfl, ha, hOwn, hFail, hKeep⟩

/-! ### 6. Master Audit Proof -/

theorem audit_complete : Percolator.Core.Audit.AllPromises := by
  unfold Percolator.Core.Audit.AllPromises
  let ⟨p9, p9r, p24, p24r, p25, p25r, p21, p21r,
       nv9, nv9r, nv24, nv24r, nv25, nv25r, nv21, nv21r⟩ := bufferAndIns_complete
  let ⟨p0, p0r, p5, p5r, p4, p4r, p2, p2r, p19, p19r,
       nv0, nv0r, nv5, nv5r, nv4, nv4r, nv2, nv2r, nv19, nv19r⟩ := adminAndOracle_complete
  let ⟨p16, p16r, p13, p13r, p17, p17r,
       nv16, nv16r, nv13, nv13r, nv17, nv17r⟩ := windDown_complete
  exact ⟨startWindDownPermissionless_proved,
   startWindDownRejectsFresh_proved,
   setMatcherOwnerOnly_proved,
   setMatcherRejectsUnsigned_proved,
   withdrawCollateralBooksAndOwner_proved,
   withdrawCollateralIMAtCurrentMarks_proved,
   withdrawCollateralRejectsUnsigned_proved,
   depositCollateralBooksAndOwner_proved,
   depositCollateralRejectsUnsigned_proved,
   depositInsuranceBooksAndSolvency_proved,
   depositInsuranceRejectsUnsigned_proved,
   p9, p9r, p24, p24r, p25, p25r, p21, p21r,
   p0, p0r, p5, p5r, p4, p4r, p2, p2r, p19, p19r,
   p16, p16r, p13, p13r, p17, p17r,
   startWindDownPermissionlessNV_proved,
   startWindDownRejectsFreshNV_proved,
   setMatcherOwnerOnlyNV_proved,
   setMatcherRejectsUnsignedNV_proved,
   withdrawCollateralBooksAndOwnerNV_proved,
   withdrawCollateralIMAtCurrentMarksNV_proved,
   withdrawCollateralRejectsUnsignedNV_proved,
   depositCollateralBooksAndOwnerNV_proved,
   depositCollateralRejectsUnsignedNV_proved,
   depositInsuranceBooksAndSolvencyNV_proved,
   depositInsuranceRejectsUnsignedNV_proved,
   nv9, nv9r, nv24, nv24r, nv25, nv25r, nv21, nv21r,
   nv0, nv0r, nv5, nv5r, nv4, nv4r, nv2, nv2r, nv19, nv19r,
   nv16, nv16r, nv13, nv13r, nv17, nv17r⟩

end Percolator.Core.Proofs
