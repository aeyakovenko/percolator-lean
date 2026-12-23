import Percolator.Governance.Proofs.GovDslEq
import Percolator.Governance.Proofs.Helpers

/-!
# Percolator.Governance.Proofs.Governance

Kernel-checked universal proofs of the core protocol promises in `Percolator.Governance.Audit`:
1. `FinalizeProposalIff` (Op 5 exact `↔` spec, `#128` `VerifiedHandlerEv`)
2. `VetoProposalIff` (Op 10 exact `↔` spec, `#128` `VerifiedHandlerNEv 2`)
3. `EscrowLedgerPreservedAcrossLocalOps` (`DslLedger.LedgerSpec` solvency over Ops 5 & 10)
4. `GovernanceRejectsUnknownOpcode` (complete dispatch rejection for `ix.size = 0 ∨ op ≥ 11`)
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Svm.Decl
open LeanSVM.Verify
open LeanSVM.Verify.Query
open LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent
open LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslLedger
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 6. Universal Promise 1: Op 5 (`FinalizeProposal`) Exact `↔` Spec -/

private theorem metaIsWritable_head {m : TxAccMeta} {rest : List TxAccMeta}
    (hNd : ((m :: rest).map TxAccMeta.key).Nodup) :
    metaIsWritable (m :: rest) m.key = m.isWritable := by
  have hNotMem : ∀ x ∈ rest, x.key ≠ m.key := by
    intro x hx hEq
    have h1 := (List.nodup_cons.mp hNd).1
    exact h1 (hEq ▸ List.mem_map_of_mem hx)
  unfold metaIsWritable
  simp only [List.any_cons, beq_self_eq_true, Bool.true_and]
  have hRest : rest.any (fun x => x.key == m.key && x.isWritable) = false := by
    rw [List.any_eq_false]
    intro x hx
    simp [hNotMem x hx]
  rw [hRest, Bool.or_false]

private theorem metaIsWritable_second {m0 m1 : TxAccMeta} {rest : List TxAccMeta}
    (hNd : ((m0 :: m1 :: rest).map TxAccMeta.key).Nodup) :
    metaIsWritable (m0 :: m1 :: rest) m1.key = m1.isWritable := by
  have hNd' : m0.key ∉ ((m1 :: rest).map TxAccMeta.key) ∧
      ((m1 :: rest).map TxAccMeta.key).Nodup := List.nodup_cons.mp hNd
  have h01 : m0.key ≠ m1.key := fun hEq => hNd'.1 (by simp [hEq])
  have h01B : (m0.key == m1.key) = false := beq_eq_false_iff_ne.mpr h01
  have hRest := metaIsWritable_head hNd'.2
  unfold metaIsWritable at hRest ⊢
  simp only [List.any_cons, h01B, Bool.false_and, Bool.false_or]
  exact hRest

private theorem except_check_ok_g {cond : Bool} {err : UInt64} {α : Type} {k : Unit → Except UInt64 α}
    {v : α} (h : ((if cond then Except.ok () else Except.error err) >>= k) = .ok v) :
    cond = true ∧ k () = .ok v := by
  cases cond with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem finalize_eval_extra {c : Chain} {pid : Pubkey} {prop realm mint : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: realm :: mint :: rest) sg ix)
    {fs : Contract.Words} {ev : DeclEvent}
    (hEv : finalizeProposalHandler.toUpdateEv.eval
      (Query.inputs c (prop :: realm :: mint :: rest) sg ix pid
        (prefixIndex 3 (by simp : 3 ≤ (prop :: realm :: mint :: rest).length))) c.slot =
      .ok (fs, ev)) :
    prop.isWritable = true ∧ (c.acctOrEmpty prop.key).lamports ≠ 0 ∧
    (c.acctOrEmpty realm.key).owner = pid ∧ (c.acctOrEmpty realm.key).lamports ≠ 0 ∧
    (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat ∧
    (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC ∧
    82 ≤ (c.acctOrEmpty mint.key).data.size := by
  obtain ⟨_, a, hFull, _, _, _, _⟩ :=
    (finalizeProposalHandler.toUpdateEv.eval_ok_iff _ _ _ _).mp hEv
  obtain ⟨hSatAll, _, hReadOk⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ a).mp hFull
  have hSat0 := hSatAll (0, propWritableSpec) (by simp [finalizeProposalHandler])
  have hSat1 := hSatAll (1, realmReadSpec) (by simp [finalizeProposalHandler])
  have hSat2 := hSatAll (2, mintMinSpec) (by simp [finalizeProposalHandler])
  have hWr : prop.isWritable = true := by
    have hM : metaIsWritable (prop :: realm :: mint :: rest) prop.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.writable rfl
    rwa [metaIsWritable_head hB.2] at hM
  have hSz1 : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    change ((if UInt64.ofNat (c.acctOrEmpty prop.key).data.size == GovProposal.size
        then Except.ok () else Except.error Err.invalidAccountData) >>= _) = .ok a at hReadOk
    obtain ⟨_, hReadOk⟩ := except_check_ok_g hReadOk
    obtain ⟨h1, _⟩ := except_check_ok_g hReadOk
    have hU := of_decide_eq_true h1
    have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp)
    simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hMintSz : 82 ≤ (c.acctOrEmpty mint.key).data.size := by
    have hMin := hSat2.minSize (by decide)
    have hLt := acct_size_lt_pow64 hB.1 (m := mint) (by simp)
    have hNat := UInt64.le_iff_toNat_le.mp hMin
    simpa [mintMinSpec, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using hNat
  refine ⟨hWr,
    by simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.lamports rfl,
    by simpa [realmReadSpec, Query.inputs, prefixIndex, List.getElem_cons_zero,
      List.getElem_cons_succ] using hSat1.owner,
    by simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ] using hSat1.lamports rfl,
    hSz1,
    by simpa [realmReadSpec, Query.inputs, prefixIndex, List.getElem_cons_zero,
      List.getElem_cons_succ, GovRealm.readBytes, GovRealm.magicOff] using hSat1.tag _ _ rfl,
    hMintSz⟩

private theorem finalize_eval_of_guard {c : Chain} {pid : Pubkey} {prop realm mint : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: realm :: mint :: rest) sg ix) (hPos : 0 < ix.size)
    (hWr : prop.isWritable = true)
    (hPOwn : (c.acctOrEmpty prop.key).owner = pid)
    (hPLam : (c.acctOrEmpty prop.key).lamports ≠ 0)
    (hPSz : (c.acctOrEmpty prop.key).data.size = GovProposal.size.toNat)
    (hPMag : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).magic = GOV_PROP_MAGIC)
    (hROwn : (c.acctOrEmpty realm.key).owner = pid)
    (hRLam : (c.acctOrEmpty realm.key).lamports ≠ 0)
    (hRSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat)
    (hRMag : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC)
    (hMSz : 82 ≤ (c.acctOrEmpty mint.key).data.size)
    (hRealm : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).realm = realm.key)
    (hMint : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key)
    (hKind : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).actionKind ≠ 3)
    (hPass : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).passed = 0)
    (hAdd : (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64)
    (hSlot : c.slot.toNat <
      (GovProposal.readBytes (c.acctOrEmpty prop.key).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat)
    (hMaj : max (GovProposal.readBytes (c.acctOrEmpty prop.key).data).snapshotSupply.toNat
      (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36).toNat <
      2 * (GovProposal.readBytes (c.acctOrEmpty prop.key).data).yesVotes.toNat) :
    ∃ res, finalizeProposalHandler.toUpdateEv.eval
      (Query.inputs c (prop :: realm :: mint :: rest) sg ix pid
        (prefixIndex 3 (by simp : 3 ≤ (prop :: realm :: mint :: rest).length))) c.slot = .ok res := by
  let ms := prop :: realm :: mint :: rest
  let x := Query.inputs c ms sg ix pid (prefixIndex 3 (by simp [ms]))
  let p0 := GovProposal.readBytes (c.acctOrEmpty prop.key).data
  let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
  let a : FinalizeRead := ⟨byteArrayReadU64 (c.acctOrEmpty prop.key).data 0, p0.passed,
    p0.actionKind, p0.votingEndSlot, p0.snapshotSupply, p0.yesVotes,
    r0.votingPeriodSlots, byteArrayReadU64 (c.acctOrEmpty mint.key).data 36⟩
  let b := patchPassedWord0 a.w0 1
  refine ⟨([(0, b)], DeclEvent.silent), ?_⟩
  rw [finalizeProposalHandler.toUpdateEv.eval_ok_iff]
  refine ⟨hPos, a, ?_, b, ?_, rfl, rfl⟩
  · dsimp only [VerifiedHandlerEv.toUpdateEv]
    rw [guardedRead_eval_ok_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [finalizeProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · refine ⟨fun _ => by
          simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
            metaIsWritable_head hB.2] using hWr,
          fun h => Bool.noConfusion h,
          by simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
            propWritableSpec] using hPOwn,
          fun _ => by
            simp [Query.inputs, prefixIndex, List.getElem_cons_zero, propWritableSpec, hPSz],
          fun _ _ h => (by cases h),
          fun off exp h => by
            simp only [propWritableSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
              GovProposal.magicOff, GovProposal.readBytes] using hPMag,
          fun _ => by
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms] using hPLam,
          fun _ h => nomatch h⟩
      · refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
          by simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
            ms, realmReadSpec] using hROwn,
          fun _ => by
            simp [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              realmReadSpec, hRSz],
          fun _ _ h => (by cases h),
          fun off exp h => by
            simp only [realmReadSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              ms, GovRealm.magicOff, GovRealm.readBytes] using hRMag,
          fun _ => by
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ, ms] using hRLam,
          fun _ h => nomatch h⟩
      · refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, trivial,
          fun _ => by
            have hLt := acct_size_lt_pow64 hB.1 (m := mint) (by simp)
            rw [UInt64.le_iff_toNat_le]
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              ms, mintMinSpec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using hMSz,
          fun _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun h => Bool.noConfusion h,
          fun _ h => nomatch h⟩
    · intro p hp
      have hNd := hB.2
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
      simp only [finalizeProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.1.1
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.1.2.1
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.2.1.1
    · dsimp only [finalizeProposalHandler, Query.check, Query.size, Query.same, Query.word,
        Query.byte, Key.get, Bind.bind, Query.bind, Pure.pure, Query.pure, Query.eval,
        x, Query.inputs, prefixIndex, ms]
      simp [Except.bind, hPSz, hRSz,
        show byteArrayReadPubkey (c.acctOrEmpty prop.key).data GovProposal.realmOff.toNat = realm.key
          from hRealm,
        show byteArrayReadPubkey (c.acctOrEmpty realm.key).data GovRealm.mintOff.toNat = mint.key
          from hMint, a, p0, r0, GovProposal.readBytes, GovRealm.readBytes]
  · simp only [VerifiedHandlerEv.toUpdateEv, finalizeProposalHandler, checkedAdd, requireLt,
      Scalar.require, Bind.bind, Scalar.bind, Pure.pure, Scalar.pure]
    have hSlotU : decide (c.slot < a.endSlot + a.period) = true := by
      rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hAdd]
      exact hSlot
    have hKindB : (a.actionKind != 3) = true := bne_iff_ne.mpr hKind
    have hPassB : (a.passed == 0) = true := beq_iff_eq.mpr hPass
    have hMajB : strictMajority a.yesVotes a.snapshot a.liveSupply = true :=
      (strictMajority_iff_nat _ _ _).mpr hMaj
    have hAddA : a.endSlot.toNat + a.period.toNat < 2 ^ 64 := hAdd
    have hSlotL : c.slot < a.endSlot + a.period := of_decide_eq_true hSlotU
    simp [Except.bind, hAddA, hSlotL, hKindB, hPassB, hMajB, b]

theorem finalizeProposalIff_proved : FinalizeProposalIff := by
  intro c pid prop realm mint rest sg ix ms hB hPos hOp
  have hLen : 3 ≤ ms.length := by simp [ms]
  have hOut := finalize_outcome (pid := pid) hB hLen hPos hOp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hOk
    have hEn := hOut.1.mp hOk
    unfold VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords at hEn
    cases hEv : finalizeProposalHandler.toUpdateEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) c.slot with
    | error _ =>
      rw [hEv] at hEn
      exact Bool.noConfusion hEn
    | ok res =>
      rcases res with ⟨fs, ev⟩
      obtain ⟨F, _, _⟩ := finalize_eval_extract hB hEv
      obtain ⟨hWr, hPLam, hROwn, hRLam, hRSz, hRMag, hMSz⟩ := finalize_eval_extra hB hEv
      exact ⟨hWr, F.propOwn, hPLam, F.propSz,
        by simpa [GovProposal.readBytes, GovProposal.magicOff] using F.propMag,
        hROwn, hRLam, hRSz, hRMag, hMSz, F.realmEq, F.mintEq, F.actNe, F.passed0, F.addOk, F.slotLt,
        (strictMajority_iff_nat _ _ _).mp F.majOk⟩
  · intro hG
    obtain ⟨hWr, hPOwn, hPLam, hPSz, hPMag, hROwn, hRLam, hRSz, hRMag, hMSz, hRealm, hMint,
      hKind, hPass, hAdd, hSlot, hMaj⟩ := hG
    obtain ⟨⟨fs, ev⟩, hEv⟩ := finalize_eval_of_guard hB hPos hWr hPOwn hPLam hPSz hPMag
      hROwn hRLam hRSz hRMag hMSz hRealm hMint hKind hPass hAdd hSlot hMaj
    apply hOut.1.mpr
    rw [finalize_model_eq hEv]
    obtain ⟨_, hWrM, hFs⟩ := finalize_eval_extract hB hEv
    rw [hFs]
    simp only [Contract.words, Contract.Enabled, Query.inputs, prefixIndex,
      Fin.val_zero, List.getElem_cons_zero, u64ToLeBytes, List.length_cons, List.length_nil]
    refine ⟨⟨hWrM, hPOwn, ?_⟩, trivial⟩
    rw [hPSz]
    decide
  · intro hFalse
    simpa [hFalse] using hOut.2
  · intro hOk hLamProp
    have hEn := hOut.1.mp hOk
    unfold VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords at hEn
    cases hEv : finalizeProposalHandler.toUpdateEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) c.slot with
    | error _ =>
      rw [hEv] at hEn
      exact Bool.noConfusion hEn
    | ok res =>
      rcases res with ⟨fs, ev⟩
      obtain ⟨F, hWr, hFs⟩ := finalize_eval_extract hB hEv
      have hMod := finalize_model_eq hEv
      have hCommit : (runGov c pid ms sg ix).accts =
          (Contract.words prop.key fs).commit ⟨pid, ms, sg⟩ c := by
        have hc := hOut.2
        simp only [hOk, ↓reduceIte, hMod] at hc
        exact hc
      refine ⟨?_, ?_⟩
      · let p' := { c.acctOrEmpty prop.key with
          data := HandlerContract.patch (c.acctOrEmpty prop.key).data 0
            (u64ToLeBytes (patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty prop.key).data 0) 1)) }
        have hAt : (runGov c pid ms sg ix).accts prop.key = some p' := by
          rw [hCommit, hFs, commit_eq_of_apply (apply_words_single _ _ _)]
          simp [ms, hWr, beq_iff_eq, hLamProp, p']
        have hRead' := readBytes_patchPassedWord0 (status := 1) F.propSz
        refine ⟨p', hAt, ⟨F.propOwn, (HandlerContract.patch_size _ _ _).trans F.propSz,
          ?_, ?_, ?_⟩, hRead'⟩
        · rw [hRead']
          simpa [GovProposal.readBytes, GovProposal.magicOff] using F.propMag
        · rw [hRead']
          exact F.realmEq
        · rw [hRead']
      · intro k acct hNe hOld hLam
        rw [hCommit, hFs]
        refine commit_apply_nonTarget ?_ hOld hLam
        simp [Contract.words, Contract.apply, hNe]

/-! ### 7. Universal Promise 2: Op 10 (`VetoProposal`) Exact `↔` Spec -/

private theorem veto_eval_extra {c : Chain} {pid : Pubkey}
    {vetoProp origProp realm mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (vetoProp :: origProp :: realm :: mint :: rest) sg ix)
    {fs : Fin 2 → Contract.Words} {ev : DeclEvent}
    (hEv : vetoProposalHandler.toUpdateNEv.eval
      (Query.inputs c (vetoProp :: origProp :: realm :: mint :: rest) sg ix pid
        (prefixIndex 4 (by simp : 4 ≤ (vetoProp :: origProp :: realm :: mint :: rest).length)))
      c.slot = .ok (fs, ev)) :
    vetoProp.isWritable = true ∧ origProp.isWritable = true ∧
    (c.acctOrEmpty vetoProp.key).lamports ≠ 0 ∧ (c.acctOrEmpty origProp.key).lamports ≠ 0 ∧
    (c.acctOrEmpty realm.key).owner = pid ∧ (c.acctOrEmpty realm.key).lamports ≠ 0 ∧
    (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat ∧
    (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC ∧
    82 ≤ (c.acctOrEmpty mint.key).data.size := by
  obtain ⟨_, a, hFull, _, _, _, _⟩ :=
    (vetoProposalHandler.toUpdateNEv.eval_ok_iff _ _ _ _).mp hEv
  obtain ⟨hSatAll, _, hReadOk⟩ := (guardedRead_eval_ok_iff _ _ _ _ _ a).mp hFull
  have hSat0 := hSatAll (0, propWritableSpec) (by simp [vetoProposalHandler])
  have hSat1 := hSatAll (1, propWritableSpec) (by simp [vetoProposalHandler])
  have hSat2 := hSatAll (2, realmReadSpec) (by simp [vetoProposalHandler])
  have hSat3 := hSatAll (3, mintMinSpec) (by simp [vetoProposalHandler])
  have hWr0 : vetoProp.isWritable = true := by
    have hM : metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) vetoProp.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.writable rfl
    rwa [metaIsWritable_head hB.2] at hM
  have hWr1 : origProp.isWritable = true := by
    have hM : metaIsWritable (vetoProp :: origProp :: realm :: mint :: rest) origProp.key = true := by
      simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ] using
        hSat1.writable rfl
    rwa [metaIsWritable_second hB.2] at hM
  have hSz2 : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat := by
    change ((if UInt64.ofNat (c.acctOrEmpty vetoProp.key).data.size == GovProposal.size
        then Except.ok () else Except.error Err.invalidAccountData) >>= _) = .ok a at hReadOk
    obtain ⟨_, hReadOk⟩ := except_check_ok_g hReadOk
    obtain ⟨_, hReadOk⟩ := except_check_ok_g hReadOk
    obtain ⟨h2, _⟩ := except_check_ok_g hReadOk
    have hU := of_decide_eq_true h2
    have hLt := acct_size_lt_pow64 hB.1 (m := realm) (by simp)
    simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
  have hMintSz : 82 ≤ (c.acctOrEmpty mint.key).data.size := by
    have hMin := hSat3.minSize (by decide)
    have hLt := acct_size_lt_pow64 hB.1 (m := mint) (by simp)
    have hNat := UInt64.le_iff_toNat_le.mp hMin
    simpa [mintMinSpec, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
      show (3 : Fin 4).val = 3 from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using hNat
  refine ⟨hWr0, hWr1,
    by simpa [Query.inputs, prefixIndex, List.getElem_cons_zero] using hSat0.lamports rfl,
    by simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ] using hSat1.lamports rfl,
    by simpa [realmReadSpec, Query.inputs, prefixIndex, List.getElem_cons_zero,
      List.getElem_cons_succ] using hSat2.owner,
    by simpa [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ] using hSat2.lamports rfl,
    hSz2,
    by simpa [realmReadSpec, Query.inputs, prefixIndex, List.getElem_cons_zero,
      List.getElem_cons_succ, GovRealm.readBytes, GovRealm.magicOff] using hSat2.tag _ _ rfl,
    hMintSz⟩

private theorem veto_eval_of_guard {c : Chain} {pid : Pubkey}
    {vetoProp origProp realm mint : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (vetoProp :: origProp :: realm :: mint :: rest) sg ix) (hPos : 0 < ix.size)
    (hWr0 : vetoProp.isWritable = true) (hWr1 : origProp.isWritable = true)
    (hVpOwn : (c.acctOrEmpty vetoProp.key).owner = pid)
    (hVpLam : (c.acctOrEmpty vetoProp.key).lamports ≠ 0)
    (hVpSz : (c.acctOrEmpty vetoProp.key).data.size = GovProposal.size.toNat)
    (hVpMag : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).magic = GOV_PROP_MAGIC)
    (hOpOwn : (c.acctOrEmpty origProp.key).owner = pid)
    (hOpLam : (c.acctOrEmpty origProp.key).lamports ≠ 0)
    (hOpSz : (c.acctOrEmpty origProp.key).data.size = GovProposal.size.toNat)
    (hOpMag : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).magic = GOV_PROP_MAGIC)
    (hROwn : (c.acctOrEmpty realm.key).owner = pid)
    (hRLam : (c.acctOrEmpty realm.key).lamports ≠ 0)
    (hRSz : (c.acctOrEmpty realm.key).data.size = GovRealm.size.toNat)
    (hRMag : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).magic = GOV_REALM_MAGIC)
    (hMSz : 82 ≤ (c.acctOrEmpty mint.key).data.size)
    (hVpRealm : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).realm = realm.key)
    (hOpRealm : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).realm = realm.key)
    (hMint : (GovRealm.readBytes (c.acctOrEmpty realm.key).data).mint = mint.key)
    (hTgt : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).targetKey = origProp.key)
    (hVpKind : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).actionKind = 3)
    (hOpKind : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).actionKind ≠ 3)
    (hVpPass : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).passed = 0)
    (hOpPass : (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).passed = 1)
    (hAdd : (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat < 2 ^ 64)
    (hSlot : c.slot.toNat <
      (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).votingEndSlot.toNat +
      (GovRealm.readBytes (c.acctOrEmpty realm.key).data).votingPeriodSlots.toNat)
    (hMaj : strictVetoMajority
      (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).yesVotes
      (GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data).snapshotSupply
      (byteArrayReadU64 (c.acctOrEmpty mint.key).data 36)
      (GovProposal.readBytes (c.acctOrEmpty origProp.key).data).yesVotes = true) :
    ∃ res, vetoProposalHandler.toUpdateNEv.eval
      (Query.inputs c (vetoProp :: origProp :: realm :: mint :: rest) sg ix pid
        (prefixIndex 4 (by simp : 4 ≤ (vetoProp :: origProp :: realm :: mint :: rest).length)))
      c.slot = .ok res := by
  let ms := vetoProp :: origProp :: realm :: mint :: rest
  let x := Query.inputs c ms sg ix pid (prefixIndex 4 (by simp [ms]))
  let vp0 := GovProposal.readBytes (c.acctOrEmpty vetoProp.key).data
  let op0 := GovProposal.readBytes (c.acctOrEmpty origProp.key).data
  let r0 := GovRealm.readBytes (c.acctOrEmpty realm.key).data
  let a : VetoRead := ⟨byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0,
    byteArrayReadU64 (c.acctOrEmpty origProp.key).data 0, vp0.actionKind, op0.actionKind,
    vp0.passed, op0.passed, vp0.votingEndSlot, r0.votingPeriodSlots, vp0.snapshotSupply,
    vp0.yesVotes, op0.yesVotes, byteArrayReadU64 (c.acctOrEmpty mint.key).data 36⟩
  let b := (patchPassedWord0 a.vpW0 1, patchPassedWord0 a.opW0 2)
  refine ⟨(fun i : Fin 2 => match i.val with | 0 => [(0, b.1)] | _ => [(0, b.2)],
    DeclEvent.silent), ?_⟩
  rw [vetoProposalHandler.toUpdateNEv.eval_ok_iff]
  refine ⟨hPos, a, ?_, b, ?_, ?_, rfl⟩
  · dsimp only [VerifiedHandlerNEv.toUpdateNEv]
    rw [guardedRead_eval_ok_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [vetoProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine ⟨fun _ => by
          simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
            metaIsWritable_head hB.2] using hWr0,
          fun h => Bool.noConfusion h,
          by simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
            propWritableSpec] using hVpOwn,
          fun _ => by
            simp [Query.inputs, prefixIndex, List.getElem_cons_zero, propWritableSpec, hVpSz],
          fun _ _ h => (by cases h),
          fun off exp h => by
            simp only [propWritableSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms,
              GovProposal.magicOff, GovProposal.readBytes] using hVpMag,
          fun _ => by
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, ms] using hVpLam,
          fun _ h => nomatch h⟩
      · refine ⟨fun _ => by
          simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
            ms, metaIsWritable_second hB.2] using hWr1,
          fun h => Bool.noConfusion h,
          by simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
            ms, propWritableSpec] using hOpOwn,
          fun _ => by
            simp [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              propWritableSpec, hOpSz],
          fun _ _ h => (by cases h),
          fun off exp h => by
            simp only [propWritableSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              ms, GovProposal.magicOff, GovProposal.readBytes] using hOpMag,
          fun _ => by
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ, ms] using hOpLam,
          fun _ h => nomatch h⟩
      · refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
          by simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
            ms, realmReadSpec] using hROwn,
          fun _ => by
            simp [Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              realmReadSpec, hRSz],
          fun _ _ h => (by cases h),
          fun off exp h => by
            simp only [realmReadSpec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              ms, GovRealm.magicOff, GovRealm.readBytes] using hRMag,
          fun _ => by
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ, ms] using hRLam,
          fun _ h => nomatch h⟩
      · refine ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, trivial,
          fun _ => by
            have hLt := acct_size_lt_pow64 hB.1 (m := mint) (by simp)
            rw [UInt64.le_iff_toNat_le]
            simpa [x, Query.inputs, prefixIndex, List.getElem_cons_zero, List.getElem_cons_succ,
              show (3 : Fin 4).val = 3 from rfl, ms, mintMinSpec, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt hLt] using hMSz,
          fun _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun h => Bool.noConfusion h,
          fun _ h => nomatch h⟩
    · intro p hp
      have hNd := hB.2
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
      simp only [vetoProposalHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.1.1
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.1.2.1
      · simpa [x, Query.inputs, prefixIndex, ms, show (3 : Fin 4).val = 3 from rfl] using hNd.1.2.2.1
      · simpa [x, Query.inputs, prefixIndex, ms] using hNd.2.1.1
      · simpa [x, Query.inputs, prefixIndex, ms, show (3 : Fin 4).val = 3 from rfl] using hNd.2.1.2.1
      · simpa [x, Query.inputs, prefixIndex, ms, show (3 : Fin 4).val = 3 from rfl] using hNd.2.2.1.1
    · dsimp only [vetoProposalHandler, Query.check, Query.size, Query.same, Query.word,
        Query.byte, Key.get, Bind.bind, Query.bind, Pure.pure, Query.pure, Query.eval,
        x, Query.inputs, prefixIndex, ms]
      simp [Except.bind, show (3 : Fin 4).val = 3 from rfl, hVpSz, hOpSz, hRSz,
        show byteArrayReadPubkey (c.acctOrEmpty vetoProp.key).data GovProposal.realmOff.toNat = realm.key
          from hVpRealm,
        show byteArrayReadPubkey (c.acctOrEmpty origProp.key).data GovProposal.realmOff.toNat = realm.key
          from hOpRealm,
        show byteArrayReadPubkey (c.acctOrEmpty realm.key).data GovRealm.mintOff.toNat = mint.key
          from hMint,
        show byteArrayReadPubkey (c.acctOrEmpty vetoProp.key).data GovProposal.targetKeyOff.toNat = origProp.key
          from hTgt, a, vp0, op0, r0, GovProposal.readBytes, GovRealm.readBytes]
  · simp only [VerifiedHandlerNEv.toUpdateNEv, vetoProposalHandler, checkedAdd, requireLt,
      Scalar.require, Bind.bind, Scalar.bind, Pure.pure, Scalar.pure]
    have hSlotU : decide (c.slot < a.vetoEndSlot + a.period) = true := by
      rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt hAdd]
      exact hSlot
    have hVK : (a.vpKind == 3) = true := beq_iff_eq.mpr hVpKind
    have hOK : (a.opKind != 3) = true := bne_iff_ne.mpr hOpKind
    have hVP : (a.vpPassed == 0) = true := beq_iff_eq.mpr hVpPass
    have hOP : (a.opPassed == 1) = true := beq_iff_eq.mpr hOpPass
    have hAddA : a.vetoEndSlot.toNat + a.period.toNat < 2 ^ 64 := hAdd
    have hMajA : strictVetoMajority a.vetoYes a.vetoSnapshot a.liveSupply a.origYes = true := hMaj
    have hSlotL : c.slot < a.vetoEndSlot + a.period := of_decide_eq_true hSlotU
    simp [Except.bind, hVK, hOK, hVP, hOP, hAddA, hSlotL, hMajA, b]
  · funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

theorem vetoProposalIff_proved : VetoProposalIff := by
  intro c pid vetoProp origProp realm mint rest sg ix ms hB hPos hOp
  have hLen : 4 ≤ ms.length := by simp [ms]
  have hOut := veto_outcome (pid := pid) hB hLen hPos hOp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hOk
    have hEn := hOut.1.mp hOk
    unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateNEv.evalWords at hEn
    cases hEv : vetoProposalHandler.toUpdateNEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) c.slot with
    | error _ =>
      rw [hEv] at hEn
      exact Bool.noConfusion hEn
    | ok res =>
      rcases res with ⟨fs, ev⟩
      obtain ⟨F, _, _, _, _⟩ := veto_eval_extract hB hEv
      obtain ⟨hWr0, hWr1, hVpLam, hOpLam, hROwn, hRLam, hRSz, hRMag, hMSz⟩ := veto_eval_extra hB hEv
      exact ⟨hWr0, hWr1, F.vpOwn, hVpLam, F.vpSz,
        by simpa [GovProposal.readBytes, GovProposal.magicOff] using F.vpMag,
        F.opOwn, hOpLam, F.opSz,
        by simpa [GovProposal.readBytes, GovProposal.magicOff] using F.opMag,
        hROwn, hRLam, hRSz, hRMag, hMSz, F.vpRealm, F.opRealm, F.mintEq, F.tgtEq,
        F.vpKind, F.opKind, F.vpPassed, F.opPassed, F.addOk, F.slotLt, F.majOk⟩
  · intro hG
    obtain ⟨hWr0, hWr1, hVpOwn, hVpLam, hVpSz, hVpMag, hOpOwn, hOpLam, hOpSz,
      hOpMag, hROwn, hRLam, hRSz, hRMag,
      hMSz, hVpR, hOpR, hMint, hTgt, hVpK, hOpK, hVpP, hOpP, hAdd, hSlot, hMaj⟩ := hG
    obtain ⟨⟨fs, ev⟩, hEv⟩ := veto_eval_of_guard hB hPos hWr0 hWr1 hVpOwn hVpLam hVpSz hVpMag
      hOpOwn hOpLam hOpSz hOpMag hROwn hRLam hRSz hRMag hMSz hVpR hOpR hMint hTgt
      hVpK hOpK hVpP hOpP hAdd hSlot hMaj
    apply hOut.1.mpr
    rw [veto_model_eq hEv]
    obtain ⟨F, hWrM0, hWrM1, hFs0, hFs1⟩ := veto_eval_extract hB hEv
    rw [hFs0, hFs1]
    have hEn0 : Contract.Enabled (fun _ _ => False) (Contract.words vetoProp.key
        [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)])
        ⟨pid, ms, sg⟩ c.acctOrEmpty := by
      simp only [Contract.words, Contract.Enabled, u64ToLeBytes, List.length_cons, List.length_nil]
      refine ⟨⟨hWrM0, hVpOwn, ?_⟩, trivial⟩
      rw [hVpSz]
      decide
    have hEn1 : Contract.Enabled (fun _ _ => False) (Contract.words origProp.key
        [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty origProp.key).data 0) 2)])
        ⟨pid, ms, sg⟩ ((Contract.words vetoProp.key
        [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)]).apply
          c.acctOrEmpty) := by
      have hSame : (Contract.words vetoProp.key
          [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)]).apply
            c.acctOrEmpty origProp.key = c.acctOrEmpty origProp.key :=
        apply_words_single_ne (Ne.symm F.ne01) _ _
      simp only [Contract.words, Contract.Enabled, u64ToLeBytes, List.length_cons, List.length_nil]
      change (metaIsWritable ms origProp.key = true ∧
        ((Contract.words vetoProp.key
          [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)]).apply
            c.acctOrEmpty origProp.key).owner = pid ∧
        UInt64.toNat 0 + 8 ≤
        ((Contract.words vetoProp.key
          [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)]).apply
            c.acctOrEmpty origProp.key).data.size) ∧ True
      rw [hSame]
      refine ⟨⟨hWrM1, hOpOwn, ?_⟩, trivial⟩
      rw [hOpSz]
      decide
    have hApp : ((Contract.require true).seq (Contract.words vetoProp.key
          [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)])).apply
        c.acctOrEmpty = (Contract.words vetoProp.key
          [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)]).apply
        c.acctOrEmpty := rfl
    change Contract.Enabled (fun _ _ => False)
      (((Contract.require true).seq (Contract.words vetoProp.key
        [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)])).seq
        (Contract.words origProp.key
        [(0, patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty origProp.key).data 0) 2)]))
      ⟨pid, ms, sg⟩ c.acctOrEmpty
    exact ⟨⟨rfl, hEn0⟩, hApp ▸ hEn1⟩
  · intro hFalse
    simpa [hFalse] using hOut.2
  · intro hOk hLamVp hLamOp
    have hEn := hOut.1.mp hOk
    unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateNEv.evalWords at hEn
    cases hEv : vetoProposalHandler.toUpdateNEv.eval
        (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) c.slot with
    | error _ =>
      rw [hEv] at hEn
      exact Bool.noConfusion hEn
    | ok res =>
      rcases res with ⟨fs, ev⟩
      obtain ⟨F, hWr0, hWr1, hFs0, hFs1⟩ := veto_eval_extract hB hEv
      have hMod := veto_model_eq hEv
      have hCommit : (runGov c pid ms sg ix).accts =
          (Contract.seq (Contract.seq (.require true) (Contract.words vetoProp.key (fs 0)))
            (Contract.words origProp.key (fs 1))).commit ⟨pid, ms, sg⟩ c := by
        have hc := hOut.2
        simp only [hOk, ↓reduceIte, hMod] at hc
        exact hc
      refine ⟨?_, ?_⟩
      · let vp' := { c.acctOrEmpty vetoProp.key with
          data := HandlerContract.patch (c.acctOrEmpty vetoProp.key).data 0
            (u64ToLeBytes (patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty vetoProp.key).data 0) 1)) }
        let op' := { c.acctOrEmpty origProp.key with
          data := HandlerContract.patch (c.acctOrEmpty origProp.key).data 0
            (u64ToLeBytes (patchPassedWord0 (byteArrayReadU64 (c.acctOrEmpty origProp.key).data 0) 2)) }
        have hAtVp : (runGov c pid ms sg ix).accts vetoProp.key = some vp' := by
          rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
            simp only [Contract.apply]
            rw [apply_words_single_ne F.ne01, apply_words_single])]
          simp [ms, hWr0, beq_iff_eq, hLamVp, vp']
        have hAtOp : (runGov c pid ms sg ix).accts origProp.key = some op' := by
          rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
            simp only [Contract.apply]
            rw [apply_words_single, apply_words_single_ne (Ne.symm F.ne01)])]
          simp [ms, hWr1, beq_iff_eq, hLamOp, op']
        have hReadVp := readBytes_patchPassedWord0 (status := 1) F.vpSz
        have hReadOp := readBytes_patchPassedWord0 (status := 2) F.opSz
        refine ⟨vp', op', hAtVp, hAtOp,
          ⟨F.vpOwn, (HandlerContract.patch_size _ _ _).trans F.vpSz, ?_, ?_, ?_⟩,
          ⟨F.opOwn, (HandlerContract.patch_size _ _ _).trans F.opSz, ?_, ?_, ?_⟩,
          hReadVp, hReadOp⟩
        · rw [hReadVp]
          simpa [GovProposal.readBytes, GovProposal.magicOff] using F.vpMag
        · rw [hReadVp]
          exact F.vpRealm
        · rw [hReadVp]
        · rw [hReadOp]
          simpa [GovProposal.readBytes, GovProposal.magicOff] using F.opMag
        · rw [hReadOp]
          exact F.opRealm
        · rw [hReadOp]
      · intro k acct hNe0 hNe1 hOld hLam
        rw [hCommit, hFs0, hFs1]
        refine commit_apply_nonTarget ?_ hOld hLam
        simp [Contract.apply, Contract.words, hNe0, hNe1]

/-! ### 8. Shared Short-Prefix Helper -/

theorem short_prefix_rejects {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    (hLt : ms.length < n) (hn : n < 2 ^ 64) (dupErr : UInt64) :
    parsePrefixStrict n ACC_MEM_LO dupErr (canonical hB pid).sPre =
      .err Err.notEnoughAccountKeys (canonical hB pid).sPre := by
  have hN := numAccounts_sPre (pid := pid) hB
  have hMod : ms.length < 2 ^ 64 := Nat.lt_of_le_of_lt hB.1 (by decide)
  have hFalse : decide (UInt64.ofNat ms.length ≥ UInt64.ofNat n) = false := by
    rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMod, Nat.mod_eq_of_lt hn]
    omega
  unfold parsePrefixStrict
  simp [Bind.bind, SolanaM.bind, hN, SolanaM.require, hFalse, SolanaM.fail]

/-! ### 9. Universal Promise 6: Complete Dispatch Unknown-Opcode Rejection -/

theorem governanceRejectsUnknownOpcode_proved : GovernanceRejectsUnknownOpcode := by
  intro c pid ms sg ix hB hBad
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  rcases hBad with hZero | hGe11
  · have hErr : GovernanceModule.dispatch ACC_MEM_LO b.sPre =
        .err Err.invalidInstructionData b.sPre := by
      have hParse := (TxForward.fwd_parseIxOnly b).run
      have hLen : (TxBuilderAuto.ixSlice b).len.toNat = 0 := by
        have h := b.ixSlice_len_toNat
        rw [hZero] at h
        exact h
      have hLt : decide ((TxBuilderAuto.ixSlice b).len ≥ 1) = false := by
        rw [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, hLen]
        decide
      unfold GovernanceModule.dispatch
      simp [DslEvent.verifiedBody, Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLt, SolanaM.fail]
    dsimp only [govOk, runGov, executeChainTxn]
    rw [← hS, hErr]
    exact ⟨rfl, rfl⟩
  · have hPos : 0 < ix.size := by
      cases hSz : ix.size with
      | zero =>
        have hRd : byteArrayRead ix 0 = 0 := by simp [byteArrayRead, hSz]
        rw [hRd] at hGe11
        exact absurd hGe11 (by decide)
      | succ k => exact Nat.succ_pos k
    have hErr : GovernanceModule.dispatch ACC_MEM_LO b.sPre = .err GErr.badOp b.sPre := by
      rw [dispatch_eq_of_tag hB.1 hPos]
      have hNe : ∀ k : UInt8, k.toNat < 11 → (byteArrayRead ix 0 == k) = false := by
        intro k hk
        rw [beq_eq_false_iff_ne]
        intro hEq
        rw [hEq] at hGe11
        omega
      simp only [hNe 0 (by decide), hNe 1 (by decide), hNe 2 (by decide), hNe 3 (by decide),
        hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide), hNe 7 (by decide),
        hNe 8 (by decide), hNe 9 (by decide), hNe 10 (by decide)]
      rfl
    dsimp only [govOk, runGov, executeChainTxn]
    rw [← hS, hErr]
    exact ⟨rfl, rfl⟩


private theorem commit_apply_nonTarget_frame {K : Contract} {tx}
    {c : Chain} {k : Pubkey}
    (hSame : K.apply c.acctOrEmpty k = c.acctOrEmpty k) :
    K.commit tx c k = c.accts k ∨ (K.commit tx c k = none ∧ (c.acctOrEmpty k).lamports = 0) := by
  unfold Contract.commit
  dsimp only
  split
  · rw [hSame]
    cases hOld : c.accts k with
    | none =>
      right
      simp [Chain.acctOrEmpty, hOld]
    | some a =>
      by_cases hLam : a.lamports = 0
      · right
        simp [Chain.acctOrEmpty, hOld, hLam]
      · left
        simp [Chain.acctOrEmpty, hOld, beq_iff_eq, hLam]
  · left
    rfl

theorem finalize_step_frame {c : Chain} {pid : Pubkey}
    {prop realm mint : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (prop :: realm :: mint :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hOk : govOk c pid (prop :: realm :: mint :: rest) sg ix = true) :
    let ms := prop :: realm :: mint :: rest
    (∀ a', (runGov c pid ms sg ix).accts prop.key = some a' → a'.data.size = GovProposal.size.toNat) ∧
    (∀ k, k ≠ prop.key →
      (runGov c pid ms sg ix).accts k = c.accts k ∨
        ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)) := by
  let ms := prop :: realm :: mint :: rest
  change GovTxBounds c ms sg ix at hB
  change govOk c pid ms sg ix = true at hOk
  have hLen : 3 ≤ ms.length := by simp [ms]
  have hOut := finalize_outcome (pid := pid) hB hLen hPos hOp
  have hEn := hOut.1.mp hOk
  unfold VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords at hEn
  cases hEv : finalizeProposalHandler.toUpdateEv.eval
      (Query.inputs c ms sg ix pid (prefixIndex 3 hLen)) c.slot with
  | error _ =>
    rw [hEv] at hEn
    exact Bool.noConfusion hEn
  | ok res =>
    rcases res with ⟨fs, ev⟩
    obtain ⟨F, hWr, hFs⟩ := finalize_eval_extract hB hEv
    have hMod := finalize_model_eq hEv
    have hCommit : (runGov c pid ms sg ix).accts =
        (Contract.words prop.key fs).commit ⟨pid, ms, sg⟩ c := by
      have hc := hOut.2
      simp only [hOk, ↓reduceIte, hMod] at hc
      exact hc
    refine ⟨fun a' hAt => ?_, fun k hNe => ?_⟩
    · rw [hCommit, hFs, commit_eq_of_apply (apply_words_single _ _ _)] at hAt
      simp only [ms, hWr, ↓reduceIte] at hAt
      split at hAt
      · cases hAt
      · cases Option.some.inj hAt
        exact (HandlerContract.patch_size _ _ _).trans F.propSz
    · rw [hCommit, hFs]
      exact commit_apply_nonTarget_frame (apply_words_single_ne hNe _ _)

theorem veto_step_frame {c : Chain} {pid : Pubkey}
    {vetoProp origProp realm mint : TxAccMeta} {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (vetoProp :: origProp :: realm :: mint :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 10)
    (hOk : govOk c pid (vetoProp :: origProp :: realm :: mint :: rest) sg ix = true) :
    let ms := vetoProp :: origProp :: realm :: mint :: rest
    (∀ a', (runGov c pid ms sg ix).accts vetoProp.key = some a' → a'.data.size = GovProposal.size.toNat) ∧
    (∀ a', (runGov c pid ms sg ix).accts origProp.key = some a' → a'.data.size = GovProposal.size.toNat) ∧
    (∀ k, k ≠ vetoProp.key → k ≠ origProp.key →
      (runGov c pid ms sg ix).accts k = c.accts k ∨
        ((runGov c pid ms sg ix).accts k = none ∧ (c.acctOrEmpty k).lamports = 0)) := by
  let ms := vetoProp :: origProp :: realm :: mint :: rest
  change GovTxBounds c ms sg ix at hB
  change govOk c pid ms sg ix = true at hOk
  have hLen : 4 ≤ ms.length := by simp [ms]
  have hOut := veto_outcome (pid := pid) hB hLen hPos hOp
  have hEn := hOut.1.mp hOk
  unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateNEv.evalWords at hEn
  cases hEv : vetoProposalHandler.toUpdateNEv.eval
      (Query.inputs c ms sg ix pid (prefixIndex 4 hLen)) c.slot with
  | error _ =>
    rw [hEv] at hEn
    exact Bool.noConfusion hEn
  | ok res =>
    rcases res with ⟨fs, ev⟩
    obtain ⟨F, hWr0, hWr1, hFs0, hFs1⟩ := veto_eval_extract hB hEv
    have hMod := veto_model_eq hEv
    have hCommit : (runGov c pid ms sg ix).accts =
        (Contract.seq (Contract.seq (.require true) (Contract.words vetoProp.key (fs 0)))
          (Contract.words origProp.key (fs 1))).commit ⟨pid, ms, sg⟩ c := by
      have hc := hOut.2
      simp only [hOk, ↓reduceIte, hMod] at hc
      exact hc
    refine ⟨fun a' hAt => ?_, fun a' hAt => ?_, fun k hNe0 hNe1 => ?_⟩
    · rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
        simp only [Contract.apply]
        rw [apply_words_single_ne F.ne01, apply_words_single])] at hAt
      simp only [ms, hWr0, ↓reduceIte] at hAt
      split at hAt
      · cases hAt
      · cases Option.some.inj hAt
        exact (HandlerContract.patch_size _ _ _).trans F.vpSz
    · rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
        simp only [Contract.apply]
        rw [apply_words_single, apply_words_single_ne (Ne.symm F.ne01)])] at hAt
      simp only [ms, hWr1, ↓reduceIte] at hAt
      split at hAt
      · cases hAt
      · cases Option.some.inj hAt
        exact (HandlerContract.patch_size _ _ _).trans F.opSz
    · rw [hCommit, hFs0, hFs1]
      refine commit_apply_nonTarget_frame ?_
      simp only [Contract.apply]
      rw [apply_words_single_ne hNe1, apply_words_single_ne hNe0]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
