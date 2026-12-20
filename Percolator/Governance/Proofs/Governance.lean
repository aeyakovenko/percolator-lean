import Percolator.Governance.Proofs.Helpers

/-!
# Percolator.Governance.Proofs.Governance

Kernel-checked universal proofs of all 7 protocol promises in `Percolator.Governance.Audit`:
1. `FinalizeProposalStrictMajority` & `FinalizeProposalRejectsNoMajorityOrLate` (Op 5, `#128` `VerifiedHandlerEv`)
2. `VetoProposalAtomicFlip` & `VetoProposalRejectsInsufficientOrUnpassed` (Op 10, `#128` `VerifiedHandlerNEv 2`)
3. `EscrowLedgerPreservedAcrossLocalOps` (`DslLedger.LedgerSpec` solvency over Ops 5 & 10)
4. `GovernanceRejectsUnknownOpcode` (complete dispatch rejection for `ix.size = 0 ∨ op ≥ 11`)
5. `UnlockVoteCoinsRejectsUnsignedOrLocked` (Op 2 owner-auth, amount, and time-lock rejection)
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

/-! ### 6. Universal Promises 1 & 2: Op 5 (`FinalizeProposal`) -/

theorem finalizeProposalStrictMajority_proved : FinalizeProposalStrictMajority := by
  intro c pid prop realm mint rest sg ix ms hB hLamProp hPos hOp hOk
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
    refine ⟨F.realmEq, F.mintEq, F.actNe, F.passed0, F.addOk, F.slotLt,
      (strictMajority_iff_nat _ _ _).mp F.majOk, ?_, ?_⟩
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

theorem finalizeProposalRejectsNoMajorityOrLate_proved : FinalizeProposalRejectsNoMajorityOrLate := by
  intro c pid prop realm mint rest sg ix ms hB hPos hOp p0 r0 live hBad
  have hLen : 3 ≤ ms.length := by simp [ms]
  have hOut := finalize_outcome (pid := pid) hB hLen hPos hOp
  have hFalse : govOk c pid ms sg ix = false := by
    cases hOk : govOk c pid ms sg ix with
    | false => rfl
    | true =>
      exfalso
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
        rcases hBad with hNoMaj | hLate | hKind3 | hPassedNe
        · exact Bool.noConfusion (F.majOk.symm.trans hNoMaj)
        · exact Nat.not_lt.mpr hLate F.slotLt
        · exact F.actNe hKind3
        · exact hPassedNe F.passed0
  exact ⟨hFalse, by simpa [hFalse] using hOut.2⟩

/-! ### 7. Universal Promises 3 & 4: Op 10 (`VetoProposal`) -/

theorem vetoProposalAtomicFlip_proved : VetoProposalAtomicFlip := by
  intro c pid vetoProp origProp realm mint rest sg ix ms hB hLamVp hLamOp hPos hOp hOk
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
    refine ⟨F.vpRealm, F.opRealm, F.mintEq, F.tgtEq, F.vpKind, F.opKind, F.vpPassed, F.opPassed,
      F.addOk, F.slotLt, F.majOk, ?_, ?_⟩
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

theorem vetoProposalRejectsInsufficientOrUnpassed_proved :
    VetoProposalRejectsInsufficientOrUnpassed := by
  intro c pid vetoProp origProp realm mint rest sg ix ms hB hPos hOp vp0 op0 r0 live hBad
  have hLen : 4 ≤ ms.length := by simp [ms]
  have hOut := veto_outcome (pid := pid) hB hLen hPos hOp
  have hFalse : govOk c pid ms sg ix = false := by
    cases hOk : govOk c pid ms sg ix with
    | false => rfl
    | true =>
      exfalso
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
        rcases hBad with hNoMaj | hOpPNe | hVpPNe | hVpKNe | hLate
        · exact Bool.noConfusion (F.majOk.symm.trans hNoMaj)
        · exact hOpPNe F.opPassed
        · exact hVpPNe F.vpPassed
        · exact hVpKNe F.vpKind
        · exact Nat.not_lt.mpr hLate F.slotLt
  exact ⟨hFalse, by simpa [hFalse] using hOut.2⟩

/-! ### 8. Universal Promise 5: `DslLedger` Escrow Solvency Across Local Governance Ops -/

private theorem escrowContrib_prop_zero {pid realmKey k : Pubkey} {a : ChainAcct}
    (hSz : a.data.size = GovProposal.size.toNat) :
    escrowContrib pid realmKey k (some a) = 0 := by
  unfold escrowContrib
  have hNe : a.data.size ≠ VoteEscrow.size.toNat := by
    rw [hSz]
    decide
  simp [hNe]

private theorem sumKeys_eq_of_pointwise {κ α : Type} {f : κ → α → Nat} {ks : List κ}
    {db₁ db₂ : κ → α} (h : ∀ k ∈ ks, f k (db₁ k) = f k (db₂ k)) :
    sumKeys f ks db₁ = sumKeys f ks db₂ := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [sumKeys]
    rw [h k (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem k hx)]

private theorem vaultSplBalance_eq_of_acct_eq {vaultKey : Pubkey}
    {db₁ db₂ : Pubkey → Option ChainAcct} (h : db₁ vaultKey = db₂ vaultKey) :
    vaultSplBalance db₁ vaultKey = vaultSplBalance db₂ vaultKey := by
  simp [vaultSplBalance, h]

private theorem short_prefix_rejects {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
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

theorem escrowLedgerPreservedAcrossLocalOps_proved : EscrowLedgerPreservedAcrossLocalOps := by
  intro c pid realmKey vaultKey ks hNd ms sg ix hB hLive hPos hOp hSolv
  cases hOk : govOk c pid ms sg ix with
  | false =>
    have hKeep : (runGov c pid ms sg ix).accts = c.accts := by
      dsimp only [runGov, executeChainTxn]
      unfold govOk at hOk
      cases hRun : GovernanceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | ok _ _ =>
        rw [hRun] at hOk
        exact Bool.noConfusion hOk
      | err _ _ => rfl
    simpa [hKeep] using hSolv
  | true =>
    have hLiveV : ∀ a, c.accts vaultKey = some a → a.lamports ≠ 0 :=
      fun a ha => hLive vaultKey (List.mem_cons_self ..) a ha
    have hLiveK : ∀ k ∈ ks, ∀ a, c.accts k = some a → a.lamports ≠ 0 :=
      fun k hk a ha => hLive k (List.mem_cons_of_mem _ hk) a ha
    rcases hOp with hOp5 | hOp10
    · match ms with
      | [] | [_] | [_, _] =>
        exfalso
        have hRun := dispatch_eq_op5 (pid := pid) hB.1 hPos hOp5
        unfold govOk at hOk
        have hS : (canonical hB.1 pid).sPre = serializeTx c _ sg ix pid := rfl
        rw [← hS, hRun] at hOk
        unfold VerifiedHandlerEv.entry at hOk
        have hShort := short_prefix_rejects (n := 3) (pid := pid) hB.1 (by simp) (by decide) GErr.aliased
        simp only [Bind.bind, SolanaM.bind, hShort, Contract.succeeded] at hOk
        exact Bool.noConfusion hOk
      | prop :: realm :: mint :: rest =>
        let ms3 := prop :: realm :: mint :: rest
        have hLen : 3 ≤ ms3.length := by simp [ms3]
        have hOut := finalize_outcome (pid := pid) hB hLen hPos hOp5
        have hEn := hOut.1.mp hOk
        unfold VerifiedHandlerEv.model UpdateEv.model UpdateEv.evalWords at hEn
        cases hEv : finalizeProposalHandler.toUpdateEv.eval
            (Query.inputs c ms3 sg ix pid (prefixIndex 3 hLen)) c.slot with
        | error _ =>
          rw [hEv] at hEn
          exact Bool.noConfusion hEn
        | ok res =>
          rcases res with ⟨fs, ev⟩
          obtain ⟨F, _, hFs⟩ := finalize_eval_extract hB hEv
          have hMod := finalize_model_eq hEv
          have hCommit : (runGov c pid ms3 sg ix).accts =
              (Contract.words prop.key fs).commit ⟨pid, ms3, sg⟩ c := by
            have hc := hOut.2
            simp only [hOk, ↓reduceIte] at hc
            rw [show finalizeProposalHandler.model (Query.inputs c (prop :: realm :: mint :: rest)
                sg ix pid (prefixIndex 3 hLen)) c.slot = Contract.words prop.key fs from hMod] at hc
            exact hc
          have hUnch : ∀ k, k ≠ prop.key → (∀ acct, c.accts k = some acct → acct.lamports ≠ 0) →
              (runGov c pid ms3 sg ix).accts k = c.accts k := by
            intro k hNe hLk
            rw [hCommit, hFs]
            cases hOld : c.accts k with
            | none =>
              unfold Contract.commit
              split
              · simp [Contract.words, Contract.apply, hNe, Chain.acctOrEmpty, hOld]
              · exact hOld
            | some acct =>
              refine commit_apply_nonTarget ?_ hOld (hLk acct hOld)
              simp [Contract.words, Contract.apply, hNe]
          have hPropSzPost : ∀ a', (runGov c pid ms3 sg ix).accts prop.key = some a' →
              a'.data.size = GovProposal.size.toNat := by
            intro a' hA'
            rw [hCommit, hFs, commit_eq_of_apply (apply_words_single _ _ _)] at hA'
            by_cases hWr : metaIsWritable ms3 prop.key = true
            · simp only [hWr, ↓reduceIte] at hA'
              by_cases hZ : ((c.acctOrEmpty prop.key).lamports == 0) = true
              · simp [hZ] at hA'
              · simp only [hZ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hA'
                rw [← hA']
                exact (HandlerContract.patch_size _ 0 _).trans F.propSz
            · simp only [hWr, Bool.false_eq_true, ↓reduceIte] at hA'
              have hEq : c.acctOrEmpty prop.key = a' := by
                unfold Chain.acctOrEmpty
                rw [hA']
              exact hEq ▸ F.propSz
          have hTotEq : (escrowLedger pid realmKey ks hNd).total (runGov c pid ms3 sg ix).accts =
              (escrowLedger pid realmKey ks hNd).total c.accts := by
            unfold KeyedLedger.total
            refine sumKeys_eq_of_pointwise fun k hk => ?_
            by_cases hkp : k = prop.key
            · subst hkp
              have hPre0 : escrowContrib pid realmKey prop.key (c.accts prop.key) = 0 := by
                cases hOld : c.accts prop.key with
                | none => rfl
                | some a0 =>
                  have hEq : a0 = c.acctOrEmpty prop.key := by simp [Chain.acctOrEmpty, hOld]
                  exact escrowContrib_prop_zero (hEq ▸ F.propSz)
              have hPost0 : escrowContrib pid realmKey prop.key
                  ((runGov c pid ms3 sg ix).accts prop.key) = 0 := by
                cases hNew : (runGov c pid ms3 sg ix).accts prop.key with
                | none => rfl
                | some a' => exact escrowContrib_prop_zero (hPropSzPost a' hNew)
              exact hPost0.trans hPre0.symm
            · rw [hUnch k hkp (hLiveK k hk)]
          have hVaultEq : vaultSplBalance (runGov c pid ms3 sg ix).accts vaultKey =
              vaultSplBalance c.accts vaultKey := by
            by_cases hvp : vaultKey = prop.key
            · subst hvp
              unfold vaultSplBalance
              rw [hCommit, hFs, commit_eq_of_apply (apply_words_single _ _ _)]
              by_cases hWr : metaIsWritable ms3 prop.key = true
              · simp only [hWr, ↓reduceIte]
                cases hOld : c.accts prop.key with
                | none => simp [Chain.acctOrEmpty, hOld]
                | some a0 =>
                  have hLam := hLiveV a0 hOld
                  have hEq : c.acctOrEmpty prop.key = a0 := by simp [Chain.acctOrEmpty, hOld]
                  simp only [hEq, beq_iff_eq, hLam, ↓reduceIte]
                  exact congrArg UInt64.toNat splAmount_patch_word0
              · simp [hWr]
            · exact vaultSplBalance_eq_of_acct_eq (hUnch vaultKey hvp hLiveV)
          unfold LedgerSpec.Solvent at hSolv ⊢
          rw [hTotEq, hVaultEq]
          exact hSolv
    · match ms with
      | [] | [_] | [_, _] | [_, _, _] =>
        exfalso
        have hRun := dispatch_eq_op10 (pid := pid) hB.1 hPos hOp10
        unfold govOk at hOk
        have hS : (canonical hB.1 pid).sPre = serializeTx c _ sg ix pid := rfl
        rw [← hS, hRun] at hOk
        unfold VerifiedHandlerNEv.entry at hOk
        have hShort := short_prefix_rejects (n := 4) (pid := pid) hB.1 (by simp) (by decide) GErr.aliased
        simp only [Bind.bind, SolanaM.bind, hShort, Contract.succeeded] at hOk
        exact Bool.noConfusion hOk
      | vetoProp :: origProp :: realm :: mint :: rest =>
        let ms4 := vetoProp :: origProp :: realm :: mint :: rest
        have hLen : 4 ≤ ms4.length := by simp [ms4]
        have hOut := veto_outcome (pid := pid) hB hLen hPos hOp10
        have hEn := hOut.1.mp hOk
        unfold VerifiedHandlerNEv.model UpdateNEv.model UpdateNEv.evalWords at hEn
        cases hEv : vetoProposalHandler.toUpdateNEv.eval
            (Query.inputs c ms4 sg ix pid (prefixIndex 4 hLen)) c.slot with
        | error _ =>
          rw [hEv] at hEn
          exact Bool.noConfusion hEn
        | ok res =>
          rcases res with ⟨fs, ev⟩
          obtain ⟨F, _, _, hFs0, hFs1⟩ := veto_eval_extract hB hEv
          have hMod := veto_model_eq hEv
          have hCommit : (runGov c pid ms4 sg ix).accts =
              (Contract.seq (Contract.seq (.require true) (Contract.words vetoProp.key (fs 0)))
                (Contract.words origProp.key (fs 1))).commit ⟨pid, ms4, sg⟩ c := by
            have hc := hOut.2
            simp only [hOk, ↓reduceIte] at hc
            rw [show vetoProposalHandler.model (Query.inputs c (vetoProp :: origProp :: realm :: mint :: rest)
                sg ix pid (prefixIndex 4 hLen)) c.slot =
                Contract.seq (Contract.seq (.require true) (Contract.words vetoProp.key (fs 0)))
                  (Contract.words origProp.key (fs 1)) from hMod] at hc
            exact hc
          have hUnch : ∀ k, k ≠ vetoProp.key → k ≠ origProp.key →
              (∀ acct, c.accts k = some acct → acct.lamports ≠ 0) →
              (runGov c pid ms4 sg ix).accts k = c.accts k := by
            intro k hN0 hN1 hLk
            rw [hCommit, hFs0, hFs1]
            cases hOld : c.accts k with
            | none =>
              unfold Contract.commit
              split
              · simp [Contract.apply, Contract.words, hN0, hN1, Chain.acctOrEmpty, hOld]
              · exact hOld
            | some acct =>
              refine commit_apply_nonTarget ?_ hOld (hLk acct hOld)
              simp [Contract.apply, Contract.words, hN0, hN1]
          have hSzPost : ∀ k, (k = vetoProp.key ∨ k = origProp.key) → ∀ a',
              (runGov c pid ms4 sg ix).accts k = some a' → a'.data.size = GovProposal.size.toNat := by
            intro k hk a' hA'
            rcases hk with rfl | rfl
            · rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
                simp only [Contract.apply]
                rw [apply_words_single_ne F.ne01, apply_words_single])] at hA'
              by_cases hWr : metaIsWritable ms4 vetoProp.key = true
              · simp only [hWr, ↓reduceIte] at hA'
                by_cases hZ : ((c.acctOrEmpty vetoProp.key).lamports == 0) = true
                · simp [hZ] at hA'
                · simp only [hZ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hA'
                  rw [← hA']
                  exact (HandlerContract.patch_size _ 0 _).trans F.vpSz
              · simp only [hWr, Bool.false_eq_true, ↓reduceIte] at hA'
                have hEq : c.acctOrEmpty vetoProp.key = a' := by
                  unfold Chain.acctOrEmpty
                  rw [hA']
                exact hEq ▸ F.vpSz
            · rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
                simp only [Contract.apply]
                rw [apply_words_single, apply_words_single_ne (Ne.symm F.ne01)])] at hA'
              by_cases hWr : metaIsWritable ms4 origProp.key = true
              · simp only [hWr, ↓reduceIte] at hA'
                by_cases hZ : ((c.acctOrEmpty origProp.key).lamports == 0) = true
                · simp [hZ] at hA'
                · simp only [hZ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hA'
                  rw [← hA']
                  exact (HandlerContract.patch_size _ 0 _).trans F.opSz
              · simp only [hWr, Bool.false_eq_true, ↓reduceIte] at hA'
                have hEq : c.acctOrEmpty origProp.key = a' := by
                  unfold Chain.acctOrEmpty
                  rw [hA']
                exact hEq ▸ F.opSz
          have hTotEq : (escrowLedger pid realmKey ks hNd).total (runGov c pid ms4 sg ix).accts =
              (escrowLedger pid realmKey ks hNd).total c.accts := by
            unfold KeyedLedger.total
            refine sumKeys_eq_of_pointwise fun k hk => ?_
            by_cases h0 : k = vetoProp.key
            · subst h0
              have hPre : escrowContrib pid realmKey vetoProp.key (c.accts vetoProp.key) = 0 := by
                cases hOld : c.accts vetoProp.key with
                | none => rfl
                | some a0 =>
                  have hEq : a0 = c.acctOrEmpty vetoProp.key := by simp [Chain.acctOrEmpty, hOld]
                  exact escrowContrib_prop_zero (hEq ▸ F.vpSz)
              have hPost : escrowContrib pid realmKey vetoProp.key
                  ((runGov c pid ms4 sg ix).accts vetoProp.key) = 0 := by
                cases hNew : (runGov c pid ms4 sg ix).accts vetoProp.key with
                | none => rfl
                | some a' => exact escrowContrib_prop_zero (hSzPost _ (.inl rfl) a' hNew)
              exact hPost.trans hPre.symm
            · by_cases h1 : k = origProp.key
              · subst h1
                have hPre : escrowContrib pid realmKey origProp.key (c.accts origProp.key) = 0 := by
                  cases hOld : c.accts origProp.key with
                  | none => rfl
                  | some a0 =>
                    have hEq : a0 = c.acctOrEmpty origProp.key := by simp [Chain.acctOrEmpty, hOld]
                    exact escrowContrib_prop_zero (hEq ▸ F.opSz)
                have hPost : escrowContrib pid realmKey origProp.key
                    ((runGov c pid ms4 sg ix).accts origProp.key) = 0 := by
                  cases hNew : (runGov c pid ms4 sg ix).accts origProp.key with
                  | none => rfl
                  | some a' => exact escrowContrib_prop_zero (hSzPost _ (.inr rfl) a' hNew)
                exact hPost.trans hPre.symm
              · rw [hUnch k h0 h1 (hLiveK k hk)]
          have hVaultEq : vaultSplBalance (runGov c pid ms4 sg ix).accts vaultKey =
              vaultSplBalance c.accts vaultKey := by
            by_cases h0 : vaultKey = vetoProp.key
            · subst h0
              unfold vaultSplBalance
              rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
                simp only [Contract.apply]
                rw [apply_words_single_ne F.ne01, apply_words_single])]
              by_cases hWr : metaIsWritable ms4 vetoProp.key = true
              · simp only [hWr, ↓reduceIte]
                cases hOld : c.accts vetoProp.key with
                | none => simp [Chain.acctOrEmpty, hOld]
                | some a0 =>
                  have hLam := hLiveV a0 hOld
                  have hEq : c.acctOrEmpty vetoProp.key = a0 := by simp [Chain.acctOrEmpty, hOld]
                  simp only [hEq, beq_iff_eq, hLam, ↓reduceIte]
                  exact congrArg UInt64.toNat splAmount_patch_word0
              · simp [hWr]
            · by_cases h1 : vaultKey = origProp.key
              · subst h1
                unfold vaultSplBalance
                rw [hCommit, hFs0, hFs1, commit_eq_of_apply (by
                  simp only [Contract.apply]
                  rw [apply_words_single, apply_words_single_ne (Ne.symm F.ne01)])]
                by_cases hWr : metaIsWritable ms4 origProp.key = true
                · simp only [hWr, ↓reduceIte]
                  cases hOld : c.accts origProp.key with
                  | none => simp [Chain.acctOrEmpty, hOld]
                  | some a0 =>
                    have hLam := hLiveV a0 hOld
                    have hEq : c.acctOrEmpty origProp.key = a0 := by simp [Chain.acctOrEmpty, hOld]
                    simp only [hEq, beq_iff_eq, hLam, ↓reduceIte]
                    exact congrArg UInt64.toNat splAmount_patch_word0
                · simp [hWr]
              · exact vaultSplBalance_eq_of_acct_eq (hUnch vaultKey h0 h1 hLiveV)
          unfold LedgerSpec.Solvent at hSolv ⊢
          rw [hTotEq, hVaultEq]
          exact hSolv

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
      simp [Bind.bind, SolanaM.bind, hParse, SolanaM.require, hLt, SolanaM.fail]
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

/-! ### 10. Universal Promise 7: Op 2 (`UnlockVoteCoins`) Unsigned / Locked / Bad-Amount Reject -/

private theorem require_ok_elim {cond : Bool} {err : UInt64} {α : Type} {f : Unit → SolanaM α}
    {s post : SvmState} {v : α}
    (h : (SolanaM.require cond err >>= f) s = .ok v post) :
    cond = true ∧ f () s = .ok v post := by
  unfold SolanaM.require at h
  cases cond with
  | false =>
    simp [Bind.bind, SolanaM.bind, SolanaM.fail] at h
  | true =>
    exact ⟨rfl, h⟩

private theorem pure_step_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s post : SvmState} {a : α} {v : β}
    (hm : m s = .ok a s) (h : (m >>= f) s = .ok v post) :
    f a s = .ok v post := by
  simpa [Bind.bind, SolanaM.bind, hm] using h

private theorem read_only_bind_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s post : SvmState} {v : β}
    (h : (m >>= f) s = .ok v post) :
    ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok v post :=
  (bind_ok_iff m f v s post).mp h

private theorem nonDup_state_eq {acc : AccountView} {err : UInt64} {s s1 : SvmState}
    (h : AccountView.requireNonDup acc err s = .ok () s1) : s1 = s := by
  unfold AccountView.requireNonDup at h
  svm_symexec h
  exact hpost

private theorem checkRec_state_eq {acc : AccountView} {progId : Ptr} {sz : UInt64} {mag : UInt32}
    {s s1 : SvmState} (h : checkRec acc progId sz mag s = .ok () s1) :
    s1 = s ∧ s.readU64 (acc + ABI.accDataLenOffset) = sz := by
  unfold checkRec at h
  obtain ⟨_, u1, h1, h⟩ := read_only_bind_elim h
  have hu1 := nonDup_state_eq h1
  rw [hu1] at h
  obtain ⟨_, u2, h2, h⟩ := read_only_bind_elim h
  have hu2 : u2 = s := by
    svm_symexec h2
    exact hpost
  rw [hu2] at h
  obtain ⟨_, h⟩ := require_ok_elim h
  obtain ⟨dlen, u3, h3, h⟩ := read_only_bind_elim h
  have hLenEq : AccountView.dataLen acc s = .ok (s.readU64 (acc + ABI.accDataLenOffset)) s := rfl
  rw [hLenEq] at h3
  cases h3
  obtain ⟨hSzEq, h⟩ := require_ok_elim h
  have hu4 : s1 = s := by
    svm_symexec h
    exact hpost
  exact ⟨hu4, of_decide_eq_true hSzEq⟩

private theorem ro_check_token_eq {tok : AccountView} {s s1 : SvmState}
    (h : CPI.checkTokenProg tok s = .ok () s1) : s1 = s := by
  unfold CPI.checkTokenProg at h
  svm_symexec h
  exact hpost

private theorem ro_user_spl_eq {tok tokProg : AccountView} {mk : Ptr} {s s1 : SvmState}
    (h : checkUserSplAccount tok tokProg mk s = .ok () s1) : s1 = s := by
  unfold checkUserSplAccount at h
  svm_symexec h
  exact hpost

private theorem ro_require_eq_pubkey {a b : Ptr} {err : UInt64} {s s1 : SvmState}
    (h : (do
        let eq ← pubkeyEq a b
        SolanaM.require eq err) s = .ok () s1) : s1 = s := by
  svm_symexec h
  exact hpost

private theorem unlockPrefix_tail_facts {c : Chain} {pid : Pubkey}
    {realm escrow owner ownerTok mint vault escAuth tok : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : GovTxBounds c (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest) sg ix)
    (hIxLen : 9 ≤ ix.size)
    (hEscSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat)
    {res : AccountView × AccountView × AccountView × AccountView × AccountView × UInt64 × UInt8 × Ptr × UInt8}
    {mid : SvmState}
    (hTail :
      (do
        let amount ← loadU64 (TxBuilderAuto.ixSlice (canonical hB.1 pid)).ptr 1
        SolanaM.require (amount > 0) GErr.badParams
        let eData := AccountView.dataPtr ((canonical hB.1 pid).slotPtr 1)
        let rData := AccountView.dataPtr ((canonical hB.1 pid).slotPtr 0)
        let unlockSlot ← VoteEscrow.get_unlockSlot eData
        let escrowed ← VoteEscrow.get_amount eData
        let bump ← GovRealm.get_escAuthBump rData
        let decimals ← loadU8 (AccountView.dataPtr ((canonical hB.1 pid).slotPtr 4)) 44
        let nowSlot ← getClockSlot
        SolanaM.require (nowSlot >= unlockSlot) GErr.stillLocked
        let rest ← checkedSub64 escrowed amount GErr.insufficient
        VoteEscrow.set_amount eData rest
        return ((canonical hB.1 pid).slotPtr 7, (canonical hB.1 pid).slotPtr 5,
          (canonical hB.1 pid).slotPtr 4, (canonical hB.1 pid).slotPtr 3,
          (canonical hB.1 pid).slotPtr 6, amount, decimals,
          AccountView.keyPtr ((canonical hB.1 pid).slotPtr 0), bump))
        (canonical hB.1 pid).sPre = .ok res mid) :
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data
    byteArrayReadU64 ix 1 > 0 ∧
    e0.unlockSlot.toNat ≤ c.slot.toNat ∧
    (byteArrayReadU64 ix 1).toNat ≤ e0.amount.toNat := by
  let ms := realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuth :: tok :: rest
  let b := canonical hB.1 pid
  have hNd : ∀ j : Fin ms.length, b.nonDup j = true := by
    intro j
    have := (strictPrefix (n := ms.length) (pid := pid) hB).full j j.isLt
    simpa [strictPrefix, StrictInput.Prefix.slots] using this
  have hF1 : SlotFacts b 1 (by simp) := slotFacts b (by simp) (hNd ⟨1, by simp [ms]⟩)
  have hAmtRead : loadU64 (TxBuilderAuto.ixSlice b).ptr 1 b.sPre =
      .ok (byteArrayReadU64 ix 1) b.sPre := by
    have hA := TxBuilderAuto.readIxWord b 1 (by
      change 1 + 8 ≤ ix.size
      omega)
    change SvmStep.ok (b.sPre.readU64 ((TxBuilderAuto.ixSlice b).ptr + 1)) b.sPre = _
    exact congrArg (SvmStep.ok · b.sPre) hA
  have hTail := pure_step_elim hAmtRead hTail
  obtain ⟨hPosAmt, hTail⟩ := require_ok_elim hTail
  have hUnlRead : VoteEscrow.get_unlockSlot (AccountView.dataPtr (b.slotPtr 1)) b.sPre =
      .ok (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).unlockSlot b.sPre := by
    have hR := hF1.readU64 VoteEscrow.unlockSlotOff (by
      change VoteEscrow.unlockSlotOff.toNat + 8 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hEscSz]
      decide)
    change SvmStep.ok (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.unlockSlotOff)) b.sPre = _
    exact congrArg (SvmStep.ok · b.sPre) hR
  have hTail := pure_step_elim hUnlRead hTail
  have hHeldRead : VoteEscrow.get_amount (AccountView.dataPtr (b.slotPtr 1)) b.sPre =
      .ok (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount b.sPre := by
    have hR := hF1.readU64 VoteEscrow.amountOff (by
      change VoteEscrow.amountOff.toNat + 8 ≤ (c.acctOrEmpty escrow.key).data.size
      rw [hEscSz]
      decide)
    change SvmStep.ok (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + VoteEscrow.amountOff)) b.sPre = _
    exact congrArg (SvmStep.ok · b.sPre) hR
  have hTail := pure_step_elim hHeldRead hTail
  have hBumpStep : GovRealm.get_escAuthBump (AccountView.dataPtr (b.slotPtr 0)) b.sPre =
      .ok (b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 0) + GovRealm.escAuthBumpOff)) b.sPre := rfl
  have hTail := pure_step_elim hBumpStep hTail
  have hDecStep : loadU8 (AccountView.dataPtr (b.slotPtr 4)) 44 b.sPre =
      .ok (b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 4) + 44)) b.sPre := rfl
  have hTail := pure_step_elim hDecStep hTail
  obtain ⟨wClk, hClk⟩ := clock_exec (pid := pid) hB.1
  obtain ⟨_, _, hClkRun, hTail⟩ := read_only_bind_elim hTail
  have hClkEq := hClkRun.symm.trans hClk.run
  cases hClkEq
  obtain ⟨hGeSlot, hTail⟩ := require_ok_elim hTail
  obtain ⟨_, _, hSub, _⟩ := read_only_bind_elim hTail
  have hLeAmt : (byteArrayReadU64 ix 1).toNat ≤
      (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).amount.toNat := by
    unfold checkedSub64 at hSub
    obtain ⟨hGeAmt, _⟩ := require_ok_elim hSub
    exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeAmt)
  exact ⟨of_decide_eq_true hPosAmt, UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGeSlot), hLeAmt⟩

theorem unlockVoteCoinsRejectsUnsignedOrLocked_proved : UnlockVoteCoinsRejectsUnsignedOrLocked := by
  intro c pid realm escrow owner ownerTok mint vault escAuth tok rest sg ix ms hB hPos hOp e0 hBad
  let b := canonical hB.1 pid
  have hS : b.sPre = serializeTx c ms sg ix pid := rfl
  have hNotOk : ∀ post, GovernanceModule.dispatch ACC_MEM_LO b.sPre ≠ .ok () post := by
    intro post hRun
    rw [dispatch_eq_of_tag hB.1 hPos, hOp] at hRun
    change handleUnlockVoteCoins ACC_MEM_LO b.sPre = .ok () post at hRun
    unfold handleUnlockVoteCoins unlockPrefix at hRun
    obtain ⟨_, _, hPre, _⟩ := read_only_bind_elim hRun
    have hNd : ∀ j : Fin ms.length, b.nonDup j = true := by
      intro j
      have := (strictPrefix (n := ms.length) (pid := pid) hB).full j j.isLt
      simpa [strictPrefix, StrictInput.Prefix.slots] using this
    have hF1 : SlotFacts b 1 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨1, by simp [ms]⟩)
    have hF2 : SlotFacts b 2 (by simp [ms]) := slotFacts b (by simp [ms]) (hNd ⟨2, by simp [ms]⟩)
    have hPre := pure_step_elim (TxForward.fwd_parseIxOnly b).run hPre
    obtain ⟨hReqN, hPre⟩ := require_ok_elim hPre
    have hIxLen : 9 ≤ ix.size := by
      have hL : (TxBuilderAuto.ixSlice b).len.toNat = ix.size := b.ixSlice_len_toNat
      have h2 := (Bool.and_eq_true _ _).mp hReqN
      have hG : 9 ≤ (TxBuilderAuto.ixSlice b).len.toNat := by
        simpa [UInt64.le_iff_toNat_le] using of_decide_eq_true h2.2
      omega
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 0) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 1) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 2) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 3) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 4) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 5) (by simp [ms])).run hPre
    have hPre := pure_step_elim (TxForward.fwd_nextCursor b (i := 6) (by simp [ms])).run hPre
    obtain ⟨_, s1, hChkR, hPre⟩ := read_only_bind_elim hPre
    rw [(checkRec_state_eq hChkR).1] at hPre
    obtain ⟨_, s2, hChkE, hPre⟩ := read_only_bind_elim hPre
    obtain ⟨hS2, hEscLenRaw⟩ := checkRec_state_eq hChkE
    rw [hS2] at hPre
    have hEscSz : (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size.toNat := by
      have hU : UInt64.ofNat (c.acctOrEmpty escrow.key).data.size = VoteEscrow.size :=
        hF1.dataLen.symm.trans hEscLenRaw
      have hLt := acct_size_lt_pow64 hB.1 (m := escrow) (by simp [ms])
      simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] using congrArg UInt64.toNat hU
    obtain ⟨_, s3, hD2, hPre⟩ := read_only_bind_elim hPre
    rw [nonDup_state_eq hD2] at hPre
    obtain ⟨_, s4, hD4, hPre⟩ := read_only_bind_elim hPre
    rw [nonDup_state_eq hD4] at hPre
    obtain ⟨_, s5, hD5, hPre⟩ := read_only_bind_elim hPre
    rw [nonDup_state_eq hD5] at hPre
    obtain ⟨_, s6, hD6, hPre⟩ := read_only_bind_elim hPre
    rw [nonDup_state_eq hD6] at hPre
    obtain ⟨_, s7, hD7, hPre⟩ := read_only_bind_elim hPre
    rw [nonDup_state_eq hD7] at hPre
    have hSigRead : AccountView.isSigner (b.slotPtr 2) b.sPre =
        .ok (b.sPre.readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) != 0) b.sPre := rfl
    have hPre := pure_step_elim hSigRead hPre
    obtain ⟨hOwnerSig, hPre⟩ := require_ok_elim hPre
    have hOwnerInSg : owner.key ∈ sg := by
      have hNe : b.sPre.readU8 (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0 := by
        simpa [bne_iff_ne] using hOwnerSig
      have hKey2 : b.key ⟨2, by simp [ms]⟩ = owner.key := rfl
      rw [← hKey2]
      exact hF2.signer.mp hNe
    obtain ⟨_, s8, hWr, hPre⟩ := read_only_bind_elim hPre
    have hS8 : s8 = b.sPre := by
      svm_symexec hWr
      exact hpost
    rw [hS8] at hPre
    obtain ⟨_, hPre⟩ := require_ok_elim hPre
    obtain ⟨_, s9, hTok, hPre⟩ := read_only_bind_elim hPre
    rw [ro_check_token_eq hTok] at hPre
    obtain ⟨_, s10, hR1, hPre⟩ := read_only_bind_elim hPre
    rw [ro_require_eq_pubkey hR1] at hPre
    obtain ⟨_, s11, hR2, hPre⟩ := read_only_bind_elim hPre
    rw [ro_require_eq_pubkey hR2] at hPre
    obtain ⟨_, s12, hR3, hPre⟩ := read_only_bind_elim hPre
    rw [ro_require_eq_pubkey hR3] at hPre
    obtain ⟨_, s13, hR4, hPre⟩ := read_only_bind_elim hPre
    rw [ro_require_eq_pubkey hR4] at hPre
    obtain ⟨_, s14, hR5, hPre⟩ := read_only_bind_elim hPre
    have hS14 : s14 = b.sPre := by
      svm_symexec hR5
      exact hpost
    rw [hS14] at hPre
    obtain ⟨_, hPre⟩ := require_ok_elim hPre
    obtain ⟨_, s15, hR6, hPre⟩ := read_only_bind_elim hPre
    rw [ro_user_spl_eq hR6] at hPre
    obtain ⟨hPosAmt, hGeSlot, hLeAmt⟩ := unlockPrefix_tail_facts hB hIxLen hEscSz hPre
    rcases hBad with hNoSig | ⟨_, hZeroAmt⟩ | hLocked | ⟨_, hInsuff⟩
    · exact hNoSig hOwnerInSg
    · rw [hZeroAmt] at hPosAmt
      exact absurd hPosAmt (by decide)
    · exact Nat.not_lt.mpr hGeSlot hLocked
    · exact Nat.not_lt.mpr hLeAmt hInsuff
  dsimp only [govOk, runGov, executeChainTxn]
  rw [← hS]
  cases hRun : GovernanceModule.dispatch ACC_MEM_LO b.sPre with
  | ok _ post => exact absurd hRun (hNotOk post)
  | err _ _ => exact ⟨rfl, rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
