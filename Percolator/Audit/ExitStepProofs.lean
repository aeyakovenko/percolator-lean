import Percolator.Audit.ExitStep

/-!
# Percolator.Audit.ExitStepProofs

Generic handler-level soundness proofs (`exitStep_iff*`) and liveness/ledger corollaries
(`ExitStepIff.toStage`, `ExitStepIff.ledgerVC`, `ExitStepIff.ledgerEqVC`, `ExitStepIff.solventVC`)
for `Percolator.Audit.ExitStep`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward

/-! ### 3. Generic Handler-Level Theorems (`exitStep_iff_*`) -/

private theorem serializeTxWithCpi_stackSp (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    { serializeTxWithCpi c ms sg ix pid hCpi with stackSp := STACK_MEM_HI } =
      serializeTxWithCpi c ms sg ix pid hCpi := by
  unfold serializeTxWithCpi
  have h := (serializeTx_resets_runtime c ms sg ix pid).1
  cases hs : serializeTx c ms sg ix pid
  rw [hs] at h
  dsimp only at h
  subst h
  rfl

private theorem serializeTxWithCpi_mem_eq (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c ms sg ix pid hCpi).mem = (serializeTx c ms sg ix pid).mem := rfl

private theorem exec_err_outcome {P : ProgramDispatch} {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {e : UInt64} {t : SvmState}
    (hErr : P.exec c pid ms sg ix = .err e t) :
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts := by
  simp [ProgramDispatch.ok, ProgramDispatch.run, hErr, Contract.succeeded, commitStep]

private theorem splModelPred_iff_eval_splPre {n : Nat} {len : UInt64} {α β : Type}
    (flavor : TokenFlavor) (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (c : Chain) (pid : Pubkey)
    (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (idx : Fin n → Fin ms.length) (pda : Pubkey → Pubkey → Prop) :
    let x := Query.inputs c ms sg ix pid idx
    SplModelPred h.toCpiHandler spl x c.slot ⟨pid, ms, sg⟩ pda ↔
      (h.eval x c.slot).isOk = true ∧
        SplPre (some (SplEffectSpec.ofCall flavor h spl pda)) x c := by
  intro x
  constructor
  · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    have hEv' : h.eval x c.slot = .ok (v, res, fs₁, fs₂) := hEv
    have hIsOk : (h.eval x c.slot).isOk = true := by simp [hEv', Except.isOk, Except.toBool]
    have hAmt : effAmountOfEval h spl x c.slot = spl.amount v res := by
      simp [effAmountOfEval, hEv']
    refine ⟨hIsOk, ?_⟩
    dsimp only [SplPre, SplEffectSpec.ofCall]
    rw [hAmt]
    have hSig : x.signer spl.authAcct = true ∨ pda x.pid (x.key spl.authAcct) :=
      hAuth.elim (fun hMem => Or.inl (decide_eq_true (by simpa [x, Query.inputs] using hMem))) Or.inr
    exact ⟨hWrS, hWrD, hSig, hLe, hNoOv⟩
  · rintro ⟨hIsOk, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    cases hEv : h.eval x c.slot with
    | error e => simp [hEv, Except.isOk, Except.toBool] at hIsOk
    | ok tup =>
      rcases tup with ⟨v, res, fs₁, fs₂⟩
      have hAmt : effAmountOfEval h spl x c.slot = spl.amount v res := by
        simp [effAmountOfEval, hEv]
      dsimp only [SplEffectSpec.ofCall] at hWrS hWrD hAuth hLe hNoOv
      rw [hAmt] at hLe hNoOv
      have hAuth' : x.key spl.authAcct ∈ sg ∨ pda pid (x.key spl.authAcct) :=
        hAuth.elim (fun hSig => Or.inl (by
          have : decide ((Query.inputs c ms sg ix pid idx).key spl.authAcct ∈ sg) = true := hSig
          exact decide_eq_true_eq.mp this)) Or.inr
      exact ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth', hLe, hNoOv⟩

private theorem spl_auth_minStack_le {n : Nat} {α : Type} (a : SplAuthKind (Fin n) α) :
    a.minStack + 1 ≤ STACK_MEM_HI.toNat := by
  cases a with
  | signer _ =>
    simp [SplAuthKind.minStack]
    decide
  | pda _ _ _ _ =>
    simp [SplAuthKind.minStack]
    decide

/-- **Non-CPI `VerifiedHandlerN` Handler-Level Theorem (`exitStep_iff_nonCpi`)**:
    For any `k`-target `VerifiedHandlerN k (Fin n) len α β` routed via `parsePrefixStrict n`
    under `defaultCpiHandler`, proves `ExitStepIff` with `roles = all .distinct`, `eff = none`,
    `Enabled x c := (h.toUpdateN.eval x c.slot).isOk = true`, and
    `Eff x s c := (h.model x c.slot).commit s c` —
    including exact alias rejection via `parsePrefixStrict_reject_alias`. -/
theorem exitStep_iff_nonCpi {k n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (dupErr : UInt64)
    (h : VerifiedHandlerN k (Fin n) len α β)
    (safe : h.toUpdateN.Safe) (bound : h.toUpdateN.Bounded)
    (hNoCpi : P.cpiHandler = defaultCpiHandler)
    (hRoute : ∀ c pid ms sg ix,
      AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op → n ≤ ms.length →
      P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ExitStepIff P op (fun _ : Fin n => .distinct)
      (fun _ _ => True)
      (fun x c => (h.toUpdateN.eval x c.slot).isOk = true)
      none
      (fun x s c => (h.model x c.slot).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s _
    have hS : StrictInput.Prefix n c ms sg ix pid := S.toStrict
    have hVer := h.verify_prefix safe bound hS dupErr STACK_MEM_HI c.slot S.lenLe (fwd_pure _ c.slot)
    have hIdxEq : idx = prefixIndex n S.lenLe := rfl
    have hExecEq : P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO { hS.slots.sPre with stackSp := STACK_MEM_HI } := by
      have hSer : serializeTx c ms sg ix pid = { hS.slots.sPre with stackSp := STACK_MEM_HI } := by
        dsimp only [StrictInput.Prefix.slots, canonical]
        exact (serializeTxWithCpi_stackSp c ms sg ix pid defaultCpiHandler).symm.trans
          (serializeTxWithCpi_default c ms sg ix pid)
      rw [hRoute c pid ms sg ix S.bounds hPos hOp S.lenLe, hNoCpi, serializeTxWithCpi_default, hSer]
    have hOut := outcome_of_validates hVer.1
    have hEnIff : (h.model x c.slot).Enabled (fun _ _ => False) s c.acctOrEmpty ↔
        (h.toUpdateN.eval x c.slot).isOk = true := by
      have h1 := h.toUpdateN.enabled (c := c) (sg := sg) (ix := ix) (pid := pid) safe idx c.slot
      dsimp only [x, s, VerifiedHandlerN.model, idx, resolvedSlotIdx_distinct_eq] at h1 ⊢
      rw [h1]
      cases h.toUpdateN.eval (Query.inputs c ms sg ix pid (prefixIndex n S.lenLe)) c.slot with
      | error e => simp [Except.isOk, Except.toBool]
      | ok fs => simp [Except.isOk, Except.toBool]
    have hEx : Exact (h.model x c.slot) ((h.toUpdateN.eval x c.slot).isOk = true)
        (fun _ _ => False) s c.acctOrEmpty := hEnIff
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := Exact.outcome_iff hEx hOut
    have hProgOk : P.ok c pid ms sg ix =
        Contract.succeeded (h.entry (pure c.slot) dupErr ACC_MEM_LO
          { hS.slots.sPre with stackSp := STACK_MEM_HI }) := by
      simp [ProgramDispatch.ok, hExecEq]
    have hRunEq : (P.run c pid ms sg ix).accts =
        (commitStep c s (h.entry (pure c.slot) dupErr ACC_MEM_LO
          { hS.slots.sPre with stackSp := STACK_MEM_HI })).accts := by
      simp [ProgramDispatch.run, hExecEq, s]
    rw [hProgOk, hRunEq]
    simpa only [SplPre, and_true, hIdxEq] using ⟨hOk, hErr, hRoll, hCom⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
    have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
    have hvCpi : ValidSerializedInput (serializeTxWithCpi c ms sg ix pid P.cpiHandler)
        ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
      ValidSerializedInput.of_mem_eq (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler) hv
    have hAlias := parsePrefixStrict_reject_alias n dupErr hvCpi hAl hLen
    have hErr : P.exec c pid ms sg ix =
        .err dupErr (serializeTxWithCpi c ms sg ix pid P.cpiHandler) := by
      rw [hRoute c pid ms sg ix hB hPos hOp hLen]
      exact StrictInput.bind_error hAlias
    exact exec_err_outcome hErr

/-- **Self-Authority Classic SPL v1 Handler-Level Theorem (`exitStep_iff_spl_selfAuth`)**:
    Covers `VerifiedCpiEffectHandler` with `h.effect = .splTransfer spl` and `spl.authAcct = spl.src`,
    natively supporting repeated `[vault, mint, dst, vault]` CPI accounts and arbitrary
    `DupRole.WellFormed roles` (including `parsePrefixStrict` when `roles = all .distinct`). -/
theorem exitStep_iff_spl_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles)
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer spl)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = defaultCpiHandler ∨ P.cpiHandler = token2022CpiHandler)
    (hNeTarget : h.first ≠ h.second)
    (hNodup3 : ([spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPairDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid) (a b : Fin n),
      a ≠ b →
      resolvedSlotIdx roles ms S.lenLe a ≠ resolvedSlotIdx roles ms S.lenLe b)
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth spl x v x.pid))
      (fun x c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .classic h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    have hInj : ∀ {a b : Fin n}, idx a = idx b → a = b := fun {a b} hEq =>
      Classical.byContradiction fun hNe => hPairDist S a b hNe hEq
    have hNodupIdx3 : ([idx spl.src, idx spl.mint, idx spl.dst] : List (Fin ms.length)).Nodup := by
      change ([spl.src, spl.mint, spl.dst].map idx).Nodup
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hNodup3
      intro a b _ _ hNe hEq
      exact hNe (hInj hEq)
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiEffect_spl_selfAuth_iff h spl hAuthSelf hEff safe bound S.slots idx
      hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd (fun hE => hNeTarget (hInj hE)) hNodupIdx3
      (fun hE => hCleanSrc₁ (hInj hE)) (fun hE => hCleanSrc₂ (hInj hE))
      (fun hE => hCleanDst₁ (hInj hE)) (fun hE => hCleanDst₂ (hInj hE))
      (fun hE => hCleanMint₁ (hInj hE)) (fun hE => hCleanMint₂ (hInj hE))
      hPda (by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hSigNoPda
          exact hSigNoPda) hChain
    have hPred := splModelPred_iff_eval_splPre .classic h spl c pid ms sg ix idx pda
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr

/-- **Self-Authority Dynamic SPL v1 / Token-2022 170B ATA Handler-Level Theorem
    (`exitStep_iff_splDyn_selfAuth`)**:
    Covers `VerifiedCpiEffectHandler` with `h.effect = .splTransfer2022 spl allowKyc` and
    `spl.authAcct = spl.src` under `token2022CpiHandler`, natively supporting repeated
    `[vault, mint, dst, vault]` CPI accounts and arbitrary `DupRole.WellFormed roles`. -/
theorem exitStep_iff_splDyn_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles) (allowKyc : Bool)
    (h : VerifiedCpiEffectHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = token2022CpiHandler)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.tokProg, spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hPairDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid) (a b : Fin n),
      a ≠ b →
      resolvedSlotIdx roles ms S.lenLe a ≠ resolvedSlotIdx roles ms S.lenLe b)
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .token2022 h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    have hInj : ∀ {a b : Fin n}, idx a = idx b → a = b := fun {a b} hEq =>
      Classical.byContradiction fun hNe => hPairDist S a b hNe hEq
    have hNodupIdx4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] :
        List (Fin ms.length)).Nodup := by
      change ([spl.tokProg, spl.src, spl.mint, spl.dst].map idx).Nodup
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hNodup4
      intro a b _ _ hNe hEq
      exact hNe (hInj hEq)
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiEffect_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound
      S.slots idx hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (show pubkeyToBytes splToken2022ProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd (fun hE => hNeTarget (hInj hE)) hNodupIdx4
      (fun hE => hCleanSrc₁ (hInj hE)) (fun hE => hCleanSrc₂ (hInj hE))
      (fun hE => hCleanDst₁ (hInj hE)) (fun hE => hCleanDst₂ (hInj hE))
      (fun hE => hCleanMint₁ (hInj hE)) (fun hE => hCleanMint₂ (hInj hE))
      hPda (by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hSigNoPda
          exact hSigNoPda) hChain
    have hPred := splModelPred_iff_eval_splPre .token2022 h spl c pid ms sg ix idx pda
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr

/-- **Clock-Guarded Self-Authority Dynamic SPL v1 / Token-2022 Handler-Level Theorem
    (`exitStep_iff_splClockDyn_selfAuth`)**:
    Covers `VerifiedCpiClockHandler` with `h.base.effect = .splTransfer2022 spl allowKyc` and
    `spl.authAcct = spl.src` under `token2022CpiHandler` (ready for Core Op 7). -/
theorem exitStep_iff_splClockDyn_selfAuth {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (roles : Fin n → DupRole)
    (hwf : DupRole.WellFormed roles) (allowKyc : Bool)
    (h : VerifiedCpiClockHandler (Fin n) len α β) (spl : SplTransferCall (Fin n) α β)
    (hAuthSelf : spl.authAcct = spl.src) (hEff : h.base.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.base.toCpiUpdate2) (bound : h.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = token2022CpiHandler)
    (hNeTarget : h.base.first ≠ h.base.second)
    (hNodup4 : ([spl.tokProg, spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.base.first) (hCleanSrc₂ : spl.src ≠ h.base.second)
    (hCleanDst₁ : spl.dst ≠ h.base.first) (hCleanDst₂ : spl.dst ≠ h.base.second)
    (hCleanMint₁ : spl.mint ≠ h.base.first) (hCleanMint₂ : spl.mint ≠ h.base.second)
    (hPairDist : ∀ {c ms sg ix pid} (S : PrefixWithDup n roles c ms sg ix pid) (a b : Fin n),
      a ≠ b →
      resolvedSlotIdx roles ms S.lenLe a ≠ resolvedSlotIdx roles ms S.lenLe b)
    (hRoute : ∀ c pid ms sg ix (S : PrefixWithDup n roles c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.run (pure c.slot) (Query.slotCursor S.slots (resolvedSlotIdx roles ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler))
    (hAliasReject : ∀ c pid ms sg ix, AgaveTxBounds c ms sg ix →
      0 < ix.size → byteArrayRead ix 0 = op → DupViolates roles ms →
      ∃ e t, P.exec c pid ms sg ix = .err e t) :
    ExitStepIff P op roles
      (fun x c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.base.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x c => (h.guard c.slot).eval x = .ok () ∧ (h.base.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall .token2022 h.base spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hSigNoPda, hChain⟩
    let st := serializeTxWithCpi c ms sg ix pid P.cpiHandler
    have hNd : ∀ j : Fin n, S.slots.nonDup (idx j) = true := resolvedSlotIdx_nonDup hwf S
    have hInj : ∀ {a b : Fin n}, idx a = idx b → a = b := fun {a b} hEq =>
      Classical.byContradiction fun hNe => hPairDist S a b hNe hEq
    have hNodupIdx4 : ([idx spl.tokProg, idx spl.src, idx spl.mint, idx spl.dst] :
        List (Fin ms.length)).Nodup := by
      change ([spl.tokProg, spl.src, spl.mint, spl.dst].map idx).Nodup
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ hNodup4
      intro a b _ _ hNe hEq
      exact hNe (hInj hEq)
    have hStMem : st.mem = S.slots.sPre.mem := rfl
    have hTime : TxExecState (fun _ => False) (pure c.slot) st c.slot st := fwd_pure st c.slot
    have hIff := verifiedCpiClock_splDyn_selfAuth_iff h spl allowKyc hAuthSelf hEff safe bound
      S.slots idx hStMem c.slot hTime (hRoute c pid ms sg ix S hPos hOp)
      hHand rfl rfl rfl (show (0 : Nat) ≤ MAX_TX_DATA_ALLOC.toNat by decide) rfl
      (show pubkeyToBytes splTokenProgId ∉ ([] : List (List UInt8)) by simp)
      (show pubkeyToBytes splToken2022ProgId ∉ ([] : List (List UInt8)) by simp)
      (spl_auth_minStack_le spl.auth) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat from Nat.le_refl _)
      hNd (fun hE => hNeTarget (hInj hE)) hNodupIdx4
      (fun hE => hCleanSrc₁ (hInj hE)) (fun hE => hCleanSrc₂ (hInj hE))
      (fun hE => hCleanDst₁ (hInj hE)) (fun hE => hCleanDst₂ (hInj hE))
      (fun hE => hCleanMint₁ (hInj hE)) (fun hE => hCleanMint₂ (hInj hE))
      hPda (by
        cases hA : spl.auth with
        | pda _ _ _ _ => trivial
        | signer auth =>
          rw [hA] at hSigNoPda
          exact hSigNoPda) hChain
    have hPred : SplClockModelPred h spl x c.slot s pda ↔
        ((h.guard c.slot).eval x = .ok () ∧ (h.base.eval x c.slot).isOk = true) ∧
          SplPre (some (SplEffectSpec.ofCall .token2022 h.base spl pda)) x c := by
      have hBase := splModelPred_iff_eval_splPre .token2022 h.base spl c pid ms sg ix idx pda
      simp only [SplClockModelPred]
      constructor
      · rintro ⟨hG, hM⟩
        obtain ⟨hEv, hPre⟩ := hBase.mp hM
        exact ⟨⟨hG, hEv⟩, hPre⟩
      · rintro ⟨⟨hG, hEv⟩, hPre⟩
        exact ⟨hG, hBase.mpr ⟨hEv, hPre⟩⟩
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    exact ⟨hOk.trans hPred, hErr.trans (not_congr hPred),
      fun hN => hRoll (mt hPred.mp hN), fun hP => hCom (hPred.mpr hP)⟩
  · intro c pid ms sg ix hB hPos hOp hDup
    obtain ⟨e, t, hErr⟩ := hAliasReject c pid ms sg ix hB hPos hOp hDup
    exact exec_err_outcome hErr

/-- Strict-prefix (`roles = fun _ => .distinct`) `parsePrefixStrict` alias rejection helper for
    any `ProgramDispatch` routing via `parsePrefixStrict n`. -/
theorem alias_reject_of_parsePrefixStrict {n : Nat}
    (P : ProgramDispatch) (dupErr : UInt64)
    (cont : Query.Cursor (Fin n) → SolanaM Unit)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix)
    (hDup : DupViolates (fun _ : Fin n => .distinct) ms)
    (hMap : n ≤ ms.length →
      P.exec c pid ms sg ix =
        (parsePrefixStrict n ACC_MEM_LO dupErr >>= cont)
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ∃ e t, P.exec c pid ms sg ix = .err e t := by
  obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hvCpi : ValidSerializedInput (serializeTxWithCpi c ms sg ix pid P.cpiHandler)
      ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    ValidSerializedInput.of_mem_eq (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler) hv
  have hAlR := parsePrefixStrict_reject_alias n dupErr hvCpi hAl hLen
  refine ⟨dupErr, serializeTxWithCpi c ms sg ix pid P.cpiHandler, ?_⟩
  rw [hMap hLen]
  exact StrictInput.bind_error hAlR

/-- `parsePrefixWithDup` alias rejection helper for any `DupRole.WellFormed roles` when
    `DupViolates roles ms` holds. -/
theorem not_ok_of_parsePrefixWithDup {n : Nat} {roles : Fin n → DupRole}
    (hn64 : n < 2 ^ 64) (hwf : DupRole.WellFormed roles) (dupErr : UInt64)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) (hDup : DupViolates roles ms)
    (s : SvmState) (hMem : s.mem = (serializeTx c ms sg ix pid).mem)
    {res : (Fin n → AccountView) × Ptr × UInt64 × IxData × Ptr} {s' : SvmState} :
    parsePrefixWithDup n roles ACC_MEM_LO dupErr s ≠ .ok res s' := by
  obtain ⟨hLen, j, hRole, hIsDup⟩ := dupViolates_isDup (c := c) (sg := sg) hDup
  have hv := ValidSerializedInput.of_mem_eq hMem (serializeTx_valid_input_of_bounds c ms sg ix pid hB)
  exact parsePrefixWithDup_not_ok_of_dup_distinct hn64 hwf hRole hv
    (fun hj => by simpa [txAccSpecs_length] using hIsDup)

/-- **One-Call Self-Authority SPL Handler Theorem (`exitStep_iff`)**:
    Unified dispatch over `TokenFlavor` (`classic` or `token2022`) for any `VerifiedCpiEffectHandler`
    with self-authority (`spl.authAcct = spl.src`) and `parsePrefixStrict n` routing. -/
theorem exitStep_iff {n : Nat} {len : UInt64} {α β : Type}
    (P : ProgramDispatch) (op : UInt8) (dupErr : UInt64) (flavor : TokenFlavor)
    (allowKyc : Bool) (h : VerifiedCpiEffectHandler (Fin n) len α β)
    (spl : SplTransferCall (Fin n) α β) (hAuthSelf : spl.authAcct = spl.src)
    (hEff : match flavor with
      | .classic   => h.effect = .splTransfer spl
      | .token2022 => h.effect = .splTransfer2022 spl allowKyc)
    (safe : SafeDistinct h.toCpiUpdate2) (bound : h.toCpiUpdate2.Bounded)
    (pda : Pubkey → Pubkey → Prop)
    (hHand : P.cpiHandler = flavor.handler)
    (hNeTarget : h.first ≠ h.second)
    (hNodup4 : ([spl.tokProg, spl.src, spl.mint, spl.dst] : List (Fin n)).Nodup)
    (hCleanSrc₁ : spl.src ≠ h.first) (hCleanSrc₂ : spl.src ≠ h.second)
    (hCleanDst₁ : spl.dst ≠ h.first) (hCleanDst₂ : spl.dst ≠ h.second)
    (hCleanMint₁ : spl.mint ≠ h.first) (hCleanMint₂ : spl.mint ≠ h.second)
    (hRoute : ∀ c pid ms sg ix,
      AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = op → n ≤ ms.length →
      P.exec c pid ms sg ix =
        h.entry (pure c.slot) dupErr ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid P.cpiHandler)) :
    ExitStepIff P op (fun _ : Fin n => .distinct)
      (fun x c =>
        (∀ a k, spl.auth.pdaPred x a x.pid k → pda x.pid k) ∧
        (match spl.auth with
          | .signer auth => ¬ pda x.pid (x.key auth)
          | .pda _ _ _ _ => True) ∧
        (∀ v res fs₁ fs₂, h.eval x c.slot = .ok (v, res, fs₁, fs₂) →
          match flavor with
          | .classic   => SplChainPreV1SelfAuth spl x v x.pid
          | .token2022 => SplChainPreDynSelfAuth spl allowKyc x v x.pid))
      (fun x c => (h.eval x c.slot).isOk = true)
      (some (SplEffectSpec.ofCall flavor h spl pda))
      (fun x s c => (h.model x c.slot c.acctOrEmpty).commit s c) := by
  have hPairDist : ∀ {c ms sg ix pid}
      (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid) (a b : Fin n),
      a ≠ b → resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe a ≠
        resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe b := by
    intro c ms sg ix pid S a b hNe hEq
    exact hNe (Fin.ext (by simpa [resolvedSlotIdx] using congrArg Fin.val hEq))
  have hRunRoute : ∀ c pid ms sg ix
      (S : PrefixWithDup n (fun _ : Fin n => .distinct) c ms sg ix pid),
      0 < ix.size → byteArrayRead ix 0 = op →
      P.exec c pid ms sg ix =
        h.toCpiUpdate2.run (pure c.slot)
          (Query.slotCursor S.slots (resolvedSlotIdx (fun _ : Fin n => .distinct) ms S.lenLe))
          (serializeTxWithCpi c ms sg ix pid P.cpiHandler) := by
    intro c pid ms sg ix S hPos hOp
    rw [hRoute c pid ms sg ix S.bounds hPos hOp S.lenLe]
    dsimp only [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
      VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry]
    have hNd : ∀ j : Fin n, S.slots.nonDup (prefixIndex n S.lenLe j) = true :=
      fun j => by simpa [resolvedSlotIdx_distinct_eq] using
        resolvedSlotIdx_nonDup (fun _ => trivial) S j
    have hParse := parsePrefixStrict_valid_mem n dupErr S.slots S.lenLe hNd
      (serializeTxWithCpi_mem_eq c ms sg ix pid P.cpiHandler)
    rw [CheckedDispatch.bind_ok hParse]
    rfl
  cases flavor with
  | classic =>
    exact exitStep_iff_spl_selfAuth P op (fun _ => .distinct) (fun _ => trivial) h spl
      hAuthSelf hEff safe bound pda (Or.inl hHand) hNeTarget (List.nodup_cons.mp hNodup4).2
      hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂ hPairDist
      hRunRoute (fun c pid ms sg ix hB hPos hOp hDup =>
        alias_reject_of_parsePrefixStrict P dupErr
          (fun cur => h.toCpiUpdate2.run (pure c.slot) cur) hB hDup
          (fun hL => by
            simpa [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
              VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry,
              VerifiedCpiHandler2.run] using hRoute c pid ms sg ix hB hPos hOp hL))
  | token2022 =>
    exact exitStep_iff_splDyn_selfAuth P op (fun _ => .distinct) (fun _ => trivial) allowKyc h spl
      hAuthSelf hEff safe bound pda hHand hNeTarget hNodup4
      hCleanSrc₁ hCleanSrc₂ hCleanDst₁ hCleanDst₂ hCleanMint₁ hCleanMint₂ hPairDist
      hRunRoute (fun c pid ms sg ix hB hPos hOp hDup =>
        alias_reject_of_parsePrefixStrict P dupErr
          (fun cur => h.toCpiUpdate2.run (pure c.slot) cur) hB hDup
          (fun hL => by
            simpa [VerifiedCpiEffectHandler.entry, VerifiedCpiEffectHandler.toCpiHandler,
              VerifiedCpiEffectHandler.toCpiUpdate2, VerifiedCpiHandler2.entry,
              VerifiedCpiHandler2.run] using hRoute c pid ms sg ix hB hPos hOp hL))

/-! ### 4. Generic Liveness (`ExitStepIff.toStage`) & Ledger (`ExitStepIff.ledgerVC`) Corollaries -/

/-- **Liveness Corollary (`ExitStepIff.toStage`)**:
    Lifts ANY `ExitStepIff P op roles Pre Enabled eff Eff` instance directly into a 1-step
    `DslLiveness.LivenessStage` over `DslChainStep pid P.entrypoint P.cpiHandler ...`,
    composable via `composeLiveness` and `delayedExitLiveness`. -/
theorem ExitStepIff.toStage {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    {pid : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Start Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hSign : ∀ c, Start c → ∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k)
    (hSetup : ∀ c, Start c →
      ∃ (S : PrefixWithDup n roles c (metas c) (signers c) (ix c) pid),
        0 < (ix c).size ∧ byteArrayRead (ix c) 0 = op ∧
        let idx := resolvedSlotIdx roles (metas c) S.lenLe
        let x := Query.inputs c (metas c) (signers c) (ix c) pid idx
        Pre x c ∧ Enabled x c ∧ SplPre eff x c)
    (hPostRel : ∀ c (S : PrefixWithDup n roles c (metas c) (signers c) (ix c) pid) c',
      Start c →
      let idx := resolvedSlotIdx roles (metas c) S.lenLe
      let x := Query.inputs c (metas c) (signers c) (ix c) pid idx
      let s : Scope := ⟨pid, metas c, signers c⟩
      c'.accts = Eff x s c →
      (∃ sPost, P.exec c pid (metas c) (signers c) (ix c) = .ok () sPost ∧
        c' = commitTx c (metas c) (signers c) sPost) →
      Post c' ∧ Rel c c') :
    LivenessStage
      (DslChainStep pid P.entrypoint P.cpiHandler isOffCurve isProgPda allowedSigners)
      Start Post Rel :=
  dslStep metas signers ix fun c hStart => by
    obtain ⟨S, hPos, hOp, hPre, hEn, hSpl⟩ := hSetup c hStart
    have hIff := (hStep.1 c pid (metas c) (signers c) (ix c) S hPos hOp hPre)
    have hOk : P.ok c pid (metas c) (signers c) (ix c) = true := hIff.1.mpr ⟨hEn, hSpl⟩
    have hAccts : (P.run c pid (metas c) (signers c) (ix c)).accts =
        Eff (Query.inputs c (metas c) (signers c) (ix c) pid
          (resolvedSlotIdx roles (metas c) S.lenLe)) ⟨pid, metas c, signers c⟩ c :=
      hIff.2.2.2 ⟨hEn, hSpl⟩
    cases hEx : P.exec c pid (metas c) (signers c) (ix c) with
    | err e t =>
      simp [ProgramDispatch.ok, hEx, Contract.succeeded] at hOk
    | ok u sPost =>
      cases u
      have hRunC : commitTx c (metas c) (signers c) sPost =
          P.run c pid (metas c) (signers c) (ix c) := by
        simp [ProgramDispatch.run, hEx, commitStep]
      have hPR := hPostRel c S (commitTx c (metas c) (signers c) sPost) hStart
        (by rw [hRunC]
            exact hAccts) ⟨sPost, hEx, rfl⟩
      have hExSp : P.entrypoint ACC_MEM_LO
          { serializeTxWithCpi c (metas c) (signers c) (ix c) pid P.cpiHandler with
            stackSp := STACK_MEM_HI } = .ok () sPost := by
        rwa [serializeTxWithCpi_stackSp]
      exact ⟨hSign c hStart, sPost, hExSp, hPR.1, hPR.2⟩

/-- **Ledger VC Corollary (`ExitStepIff.ledgerVC`)**:
    Discharges a per-op `DslLedger.LedgerSpec` solvency bound `L.total (P.run ...).accts ≤ B'`
    directly from any `ExitStepIff` instance (via `LedgerSpec.solvency_step_of_local_delta`),
    covering both enabled transactions (`Eff` commit) and failing/aliased transactions
    (rollback preserves `L.total` when `B ≤ B'`). -/
theorem ExitStepIff.ledgerVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    (L : LedgerSpec) (fp : List Pubkey) {B B' : Nat}
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSolv : L.total c.accts ≤ B)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let idx := resolvedSlotIdx roles ms S.lenLe
        let x := Query.inputs c ms sg ix pid idx
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x c ∧
        (Enabled x c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) + B ≤ L.localSum fp c.accts + B')) ∨
      DupViolates roles ms)
    (hLeB : B ≤ B') :
    L.total (P.run c pid ms sg ix).accts ≤ B' := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      refine L.solvency_step_of_local_delta (fp := fp) (fun k hk hNot => ?_) hSolv ?_
      · rw [hAccts]
        exact hFr k hk hNot
      · rw [hAccts]
        exact hLoc
    · rw [hIff.2.2.1 hCond]
      exact Nat.le_trans hSolv hLeB
  · rw [(hStep.2 c pid ms sg ix hB hPos hOp hDup).2]
    exact Nat.le_trans hSolv hLeB

/-- **Exact Ledger Conservation Corollary (`ExitStepIff.ledgerEqVC`)**:
    Discharges `L.total (P.run ...).accts = L.total c.accts` directly from `ExitStepIff`
    (via `LedgerSpec.delta_preserves_ledger`). -/
theorem ExitStepIff.ledgerEqVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    (L : LedgerSpec) (fp : List Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let idx := resolvedSlotIdx roles ms S.lenLe
        let x := Query.inputs c ms sg ix pid idx
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x c ∧
        (Enabled x c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) = L.localSum fp c.accts)) ∨
      DupViolates roles ms) :
    L.total (P.run c pid ms sg ix).accts = L.total c.accts := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      refine L.delta_preserves_ledger (fp := fp) (fun k hk hNot => ?_) ?_
      · rw [hAccts]
        exact hFr k hk hNot
      · rw [hAccts]
        exact hLoc
    · rw [hIff.2.2.1 hCond]
  · rw [(hStep.2 c pid ms sg ix hB hPos hOp hDup).2]

/-- **Solvency Preservation Corollary (`ExitStepIff.solventVC`)**:
    Discharges `L.Solvent vaultKey (P.run c pid ms sg ix).accts` directly from `ExitStepIff`
    for `L : LedgerSpec` (covers both enabled deposits/withdrawals and rejected/aliased txs). -/
theorem ExitStepIff.solventVC {n : Nat} {P : ProgramDispatch} {op : UInt8}
    {roles : Fin n → DupRole} {Pre Enabled : Query.Inputs (Fin n) → Chain → Prop}
    {eff : Option (SplEffectSpec n)} {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hStep : ExitStepIff P op roles Pre Enabled eff Eff)
    (L : LedgerSpec) (vaultKey : Pubkey) (fp : List Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSolv : L.Solvent vaultKey c.accts)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hPreOrFail : (∃ (S : PrefixWithDup n roles c ms sg ix pid),
        let idx := resolvedSlotIdx roles ms S.lenLe
        let x := Query.inputs c ms sg ix pid idx
        let s : Scope := ⟨pid, ms, sg⟩
        Pre x c ∧
        (Enabled x c → SplPre eff x c →
          (∀ k ∈ L.keys, k ∉ fp → L.contrib k (Eff x s c k) = L.contrib k (c.accts k)) ∧
          L.localSum fp (Eff x s c) + vaultSplBalance c.accts vaultKey ≤
            L.localSum fp c.accts + vaultSplBalance (Eff x s c) vaultKey)) ∨
      DupViolates roles ms) :
    L.Solvent vaultKey (P.run c pid ms sg ix).accts := by
  rcases hPreOrFail with ⟨S, hPre, hDelta⟩ | hDup
  · have hIff := hStep.1 c pid ms sg ix S hPos hOp hPre
    by_cases hCond : Enabled (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c ∧
        SplPre eff (Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)) c
    · obtain ⟨hFr, hLoc⟩ := hDelta hCond.1 hCond.2
      have hAccts := hIff.2.2.2 hCond
      change L.total (P.run c pid ms sg ix).accts ≤ vaultSplBalance (P.run c pid ms sg ix).accts vaultKey
      rw [hAccts]
      exact L.solvency_step_of_local_delta (fun k hk hNot => hFr k hk hNot) hSolv hLoc
    · unfold LedgerSpec.Solvent
      rw [hIff.2.2.1 hCond]
      exact hSolv
  · unfold LedgerSpec.Solvent
    rw [(hStep.2 c pid ms sg ix hB hPos hOp hDup).2]
    exact hSolv

end Percolator.Audit
