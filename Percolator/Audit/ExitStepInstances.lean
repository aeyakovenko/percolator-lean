import Percolator.Audit.ExitStepProofs
import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Proofs.VaultPayoutsFwd

/-!
# Percolator.Audit.ExitStepInstances

Concrete instantiations of `ExitStepIff` (`percolator-lean#330` B1) over REAL compiled
`Percolator.Core.dispatch` for the 3 authority-gated PDA SPL vault payout opcodes:
- Op 9  (`IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`),
- Op 21 (`IxOp.claimReward`,       `VaultOps.handleClaimReward`),
- Op 25 (`IxOp.withdrawBuffer`,    `VaultOps.handleWithdrawBuffer`),

in both classic SPL Token v1 (`TokenFlavor.classic`, `defaultCpiHandler`) and dynamic SPL v1 ∨
Token-2022 165B / 170B `ImmutableOwner` ATA (`TokenFlavor.token2022`, `token2022CpiHandler`),
with zero `LocalTxSetup`, full `DupViolates` alias rejection, re-expression of `PayoutSplV1Iff` /
`PayoutSplDyn2022Iff`, `ExitStepIff.toStage` (Op 9 liveness), and `ExitStepIff.solventVC` /
`ExitStepIff.solvent_targetStep` (Op 9 `dexLiabilityLedger` solvency + trace step).
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.VaultOps
open Percolator.Core.Audit Percolator.Core.Proofs
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs

/-! ### 1. `VaultSlot ↔ Fin 7` Canonical Indexing & `SplEffectSpec` -/

/-- Inverse bijection `VaultSlot → Fin 7` matching `payoutSlotIdx isReward hLen`. -/
def vaultToFin7 (isReward : Bool) : VaultSlot → Fin 7
  | .dex     => 0
  | .state   => 1
  | .auth    => 2
  | .tok     => if isReward then 5 else 3
  | .mint    => if isReward then 3 else 4
  | .vault   => if isReward then 4 else 5
  | .tokProg => 6

/-- Lift `Query.Inputs (Fin 7)` to `Query.Inputs VaultSlot` via `vaultToFin7 isReward`. -/
def vaultInputs (isReward : Bool) (x : Query.Inputs (Fin 7)) : Query.Inputs VaultSlot where
  key      := fun v => x.key (vaultToFin7 isReward v)
  acct     := fun v => x.acct (vaultToFin7 isReward v)
  writable := fun v => x.writable (vaultToFin7 isReward v)
  signer   := fun v => x.signer (vaultToFin7 isReward v)
  ix       := x.ix
  pid      := x.pid

private theorem vaultInputs_eq (isReward : Bool) (c : Chain) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey) (hLen : 7 ≤ ms.length) :
    Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen) =
      vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) := by
  have hFun : payoutSlotIdx isReward hLen = fun v => prefixIndex 7 hLen (vaultToFin7 isReward v) :=
    funext fun v => by
      cases isReward
      all_goals cases v
      all_goals rfl
  rw [hFun]
  rfl

/-- Evaluated payout transfer amount for `payoutV1Handler` / `payoutEffHandler`. -/
def payoutAmtOfEval (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool) (x : Query.Inputs (Fin 7)) (_slot : UInt64) : UInt64 :=
  match (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (vaultInputs isReward x) 0 with
  | .ok (v, _, _, _) => v.amt
  | .error _ => 0

/-- Canonical `SplEffectSpec 7` for `VaultPayoutsDsl` (Op 9 / Op 21 / Op 25). -/
def payoutEffSpec (flavor : TokenFlavor) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool) (pda : Pubkey → Pubkey → Prop) : SplEffectSpec 7 where
  flavor := flavor
  src    := vaultToFin7 isReward .vault
  dst    := vaultToFin7 isReward .tok
  auth   := vaultToFin7 isReward .vault
  amt    := payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward
  pda    := pda

/-- Real `Percolator.Core.dispatch` paired with `flavor.handler`. -/
def coreDispatch (flavor : TokenFlavor) : ProgramDispatch :=
  ⟨Percolator.Core.dispatch, flavor.handler⟩

/-! ### 2. `unpack7` Alias Rejection Helper -/

private theorem parseStrict7_reject_alias {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c ms sg ix) (dupErr : UInt64)
    (hAl : StrictInput.Aliased 7 ms) (hLen : 7 ≤ ms.length) :
    let st := serializeTxWithCpi c ms sg ix pid hCpi
    Input.parseStrict7 ACC_MEM_LO dupErr st = .err dupErr st := by
  intro st
  have hv0 := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hv : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    ValidSerializedInput.of_mem_eq (show st.mem = (serializeTx c ms sg ix pid).mem from rfl) hv0
  have hSpecsLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  have hP7 := hv.parse7_valid (hSpecsLen.symm ▸ hLen)
  have hFail : ¬ ∀ k : Fin 7,
      st.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k.val) = ABI.nonDupMarker := by
    intro hAll
    apply hAl
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.length_map, List.length_take] at hi hj
    have hNd (k : Nat) (hk : k < 7) : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false :=
      nonDup_of_marker_on_validInput hv (k := k) (by omega) (hAll ⟨k, hk⟩)
    rw [List.getElem_map, List.getElem_map, List.getElem_take, List.getElem_take]
    exact txAccSpecs_nonDup_key_ne c ms sg (i := i) (j := j) (by omega) (by omega)
      (Nat.ne_of_lt hlt) (hNd i (by omega)) (hNd j (by omega))
  let p := accPtr ACC_MEM_LO (txAccSpecs c ms sg)
  have hStep : ∀ k, st.mem (p k) = ABI.nonDupMarker → AccountView.requireNonDup (p k) dupErr st = .ok () st :=
    fun k hMk => (AccountView.requireNonDup_ok_iff _ dupErr st st).mpr ⟨hMk, rfl⟩
  have hErr : ∀ k, st.mem (p k) ≠ ABI.nonDupMarker → AccountView.requireNonDup (p k) dupErr st = .err dupErr st :=
    fun k hNe => requireNonDup_rejects_dup_preserves_state _ _ _ hNe
  unfold Input.parseStrict7
  rw [bind_ok hP7]
  dsimp only
  by_cases h0 : st.mem (p 0) = ABI.nonDupMarker
  · rw [bind_ok (hStep 0 h0)]
    by_cases h1 : st.mem (p 1) = ABI.nonDupMarker
    · rw [bind_ok (hStep 1 h1)]
      by_cases h2 : st.mem (p 2) = ABI.nonDupMarker
      · rw [bind_ok (hStep 2 h2)]
        by_cases h3 : st.mem (p 3) = ABI.nonDupMarker
        · rw [bind_ok (hStep 3 h3)]
          by_cases h4 : st.mem (p 4) = ABI.nonDupMarker
          · rw [bind_ok (hStep 4 h4)]
            by_cases h5 : st.mem (p 5) = ABI.nonDupMarker
            · rw [bind_ok (hStep 5 h5)]
              exact StrictInput.bind_error (hErr 6 fun h6 => hFail fun
                | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
                | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6)
            · exact StrictInput.bind_error (hErr 5 h5)
          · exact StrictInput.bind_error (hErr 4 h4)
        · exact StrictInput.bind_error (hErr 3 h3)
      · exact StrictInput.bind_error (hErr 2 h2)
    · exact StrictInput.bind_error (hErr 1 h1)
  · exact StrictInput.bind_error (hErr 0 h0)

private theorem payout_alias_reject {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op)
    (hDup : DupViolates (fun _ : Fin 7 => .distinct) ms) :
    let P : ProgramDispatch := ⟨Percolator.Core.dispatch, hCpi⟩
    P.ok c pid ms sg ix = false ∧ (P.run c pid ms sg ix).accts = c.accts := by
  intro P
  obtain ⟨hLen, hAl⟩ := dupViolates_iff_aliased_distinct.mp hDup
  let st := serializeTxWithCpi c ms sg ix pid hCpi
  have hP7Err : Input.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts st =
      .err PErr.aliasedAccounts st :=
    parseStrict7_reject_alias hB PErr.aliasedAccounts hAl hLen
  have hExecErr : P.exec c pid ms sg ix = .err PErr.aliasedAccounts st := by
    change Percolator.Core.dispatch ACC_MEM_LO st = .err PErr.aliasedAccounts st
    rw [dispatch_route_mem hB (show st.mem = (canonical hB pid).sPre.mem from rfl) hPos,
      hOp, hRouteOp st]
    cases isReward with
    | false => exact StrictInput.bind_error (StrictInput.bind_error hP7Err)
    | true => exact StrictInput.bind_error (StrictInput.bind_error hP7Err)
  simp [ProgramDispatch.ok, ProgramDispatch.run, hExecErr, Contract.succeeded, commitStep]

/-! ### 3. Shared Parameterized `ExitStepIff` Proofs for `VaultPayoutsDsl` -/

private theorem splModelPred_iff_payoutPre (flavor : TokenFlavor)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (hLen : 7 ≤ ms.length) (pda : Pubkey → Pubkey → Prop) :
    let idx := payoutSlotIdx isReward hLen
    let xv := Query.inputs c ms sg ix pid idx
    let x7 := Query.inputs c ms sg ix pid (prefixIndex 7 hLen)
    let hv := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    SplModelPred hv payoutSplCall xv 0 ⟨pid, ms, sg⟩ pda ↔
      (hv.eval (vaultInputs isReward x7) 0).isOk = true ∧
        SplPre (some (payoutEffSpec flavor authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) x7 c := by
  intro idx xv x7 hv
  have hXv : xv = vaultInputs isReward x7 := vaultInputs_eq isReward c ms sg ix pid hLen
  have hAmtOf : ∀ {v res fs₁ fs₂}, hv.eval (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) →
      payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward x7 c.slot = v.amt := by
    intro v res fs₁ fs₂ hEv
    dsimp only [payoutAmtOfEval]
    rw [show (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
      (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) from hEv]
  constructor
  · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    have hEv' : hv.eval (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) := hXv ▸ hEv
    refine ⟨by simp [hEv', Except.isOk, Except.toBool], ?_⟩
    dsimp only [SplPre, payoutEffSpec]
    rw [hAmtOf hEv']
    exact ⟨by simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrS,
      by simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrD,
      hAuth.elim
        (fun hM => Or.inl (decide_eq_true (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hM)))
        (fun hP => Or.inr (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hP)),
      by simpa [x7, xv, hXv, vaultInputs, payoutSplCall] using hLe,
      by simpa [x7, xv, hXv, vaultInputs, payoutSplCall] using hNoOv⟩
  · rintro ⟨hIsOk, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    cases hEv : hv.eval (vaultInputs isReward x7) 0 with
    | error e => simp [hEv, Except.isOk, Except.toBool] at hIsOk
    | ok tup =>
      rcases tup with ⟨v, res, fs₁, fs₂⟩
      dsimp only [payoutEffSpec] at hWrS hWrD hAuth hLe hNoOv
      rw [hAmtOf hEv] at hLe hNoOv
      exact ⟨v, res, fs₁, fs₂, hXv ▸ hEv,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrS,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrD,
        hAuth.elim
          (fun hSig => Or.inl (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall,
              SplTransferCall.authAcct, SplAuthKind.acct] using hSig))
          (fun hPda => Or.inr (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall,
              SplTransferCall.authAcct, SplAuthKind.acct] using hPda)),
        by simpa [hXv, vaultInputs, payoutSplCall] using hLe,
        by simpa [hXv, vaultInputs, payoutSplCall] using hNoOv⟩

/-- Shared parameterized `ExitStepIff` theorem for `VaultPayoutsDsl` under classic SPL Token v1. -/
theorem payout_exitStep_v1 (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
    ExitStepIff (coreDispatch .classic) op (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs isReward x) v x.pid))
      (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splV1_prefix_iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward
      hAuthFit hStFit hDexBFit hRouteOp S.lenLe S.toStrict hPos hOp (Or.inl rfl)
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv))
    have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
      allowZeroAll isReward c pid ms sg ix S.lenLe pda
    have hPred' : SplModelPred (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll)
        payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe)) 0 s pda ↔
        ((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x) 0).isOk = true ∧
          SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
            x c := by simpa [hIdxEq, x, s] using hPred
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'), fun hN => hRoll (mt hPred'.mp hN),
      fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)⟩
  · exact fun c pid ms sg ix hB hPos hOp hDup =>
      payout_alias_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp hDup

/-- Shared parameterized `ExitStepIff` theorem for `VaultPayoutsDsl` under dynamic SPL v1 ∨
    Token-2022 165B / 170B `ImmutableOwner` ATA (`token2022CpiHandler`). -/
theorem payout_exitStep_dyn2022 (op : UInt8) (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll allowKyc isReward : Bool)
    (hAuthFit : authOff.toNat + 32 ≤ Market.size.toNat)
    (hStFit : stateBucketOff.toNat + 8 ≤ Market.size.toNat)
    (hDexBFit : dexBucketOff.toNat + 8 ≤ Dex.size.toNat)
    (hRouteOp : ∀ s, route op ACC_MEM_LO s =
      (if isReward then runReward7 else runVault7)
        (payoutHandler authOff stateBucketOff dexBucketOff allowZeroAll) ACC_MEM_LO s)
    (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
    ExitStepIff (coreDispatch .token2022) op (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs isReward x) v x.pid))
      (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splDyn2022_prefix_iff op authOff stateBucketOff dexBucketOff
      allowZeroAll allowKyc isReward hAuthFit hStFit hDexBFit hRouteOp S.lenLe S.toStrict hPos hOp
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv))
    have hPred := splModelPred_iff_payoutPre .token2022 authOff stateBucketOff dexBucketOff
      allowZeroAll isReward c pid ms sg ix S.lenLe pda
    have hEvalEq : (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
        (vaultInputs isReward x) 0 =
        (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x) 0 := rfl
    have hToCpi : (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiHandler.eval =
        (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval := rfl
    have hPred' : SplModelPred
        (payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).toCpiHandler
        payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe)) 0 s pda ↔
        ((payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc).eval
          (vaultInputs isReward x) 0).isOk = true ∧
          SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
            allowZeroAll isReward pda)) x c := by
      rw [hEvalEq]
      simpa [hIdxEq, x, s, SplModelPred, hToCpi] using hPred
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'), fun hN => hRoll (mt hPred'.mp hN),
      fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)⟩
  · exact fun c pid ms sg ix hB hPos hOp hDup =>
      payout_alias_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward hRouteOp hB hPos hOp hDup

/-! ### 4. Core Ops 9 / 21 / 25 `ExitStepIff` Instances & `PayoutSpl*Iff` Bridges -/

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    ExitStepIff (coreDispatch .classic) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 25 (`WithdrawBuffer`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem withdrawBuffer_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false
    ExitStepIff (coreDispatch .classic) IxOp.withdrawBuffer (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false false pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 21 (`ClaimReward`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem claimReward_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true
    ExitStepIff (coreDispatch .classic) IxOp.claimReward (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs true x) v x.pid))
      (fun x _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 25 (`WithdrawBuffer`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawBuffer_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawBuffer (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.bufferAuthOff Market.bufferOff
        Dex.totalBufferOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 21 (`ClaimReward`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem claimReward_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.claimReward (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs true x) v x.pid))
      (fun x _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.model (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true allowKyc true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-! ### 5. Thin Glue Bridges: `PayoutSpl*Iff`, `ExitStepIff.toStage`, and Op 9 `solventVC` / `solvent_targetStep` -/

private theorem payoutSplV1Iff_of_exitStep (op : UInt8)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hInst : ∀ pda,
      let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
      ExitStepIff (coreDispatch .classic) op (fun _ : Fin 7 => .distinct)
        (fun x _ =>
          (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
          (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
            SplChainPreV1SelfAuth payoutSplCall (vaultInputs isReward x) v x.pid))
        (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplV1Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = _ := vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk), fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
    allowZeroAll isReward c pid ms sg ix hLen pda
  have hCoreOk : coreOk c pid ms sg ix = (coreDispatch .classic).ok c pid ms sg ix := by
    simp [coreOk, coreDispatch, TokenFlavor.handler, ProgramDispatch.ok, ProgramDispatch.exec,
      serializeTxWithCpi_default]
  have hRunCore : (runCore c pid ms sg ix).accts = ((coreDispatch .classic).run c pid ms sg ix).accts := by
    simp only [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, ProgramDispatch.exec, serializeTxWithCpi_default]
    unfold commitStep runCore executeChainTxn
    cases hr : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u t =>
      cases u
      simp [hr]
    | err e t => simp [hr]
  rw [hCoreOk, hRunCore]
  obtain ⟨hOk', hErr', hRoll', hCom'⟩ := hStep
  simp only [resolvedSlotIdx_distinct_eq] at hOk' hErr' hRoll' hCom'
  refine ⟨hOk'.trans hPred.symm, hErr'.trans (not_congr hPred).symm, fun hN => hRoll' (mt hPred.mpr hN),
    fun hP => by simpa [hXv] using hCom' (hPred.mp hP)⟩

/-- Restates `withdrawInsurance_splV1_iff` as a 2-line corollary of `withdrawInsurance_exitStep_v1`. -/
theorem withdrawInsurance_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false :=
  payoutSplV1Iff_of_exitStep IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false withdrawInsurance_exitStep_v1

/-- Restates `withdrawBuffer_splV1_iff` as a 2-line corollary of `withdrawBuffer_exitStep_v1`. -/
theorem withdrawBuffer_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false :=
  payoutSplV1Iff_of_exitStep IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false withdrawBuffer_exitStep_v1

/-- Restates `claimReward_splV1_iff` as a 2-line corollary of `claimReward_exitStep_v1`. -/
theorem claimReward_splV1_iff_of_exitStep :
    PayoutSplV1Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true :=
  payoutSplV1Iff_of_exitStep IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true claimReward_exitStep_v1

private theorem payoutSplDyn2022Iff_of_exitStep (op : UInt8)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hInst : ∀ allowKyc pda,
      let h := payoutEffHandler authOff stateBucketOff dexBucketOff allowZeroAll allowKyc
      ExitStepIff (coreDispatch .token2022) op (fun _ : Fin 7 => .distinct)
        (fun x _ =>
          (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
          (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
            SplChainPreDynSelfAuth payoutSplCall allowKyc (vaultInputs isReward x) v x.pid))
        (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplDyn2022Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = _ := vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst allowKyc pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk), fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred' : SplModelPred h.toCpiHandler payoutSplCall x 0 ⟨pid, ms, sg⟩ pda ↔
      (h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c :=
    splModelPred_iff_payoutPre .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward
      c pid ms sg ix hLen pda
  obtain ⟨hOk, hErr, hRoll, hCom⟩ := hStep
  simp only [resolvedSlotIdx_distinct_eq] at hOk hErr hRoll hCom
  refine ⟨hOk.trans hPred'.symm, hErr.trans (not_congr hPred').symm, fun hN => hRoll (mt hPred'.mpr hN),
    fun hP => by simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mp hP)⟩

/-- Restates `withdrawInsurance_splDyn2022_iff` via `withdrawInsurance_exitStep_dyn2022`. -/
theorem withdrawInsurance_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
      Dex.totalInsuranceOff false false :=
  payoutSplDyn2022Iff_of_exitStep IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false false withdrawInsurance_exitStep_dyn2022

/-- Restates `withdrawBuffer_splDyn2022_iff` via `withdrawBuffer_exitStep_dyn2022`. -/
theorem withdrawBuffer_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
      Dex.totalBufferOff false false :=
  payoutSplDyn2022Iff_of_exitStep IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false false withdrawBuffer_exitStep_dyn2022

/-- Restates `claimReward_splDyn2022_iff` via `claimReward_exitStep_dyn2022`. -/
theorem claimReward_splDyn2022_iff_of_exitStep :
    PayoutSplDyn2022Iff IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
      Dex.totalRewardsOff true true :=
  payoutSplDyn2022Iff_of_exitStep IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true claimReward_exitStep_dyn2022

/-- Constructive `DslLiveness.LivenessStage` for Core Op 9 (`WithdrawInsurance`) via `ExitStepIff.toStage`. -/
theorem withdrawInsurance_exitStep_toStage
    {pid : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Start Post : Chain → Prop} {Rel : Chain → Chain → Prop}
    (pda : Pubkey → Pubkey → Prop)
    (metas : Chain → List TxAccMeta) (signers : Chain → List Pubkey) (ix : Chain → ByteArray)
    (hSign : ∀ c, Start c → ∀ k ∈ signers c, allowedSigners k ∧ ¬ isOffCurve k)
    (hSetup : ∀ c, Start c →
      ∃ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c (metas c) (signers c) (ix c) pid),
        0 < (ix c).size ∧ byteArrayRead (ix c) 0 = IxOp.withdrawInsurance ∧
        let x := Query.inputs c (metas c) (signers c) (ix c) pid (prefixIndex 7 S.lenLe)
        let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid) ∧
        (hv.eval (vaultInputs false x) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff
          Dex.totalInsuranceOff false false pda)) x c)
    (hPostRel : ∀ c (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c (metas c) (signers c) (ix c) pid) c',
      Start c →
      let x := Query.inputs c (metas c) (signers c) (ix c) pid (prefixIndex 7 S.lenLe)
      let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
      let s : Scope := ⟨pid, metas c, signers c⟩
      c'.accts = (hv.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit s c →
      (∃ sPost, (coreDispatch .classic).exec c pid (metas c) (signers c) (ix c) = .ok () sPost ∧
        c' = commitTx c (metas c) (signers c) sPost) →
      Post c' ∧ Rel c c') :
    LivenessStage
      (DslChainStep pid Percolator.Core.dispatch defaultCpiHandler isOffCurve isProgPda allowedSigners)
      Start Post Rel :=
  (withdrawInsurance_exitStep_v1 pda).toStage metas signers ix hSign
    (fun c hS => match hSetup c hS with | ⟨S, h1, h2, h3, h4, h5, h6⟩ => ⟨S, h1, h2, ⟨h3, h4⟩, h5, h6⟩)
    (fun c S c' hS hAc hEx => hPostRel c S c' hS hAc hEx)

private def dexSum (d : ByteArray) : Nat :=
  (Dex.readBytes d).totalCapital.toNat + (Dex.readBytes d).totalInsurance.toNat +
    (Dex.readBytes d).totalResidual.toNat + (Dex.readBytes d).totalRewards.toNat + (Dex.readBytes d).totalBuffer.toNat

private theorem dex_withdrawIns_ledger_step {d : ByteArray} (hSz : Dex.size.toNat ≤ d.size)
    {amt : UInt64} (hLe : amt ≤ byteArrayReadU64 d Dex.totalInsuranceOff.toNat) (newVb : UInt64) :
    let d' := patch (patch d Dex.totalInsuranceOff.toNat
      (u64ToLeBytes (byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt)))
      Dex.vaultBalanceOff.toNat (u64ToLeBytes newVb)
    dexSum d' = dexSum d - amt.toNat := by
  intro d'
  have hOffs : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat ∧ Dex.totalInsuranceOff.toNat + 8 ≤ Dex.size.toNat ∧
      Dex.totalResidualOff.toNat + 8 ≤ Dex.size.toNat ∧ Dex.totalRewardsOff.toNat + 8 ≤ Dex.size.toNat ∧
      Dex.totalBufferOff.toNat + 8 ≤ Dex.size.toNat := by decide
  have hSz1 : (patch d Dex.totalInsuranceOff.toNat
      (u64ToLeBytes (byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt))).size = d.size := patch_size _ _ _
  have hCap : (Dex.readBytes d').totalCapital = (Dex.readBytes d).totalCapital :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hIns : (Dex.readBytes d').totalInsurance = byteArrayReadU64 d Dex.totalInsuranceOff.toNat - amt :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans (Contract.byteArrayReadU64_patch_u64 (by omega))
  have hRes : (Dex.readBytes d').totalResidual = (Dex.readBytes d).totalResidual :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hRew : (Dex.readBytes d').totalRewards = (Dex.readBytes d).totalRewards :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hBuf : (Dex.readBytes d').totalBuffer = (Dex.readBytes d).totalBuffer :=
    (byteArrayReadU64_patch_disjoint (by omega) (by decide)).trans
      (byteArrayReadU64_patch_disjoint (by omega) (by decide))
  have hIns0 : (Dex.readBytes d).totalInsurance = byteArrayReadU64 d Dex.totalInsuranceOff.toNat := rfl
  simp only [dexSum]
  rw [hCap, hIns, hRes, hRew, hBuf, UInt64.toNat_sub_of_le _ _ hLe, ← hIns0]
  have hLeN : amt.toNat ≤ (Dex.readBytes d).totalInsurance.toNat := UInt64.le_iff_toNat_le.mp hLe
  omega

private theorem commit_eq_of_wr_live (ct : Contract) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (c : Chain) (k : Pubkey) (hWr : metaIsWritable ms k = true)
    (hLam : (ct.apply c.acctOrEmpty k).lamports ≠ 0) :
    ct.commit ⟨pid, ms, sg⟩ c k = some (ct.apply c.acctOrEmpty k) := by
  simp only [Contract.commit, hWr, ↓reduceIte]
  rw [beq_false_of_ne hLam]
  rfl

private theorem withdrawIns_eff_delta {c : Chain} {pid dexKey vaultKey : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid) (pda : Pubkey → Pubkey → Prop)
    (hDexKey : (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)).key 0 = dexKey)
    (hVaultKey : (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)).key 5 = vaultKey)
    (hDexLive : (c.acctOrEmpty dexKey).lamports ≠ 0) (hVaultLive : (c.acctOrEmpty vaultKey).lamports ≠ 0)
    (hPre : ∀ v res fs₁ fs₂,
      (payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false).eval
        (vaultInputs false (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) 0 =
        .ok (v, res, fs₁, fs₂) →
      SplChainPreV1SelfAuth payoutSplCall (vaultInputs false (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) v pid)
    (hEn : ((payoutV1Handler Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false).eval (vaultInputs false
          (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe))) 0).isOk = true)
    (hSpl : SplPre (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
        (Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)) c) :
    let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
    let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    let effAccts := (hv.splModel payoutSplCall (vaultInputs false x) 0 c.acctOrEmpty).commit ⟨pid, ms, sg⟩ c
    let L := dexLiabilityLedger dexKey
    (∀ k ∈ L.keys, k ∉ [dexKey] → L.contrib k (effAccts k) = L.contrib k (c.accts k)) ∧
    L.localSum [dexKey] effAccts + vaultSplBalance c.accts vaultKey ≤
      L.localSum [dexKey] c.accts + vaultSplBalance effAccts vaultKey := by
  intro x hv effAccts L
  refine ⟨fun k hk hNot => absurd hk (by simp [L, dexLiabilityLedger, hNot]), ?_⟩
  let xv := vaultInputs false x
  cases hEv : hv.eval xv 0 with
  | error e =>
    rw [hEv] at hEn
    cases hEn
  | ok tup =>
    rcases tup with ⟨r, res, fs₁, fs₂⟩
    have hV1 := hPre r res fs₁ fs₂ hEv
    obtain ⟨_, _, hWrDex, _, _, hWrVault, _, hSzDex, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, hrEq, hLeDex, _, hResEq, _, hFs2⟩ :=
      (payoutHandler_eval_ok_iff Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false xv 0 r res fs₁ fs₂).mp hEv
    have hInj : ∀ i j : Fin 7, i ≠ j → x.key i ≠ x.key j := fun i j hNe =>
      S.slots.key_ne (fun hEq => hNe (Fin.ext (by simpa [prefixIndex] using congrArg Fin.val hEq)))
        (resolvedSlotIdx_nonDup (fun _ => trivial) S i) (resolvedSlotIdx_nonDup (fun _ => trivial) S j)
    have hKeyDex : xv.key .dex = dexKey := hDexKey
    have hKeyVault : xv.key .vault = vaultKey := hVaultKey
    have hSpl' := hSpl
    dsimp only [SplPre, payoutEffSpec] at hSpl'
    rw [show payoutAmtOfEval Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false false
      x c.slot = r.amt by simp [payoutAmtOfEval, hv, xv, hEv]] at hSpl'
    obtain ⟨_, _, _, hLeVault, _⟩ := hSpl'
    let db1 := (hv.localModel xv 0).apply c.acctOrEmpty
    have hEvU : hv.toCpiUpdate2.eval xv 0 = .ok (r, res, fs₁, fs₂) := hEv
    dsimp only [VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2] at hEvU
    have hDb1Of : ∀ k, k ≠ xv.key .state → k ≠ xv.key .dex → db1 k = c.acctOrEmpty k := fun k h1 h2 => by
      dsimp only [db1, VerifiedCpiHandler.VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2]
      rw [hEvU]
      simp [Query.CpiUpdate2.localContract, Contract.apply, Query.Update2.words_other, hv, payoutV1Handler, h1, h2]
    have hAppEq : ∀ k, (hv.splModel payoutSplCall xv 0 c.acctOrEmpty).apply c.acctOrEmpty k =
        (Contract.splTransfer db1 (xv.key .vault) (xv.key .tok) r.amt).apply db1 k := fun k => by
      unfold VerifiedCpiHandler.VerifiedCpiHandler2.splModel VerifiedCpiHandler.VerifiedCpiHandler2.cpiModel
        VerifiedCpiHandler.VerifiedCpiHandler2.splBody VerifiedCpiHandler.ofExcept
      simp [Contract.apply, hv, xv, hEv, SplTransferCall.contract, payoutSplCall, db1]
    have hAppDex : (hv.splModel payoutSplCall xv 0 c.acctOrEmpty).apply c.acctOrEmpty dexKey =
        (Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey := by
      have hDexNeSt : dexKey ≠ xv.key .state := hKeyDex ▸ hInj 0 1 (by decide)
      rw [hAppEq, Contract.splTransfer_apply_other (hKeyDex ▸ hInj 0 5 (by decide)) (hKeyDex ▸ hInj 0 3 (by decide))]
      dsimp only [db1, VerifiedCpiHandler.VerifiedCpiHandler2.localModel, Query.CpiUpdate2.localModel,
        VerifiedCpiHandler.VerifiedCpiHandler2.toCpiUpdate2]
      rw [hEvU]
      simp only [Query.CpiUpdate2.localContract, Contract.apply, hv, payoutV1Handler, hKeyDex]
      rw [hFs2]
      simp [Contract.words, Contract.apply, Query.Update2.words_other, hDexNeSt]
    have hDexAcct : xv.acct .dex = c.acctOrEmpty dexKey := show c.acctOrEmpty (xv.key .dex) = _ from hKeyDex ▸ rfl
    have hVaultAcct : xv.acct .vault = c.acctOrEmpty vaultKey :=
      show c.acctOrEmpty (xv.key .vault) = _ from hKeyVault ▸ rfl
    have hEffDex : effAccts dexKey = some ((Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey) :=
      hAppDex ▸ commit_eq_of_wr_live _ pid ms sg c dexKey (hKeyDex ▸ hWrDex)
        (by
          rw [hAppDex, hFs2]
          simpa [Contract.words, Contract.apply] using hDexLive)
    have hDataD : ((Contract.words dexKey fs₂).apply c.acctOrEmpty dexKey).data =
        patch (patch (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat
          (u64ToLeBytes (byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat - r.amt)))
          Dex.vaultBalanceOff.toNat (u64ToLeBytes res.2.2) := by
      rw [hFs2]
      simp only [Contract.words, Contract.apply]
      rw [hResEq, hrEq, hDexAcct]
      rfl
    have hSzDexNat : Dex.size.toNat ≤ (c.acctOrEmpty dexKey).data.size := by
      have hMod := Nat.mod_le (c.acctOrEmpty dexKey).data.size (2 ^ 64)
      have hEqSz := congrArg UInt64.toNat hSzDex
      rw [UInt64.toNat_ofNat', hDexAcct] at hEqSz
      omega
    have hLeIns : r.amt ≤ byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat := by
      have h1 : r.amt ≤ r.dexBucket := UInt64.le_iff_toNat_le.mpr hLeDex
      rwa [show r.dexBucket = byteArrayReadU64 (c.acctOrEmpty dexKey).data Dex.totalInsuranceOff.toNat by
        rw [hrEq, hDexAcct]] at h1
    have hLocEff : L.localSum [dexKey] effAccts = dexSum (c.acctOrEmpty dexKey).data - r.amt.toNat := by
      simp only [L, KeyedLedger.localSum, sumKeys, dexLiabilityLedger, hEffDex, hDataD,
        List.mem_singleton, decide_true, ↓reduceIte, List.filter_cons, List.filter_nil]
      exact dex_withdrawIns_ledger_step hSzDexNat hLeIns res.2.2
    have hLocPre : L.localSum [dexKey] c.accts = dexSum (c.acctOrEmpty dexKey).data := by
      cases hcD : c.accts dexKey with
      | none => exact absurd hSzDexNat (by
          simp only [Chain.acctOrEmpty, hcD]
          decide)
      | some d0 => simp [L, KeyedLedger.localSum, sumKeys, dexLiabilityLedger, hcD, Chain.acctOrEmpty, dexSum]
    have hDb1Vault : db1 vaultKey = c.acctOrEmpty vaultKey :=
      hDb1Of vaultKey (hKeyVault ▸ hInj 5 1 (by decide)) (hKeyVault ▸ hInj 5 0 (by decide))
    have hDb1Tok : db1 (xv.key .tok) = c.acctOrEmpty (xv.key .tok) :=
      hDb1Of (xv.key .tok) (hInj 3 1 (by decide)) (hInj 3 0 (by decide))
    have hFitV : 72 ≤ (db1 (xv.key .vault)).data.size := by
      have hSzV : (xv.acct .vault).data.size = 165 := hV1.srcSz
      rw [hKeyVault, hDb1Vault, ← hVaultAcct, hSzV]
      decide
    have hFitT : 72 ≤ (db1 (xv.key .tok)).data.size := by
      have hSz : (c.acctOrEmpty (xv.key .tok)).data.size = 165 := hV1.dstSz
      rw [hDb1Tok]
      omega
    have hAmtS := (Contract.splTransfer_amounts (db := db1) (amount := r.amt)
      (show xv.key .vault ≠ xv.key .tok from hInj 5 3 (by decide)) hFitV hFitT).1
    have hEffVault : effAccts vaultKey =
        some ((Contract.splTransfer db1 (xv.key .vault) (xv.key .tok) r.amt).apply db1 vaultKey) :=
      hAppEq vaultKey ▸ commit_eq_of_wr_live _ pid ms sg c vaultKey (hKeyVault ▸ hWrVault)
        (by
          rw [hAppEq, HandlerCpiWriteback.splTransfer_lamports, hDb1Vault]
          exact hVaultLive)
    have hVPre : vaultSplBalance c.accts vaultKey = (c.acctOrEmpty vaultKey).splAmount.toNat := by
      cases hcV : c.accts vaultKey with
      | none => exact absurd hFitV (by
          rw [hKeyVault, hDb1Vault]
          simp only [Chain.acctOrEmpty, hcV]
          decide)
      | some v0 => simp [vaultSplBalance, hcV, Chain.acctOrEmpty]
    have hVEff : vaultSplBalance effAccts vaultKey = (c.acctOrEmpty vaultKey).splAmount.toNat - r.amt.toNat := by
      simp only [vaultSplBalance, hEffVault]
      rw [← hKeyVault, hAmtS, hKeyVault, hDb1Vault]
      exact UInt64.toNat_sub_of_le _ _ (by rwa [← hVaultAcct])
    have hLeVNat := UInt64.le_iff_toNat_le.mp (by rwa [← hVaultAcct] : r.amt ≤ (c.acctOrEmpty vaultKey).splAmount)
    have hLeSum : r.amt.toNat ≤ dexSum (c.acctOrEmpty dexKey).data := by
      have h1 : r.amt.toNat ≤ (Dex.readBytes (c.acctOrEmpty dexKey).data).totalInsurance.toNat :=
        UInt64.le_iff_toNat_le.mp hLeIns
      unfold dexSum
      omega
    rw [hLocEff, hLocPre, hVPre, hVEff]
    omega

/-- **Core Op 9 (`WithdrawInsurance`) `dexLiabilityLedger` Solvency VC (`withdrawInsurance_solventVC`)**. -/
theorem withdrawInsurance_solventVC (pda : Pubkey → Pubkey → Prop) (dexKey vaultKey : Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSolv : (dexLiabilityLedger dexKey).Solvent vaultKey c.accts)
    (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hPreOrFail : (∃ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid),
        let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
        let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
        x.key 0 = dexKey ∧ x.key 5 = vaultKey ∧
        (c.acctOrEmpty dexKey).lamports ≠ 0 ∧ (c.acctOrEmpty vaultKey).lamports ≠ 0 ∧
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid)) ∨
      DupViolates (fun _ : Fin 7 => .distinct) ms) :
    (dexLiabilityLedger dexKey).Solvent vaultKey ((coreDispatch .classic).run c pid ms sg ix).accts :=
  hPreOrFail.elim
    (fun ⟨S, hDK, hVK, hDL, hVL, hPda, hPre⟩ =>
      (withdrawInsurance_exitStep_v1 pda).solventVC (dexLiabilityLedger dexKey) vaultKey [dexKey]
        hSolv hB hPos hOp (Or.inl ⟨S, ⟨hPda, hPre⟩, fun hEn hSpl =>
          withdrawIns_eff_delta S pda hDK hVK hDL hVL hPre hEn hSpl⟩))
    (fun hDup => (withdrawInsurance_exitStep_v1 pda).solventVC (dexLiabilityLedger dexKey) vaultKey [dexKey]
      hSolv hB hPos hOp (Or.inr hDup))

/-- **Core Op 9 (`WithdrawInsurance`) Trace-Step Solvency Adapter (`withdrawInsurance_solvent_targetStep`)**. -/
theorem withdrawInsurance_solvent_targetStep (pda : Pubkey → Pubkey → Prop) (dexKey vaultKey : Pubkey)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} (hSolv : (dexLiabilityLedger dexKey).Solvent vaultKey c.accts)
    (hB : AgaveTxBounds c ms sg ix) (hLen : 7 ≤ ms.length)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.withdrawInsurance)
    (hOk : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost)
    (hPre : ∀ (S : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid),
      let x := Query.inputs c ms sg ix pid (prefixIndex 7 S.lenLe)
      let hv := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
      x.key 0 = dexKey ∧ x.key 5 = vaultKey ∧
      (c.acctOrEmpty dexKey).lamports ≠ 0 ∧ (c.acctOrEmpty vaultKey).lamports ≠ 0 ∧
      (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
      (∀ v res fs₁ fs₂, hv.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
        SplChainPreV1SelfAuth payoutSplCall (vaultInputs false x) v x.pid)) :
    (dexLiabilityLedger dexKey).Solvent vaultKey (commitTx c ms sg sPost).accts :=
  ((withdrawInsurance_exitStep_v1 pda).solvent_targetStep (fun _ => trivial) rfl
    (dexLiabilityLedger dexKey) vaultKey hSolv hB hLen hPos hOp hOk fun S =>
      let ⟨hDK, hVK, hDL, hVL, hPda, hV1⟩ := hPre S
      ⟨⟨hPda, hV1⟩, fun hEn hSpl => ⟨[dexKey],
        withdrawIns_eff_delta S pda hDK hVK hDL hVL hV1 hEn hSpl⟩⟩).1

end Percolator.Audit
