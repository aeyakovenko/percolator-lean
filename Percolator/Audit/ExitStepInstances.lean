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
`PayoutSplDyn2022Iff`, and `ExitStepIff.toStage` / `ExitStepIff.solventVC` corollaries.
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
open Percolator.Verify.TypedChainComposition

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
  have hIdx : ∀ v : VaultSlot,
      payoutSlotIdx isReward hLen v = prefixIndex 7 hLen (vaultToFin7 isReward v) := by
    intro v
    cases isReward with
    | false =>
      cases v with
      | dex => rfl | state => rfl | auth => rfl
      | tok => rfl | mint => rfl | vault => rfl | tokProg => rfl
    | true =>
      cases v with
      | dex => rfl | state => rfl | auth => rfl
      | tok => rfl | mint => rfl | vault => rfl | tokProg => rfl
  have hFun : payoutSlotIdx isReward hLen = fun v => prefixIndex 7 hLen (vaultToFin7 isReward v) :=
    funext hIdx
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
  have hStep : ∀ k (hk : k < 7), st.mem (p k) = ABI.nonDupMarker →
      AccountView.requireNonDup (p k) dupErr st = .ok () st := fun k _ hMk =>
    (AccountView.requireNonDup_ok_iff _ dupErr st st).mpr ⟨hMk, rfl⟩
  have hErr : ∀ k, st.mem (p k) ≠ ABI.nonDupMarker →
      AccountView.requireNonDup (p k) dupErr st = .err dupErr st := fun k hNe =>
    requireNonDup_rejects_dup_preserves_state _ _ _ hNe
  unfold Input.parseStrict7
  rw [bind_ok hP7]
  dsimp only
  by_cases h0 : st.mem (p 0) = ABI.nonDupMarker
  · rw [bind_ok (hStep 0 (by decide) h0)]
    by_cases h1 : st.mem (p 1) = ABI.nonDupMarker
    · rw [bind_ok (hStep 1 (by decide) h1)]
      by_cases h2 : st.mem (p 2) = ABI.nonDupMarker
      · rw [bind_ok (hStep 2 (by decide) h2)]
        by_cases h3 : st.mem (p 3) = ABI.nonDupMarker
        · rw [bind_ok (hStep 3 (by decide) h3)]
          by_cases h4 : st.mem (p 4) = ABI.nonDupMarker
          · rw [bind_ok (hStep 4 (by decide) h4)]
            by_cases h5 : st.mem (p 5) = ABI.nonDupMarker
            · rw [bind_ok (hStep 5 (by decide) h5)]
              have h6 : st.mem (p 6) ≠ ABI.nonDupMarker := fun h6 => by
                apply hFail
                intro k
                match k with
                | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1 | ⟨2, _⟩ => exact h2
                | ⟨3, _⟩ => exact h3 | ⟨4, _⟩ => exact h4 | ⟨5, _⟩ => exact h5
                | ⟨6, _⟩ => exact h6
              exact StrictInput.bind_error (hErr 6 h6)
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
    | false =>
      unfold runVault7 VaultTransferAccs.unpack unpack7
      exact StrictInput.bind_error (StrictInput.bind_error hP7Err)
    | true =>
      unfold runReward7 RewardTransferAccs.unpack unpack7
      exact StrictInput.bind_error (StrictInput.bind_error hP7Err)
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
  constructor
  · rintro ⟨v, res, fs₁, fs₂, hEv, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    have hEv' : hv.eval (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) := hXv ▸ hEv
    have hIsOk : (hv.eval (vaultInputs isReward x7) 0).isOk = true := by
      simp [hEv', Except.isOk, Except.toBool]
    have hAmt : payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward x7 c.slot =
        v.amt := by
      dsimp only [payoutAmtOfEval]
      rw [show (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) from hEv']
    refine ⟨hIsOk, ?_⟩
    dsimp only [SplPre, payoutEffSpec]
    rw [hAmt]
    have hWrS' : x7.writable (vaultToFin7 isReward .vault) = true := by
      simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrS
    have hWrD' : x7.writable (vaultToFin7 isReward .tok) = true := by
      simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall] using hWrD
    have hSig : x7.signer (vaultToFin7 isReward .vault) = true ∨
        pda x7.pid (x7.key (vaultToFin7 isReward .vault)) :=
      hAuth.elim
        (fun hMem => Or.inl (decide_eq_true (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hMem)))
        (fun hPda => Or.inr (by
          simpa [x7, xv, hXv, vaultInputs, Query.inputs, payoutSplCall,
            SplTransferCall.authAcct, SplAuthKind.acct] using hPda))
    exact ⟨hWrS', hWrD', hSig,
      by simpa [hXv, vaultInputs, payoutSplCall] using hLe,
      by simpa [hXv, vaultInputs, payoutSplCall] using hNoOv⟩
  · rintro ⟨hIsOk, hWrS, hWrD, hAuth, hLe, hNoOv⟩
    cases hEv : hv.eval (vaultInputs isReward x7) 0 with
    | error e => simp [hEv, Except.isOk, Except.toBool] at hIsOk
    | ok tup =>
      rcases tup with ⟨v, res, fs₁, fs₂⟩
      have hAmt : payoutAmtOfEval authOff stateBucketOff dexBucketOff allowZeroAll isReward x7 c.slot =
          v.amt := by
        dsimp only [payoutAmtOfEval]
        rw [show (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x7) 0 = .ok (v, res, fs₁, fs₂) from hEv]
      dsimp only [payoutEffSpec] at hWrS hWrD hAuth hLe hNoOv
      rw [hAmt] at hLe hNoOv
      have hAuth' : xv.key payoutSplCall.authAcct ∈ sg ∨ pda pid (xv.key payoutSplCall.authAcct) :=
        hAuth.elim
          (fun hSig => Or.inl (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall,
              SplTransferCall.authAcct, SplAuthKind.acct] using hSig))
          (fun hPda => Or.inr (by
            simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall, SplTransferCall.authAcct,
              SplAuthKind.acct] using hPda))
      exact ⟨v, res, fs₁, fs₂, hXv ▸ hEv,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrS,
        by simpa [hXv, vaultInputs, x7, Query.inputs, payoutSplCall] using hWrD,
        hAuth',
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
          PayoutV1Pre (vaultInputs isReward x) v x.pid))
      (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hS : StrictInput.Prefix 7 c ms sg ix pid := S.toStrict
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splV1_prefix_iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward
      hAuthFit hStFit hDexBFit hRouteOp S.lenLe hS hPos hOp
      (Or.inl (rfl : defaultCpiHandler = defaultCpiHandler))
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => payoutV1Pre_to_splChainPre (hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)))
    have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
      allowZeroAll isReward c pid ms sg ix S.lenLe pda
    have hPred' : SplModelPred (payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll)
        payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe)) 0 s pda ↔
        ((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
          (vaultInputs isReward x) 0).isOk = true ∧
          SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff
            allowZeroAll isReward pda)) x c := by
      simpa [hIdxEq, x, s] using hPred
    obtain ⟨hOk, hErr, hRoll, hCom⟩ := hIff
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'),
      fun hN => hRoll (mt hPred'.mp hN), fun hP => ?_⟩
    simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)
  · intro c pid ms sg ix hB hPos hOp hDup
    exact payout_alias_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward
      hRouteOp hB hPos hOp hDup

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
          PayoutDynPre allowKyc (vaultInputs isReward x) v x.pid))
      (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
      (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
      (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c) := by
  refine ⟨?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp idx x s ⟨hPda, hPre⟩
    have hS : StrictInput.Prefix 7 c ms sg ix pid := S.toStrict
    have hIdxEq : idx = prefixIndex 7 S.lenLe := rfl
    have hXv : Query.inputs c ms sg ix pid (payoutSlotIdx isReward S.lenLe) = vaultInputs isReward x := by
      dsimp only [x]
      rw [vaultInputs_eq, hIdxEq]
    have hIff := payout_splDyn2022_prefix_iff op authOff stateBucketOff dexBucketOff
      allowZeroAll allowKyc isReward hAuthFit hStFit hDexBFit hRouteOp S.lenLe hS hPos hOp
      (fun a k hk => hPda a k (hXv ▸ hk))
      (fun v res fs₁ fs₂ hEv => payoutDynPre_to_splChainPre (hXv.symm ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)))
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
    refine ⟨hOk.trans hPred', hErr.trans (not_congr hPred'),
      fun hN => hRoll (mt hPred'.mp hN), fun hP => ?_⟩
    simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mpr hP)
  · intro c pid ms sg ix hB hPos hOp hDup
    exact payout_alias_reject op authOff stateBucketOff dexBucketOff allowZeroAll isReward
      hRouteOp hB hPos hOp hDup

/-! ### 4. Core Ops 9 / 21 / 25 `ExitStepIff` Instances & `PayoutSpl*Iff` Bridges -/

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.classic` `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_v1 (pda : Pubkey → Pubkey → Prop) :
    let h := payoutV1Handler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false
    ExitStepIff (coreDispatch .classic) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          PayoutV1Pre (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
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
          PayoutV1Pre (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.bufferAuthOff Market.bufferOff
        Dex.totalBufferOff false false pda))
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
          PayoutV1Pre (vaultInputs true x) v x.pid))
      (fun x _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .classic Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.splModel payoutSplCall (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_v1 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 9 (`WithdrawInsurance`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawInsurance_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff
      false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawInsurance (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          PayoutDynPre allowKyc (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.insuranceAuthOff Market.insuranceOff
        Dex.totalInsuranceOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawInsurance Market.insuranceAuthOff Market.insuranceOff
    Dex.totalInsuranceOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 25 (`WithdrawBuffer`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem withdrawBuffer_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff
      false allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.withdrawBuffer (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs false x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs false x) 0 = .ok (v, res, fs₁, fs₂) →
          PayoutDynPre allowKyc (vaultInputs false x) v x.pid))
      (fun x _ => (h.eval (vaultInputs false x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.bufferAuthOff Market.bufferOff
        Dex.totalBufferOff false false pda))
      (fun x s c => (h.model (vaultInputs false x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.withdrawBuffer Market.bufferAuthOff Market.bufferOff
    Dex.totalBufferOff false allowKyc false (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-- **Core Op 21 (`ClaimReward`)** as a `TokenFlavor.token2022` dynamic `ExitStepIff` instance. -/
theorem claimReward_exitStep_dyn2022 (allowKyc : Bool) (pda : Pubkey → Pubkey → Prop) :
    let h := payoutEffHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff
      true allowKyc
    ExitStepIff (coreDispatch .token2022) IxOp.claimReward (fun _ : Fin 7 => .distinct)
      (fun x _ =>
        (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs true x) a x.pid k → pda x.pid k) ∧
        (∀ v res fs₁ fs₂, h.eval (vaultInputs true x) 0 = .ok (v, res, fs₁, fs₂) →
          PayoutDynPre allowKyc (vaultInputs true x) v x.pid))
      (fun x _ => (h.eval (vaultInputs true x) 0).isOk = true)
      (some (payoutEffSpec .token2022 Market.rewardRecipientOff Market.rewardAccruedOff
        Dex.totalRewardsOff true true pda))
      (fun x s c => (h.model (vaultInputs true x) 0 c.acctOrEmpty).commit s c) :=
  payout_exitStep_dyn2022 IxOp.claimReward Market.rewardRecipientOff Market.rewardAccruedOff
    Dex.totalRewardsOff true allowKyc true (by decide) (by decide) (by decide) (fun _ => rfl) pda

/-! ### 5. Thin Glue Bridges: `PayoutSpl*Iff`, `ExitStepIff.toStage`, and `ExitStepIff.solventVC` -/

private theorem payoutSplV1Iff_of_exitStep (op : UInt8)
    (authOff stateBucketOff dexBucketOff : UInt64) (allowZeroAll isReward : Bool)
    (hInst : ∀ pda,
      let h := payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll
      ExitStepIff (coreDispatch .classic) op (fun _ : Fin 7 => .distinct)
        (fun x _ =>
          (∀ a k, payoutSplCall.auth.pdaPred (vaultInputs isReward x) a x.pid k → pda x.pid k) ∧
          (∀ v res fs₁ fs₂, h.eval (vaultInputs isReward x) 0 = .ok (v, res, fs₁, fs₂) →
            PayoutV1Pre (vaultInputs isReward x) v x.pid))
        (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.splModel payoutSplCall (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplV1Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) :=
    vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk),
      fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred := splModelPred_iff_payoutPre .classic authOff stateBucketOff dexBucketOff
    allowZeroAll isReward c pid ms sg ix hLen pda
  have hCoreOk : coreOk c pid ms sg ix = (coreDispatch .classic).ok c pid ms sg ix := by
    simp [coreOk, coreDispatch, TokenFlavor.handler, ProgramDispatch.ok, ProgramDispatch.exec,
      serializeTxWithCpi_default]
  have hRunCore : (runCore c pid ms sg ix).accts =
      ((coreDispatch .classic).run c pid ms sg ix).accts := by
    simp only [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, ProgramDispatch.exec,
      serializeTxWithCpi_default]
    unfold commitStep runCore executeChainTxn
    cases hr : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
    | ok u t =>
      cases u
      simp [hr]
    | err e t => simp [hr]
  rw [hCoreOk, hRunCore]
  have hStep' : ((coreDispatch .classic).ok c pid ms sg ix = true ↔
      ((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) ∧
      ((coreDispatch .classic).ok c pid ms sg ix = false ↔
      ¬ (((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c)) ∧
      (¬ (((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) →
        ((coreDispatch .classic).run c pid ms sg ix).accts = c.accts) ∧
      ((((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .classic authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) →
        ((coreDispatch .classic).run c pid ms sg ix).accts =
        (h.splModel payoutSplCall (vaultInputs isReward
          (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0 c.acctOrEmpty).commit ⟨pid, ms, sg⟩ c) := by
    simpa [resolvedSlotIdx_distinct_eq] using hStep
  obtain ⟨hOk', hErr', hRoll', hCom'⟩ := hStep'
  refine ⟨hOk'.trans hPred.symm, hErr'.trans (not_congr hPred).symm,
    fun hN => hRoll' (mt hPred.mpr hN), fun hP => ?_⟩
  simpa [hXv] using hCom' (hPred.mp hP)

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
            PayoutDynPre allowKyc (vaultInputs isReward x) v x.pid))
        (fun x _ => (h.eval (vaultInputs isReward x) 0).isOk = true)
        (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff allowZeroAll isReward pda))
        (fun x s c => (h.model (vaultInputs isReward x) 0 c.acctOrEmpty).commit s c)) :
    PayoutSplDyn2022Iff op authOff stateBucketOff dexBucketOff allowZeroAll isReward := by
  intro allowKyc c pid ms sg ix hLen pda S hPos hOp idx x h hPda hPre
  have hS : PrefixWithDup 7 (fun _ : Fin 7 => .distinct) c ms sg ix pid :=
    PrefixWithDup.ofLocal (fun _ => trivial) S hLen
  have hXv : x = vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) :=
    vaultInputs_eq isReward c ms sg ix pid hLen
  have hStep := (hInst allowKyc pda).1 c pid ms sg ix hS hPos hOp
    ⟨fun a k hk => hPda a k (hXv ▸ hk),
      fun v res fs₁ fs₂ hEv => hXv ▸ hPre v res fs₁ fs₂ (hXv ▸ hEv)⟩
  have hPred := splModelPred_iff_payoutPre .token2022 authOff stateBucketOff dexBucketOff
    allowZeroAll isReward c pid ms sg ix hLen pda
  have hPred' : SplModelPred h.toCpiHandler payoutSplCall x 0 ⟨pid, ms, sg⟩ pda ↔
      ((h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) :=
    show SplModelPred h.toCpiHandler payoutSplCall (Query.inputs c ms sg ix pid (payoutSlotIdx isReward hLen))
        0 ⟨pid, ms, sg⟩ pda ↔
      ((payoutV1Handler authOff stateBucketOff dexBucketOff allowZeroAll).eval
        (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c from hPred
  have hStep' : ((coreDispatch .token2022).ok c pid ms sg ix = true ↔
      (h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) ∧
      ((coreDispatch .token2022).ok c pid ms sg ix = false ↔
      ¬ ((h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c)) ∧
      (¬ ((h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) →
        ((coreDispatch .token2022).run c pid ms sg ix).accts = c.accts) ∧
      (((h.eval (vaultInputs isReward (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0).isOk = true ∧
        SplPre (some (payoutEffSpec .token2022 authOff stateBucketOff dexBucketOff
          allowZeroAll isReward pda)) (Query.inputs c ms sg ix pid (prefixIndex 7 hLen)) c) →
        ((coreDispatch .token2022).run c pid ms sg ix).accts =
        (h.model (vaultInputs isReward
          (Query.inputs c ms sg ix pid (prefixIndex 7 hLen))) 0 c.acctOrEmpty).commit ⟨pid, ms, sg⟩ c) := by
    simpa [resolvedSlotIdx_distinct_eq] using hStep
  obtain ⟨hOk, hErr, hRoll, hCom⟩ := hStep'
  refine ⟨hOk.trans hPred'.symm, hErr.trans (not_congr hPred').symm,
    fun hN => hRoll (mt hPred'.mpr hN), fun hP => ?_⟩
  simpa [coreDispatch, TokenFlavor.handler, ProgramDispatch.run, hXv] using hCom (hPred'.mp hP)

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

/-- Constructive `DslLiveness.LivenessStage` for Core Op 9 (`WithdrawInsurance`) via
    `ExitStepIff.toStage`. -/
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
          PayoutV1Pre (vaultInputs false x) v x.pid) ∧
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
    (fun c hS => by
      obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := hSetup c hS
      exact ⟨S, h1, h2, ⟨h3, h4⟩, h5, h6⟩)
    (fun c S c' hS hAc hEx => hPostRel c S c' hS hAc hEx)

end Percolator.Audit
