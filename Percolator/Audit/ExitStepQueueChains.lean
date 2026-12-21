import Percolator.Audit.ExitStepChain
import Percolator.Audit.ExitStepReadback

/-!
# Percolator.Audit.ExitStepQueueChains

Cancel then re-request in one slot (`percolator-lean#345`), composed from the `ExitStepIff` instances:
Insurance Op 5 → Op 4 and Vault Op 6 → Op 5. Both take `PrefixWithDup` setups. The exit cap of the new
request is at least the old one when NAV has not fallen, and strictly larger when it rose enough.
The Vault chain covers a flat portfolio from `PrefixWithDup` alone; open legs additionally need a
`LocalTxSetup` for the request, which Op 5's leg scan uses.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.HandlerCpiWriteback (words_apply_other)
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-- Floor-payout monotonicity under NAV growth, and strict growth once NAV rose by a whole unit of payout. -/
theorem requeue_cap_growth {shares total nav1 nav2 : Nat} (hle : nav1 ≤ nav2) :
    shares * nav1 / total ≤ shares * nav2 / total ∧
    (shares * nav1 / total < shares * nav2 / total ↔ shares * nav1 / total ≠ shares * nav2 / total) ∧
    (0 < total → shares * nav1 + total ≤ shares * nav2 → shares * nav1 / total < shares * nav2 / total) := by
  have mono := Nat.div_le_div_right (c := total) (Nat.mul_le_mul_left shares hle)
  refine ⟨mono, ⟨Nat.ne_of_lt, Nat.lt_of_le_of_ne mono⟩, fun ht hstep => ?_⟩
  have h1 : shares * nav1 / total + 1 = (shares * nav1 + total) / total := (Nat.add_div_right _ ht).symm
  have h2 := Nat.div_le_div_right (c := total) hstep
  omega

/-! ### 1. Insurance: Op 5 then Op 4 -/

section Insurance
open Percolator.InsuranceModule Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- **Insurance cancel then re-request**: the final receipt queues the new shares at the newly priced cap. -/
theorem insCancelRequeue_compose {pid receipt owner pool mkt : Pubkey} {c : Chain} {sg : List Pubkey}
    {ix ix₁ : ByteArray} {q flags : QueueShape} {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup 2 (fun _ => .distinct) c (cancelMetas receipt owner flags) sg ix₁ pid)
    (S₂ : PrefixWithDup 4 (fun _ => .distinct) c (requestMetas pool receipt owner mkt q) sg ix pid)
    (fc : Funded c (cancelMetas receipt owner flags)) (fr : Funded c (requestMetas pool receipt owner mkt q))
    (auth : owner ∈ sg) (tag₁ : byteArrayRead ix₁ 0 = 5) (nonempty : 0 < ix₁.size)
    (R : RequestReady c pid pool receipt owner mkt ix) (wc : flags.receipt = true) (wr : q.receipt = true) :
    LivenessStage (DslChainStep pid insDispatch.entrypoint insDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => recOf c₂ receipt = requested c pool mkt ix { recOf c receipt with
        pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (fun c₀ c₂ => ∃ c₁,
        c₁.accts = (cancelContract c₀ receipt owner).commit ⟨pid, cancelMetas receipt owner flags, sg⟩ c₀ ∧
        c₂.accts = (requestContract c₁ pid pool receipt owner mkt sg ix q).commit
          ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁) := by
  have w₁ : metaIsWritable (cancelMetas receipt owner flags) receipt = true := by
    simp [cancelMetas, metaIsWritable, wc]
  have w₂ : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true := by
    simp [requestMetas, metaIsWritable, wr]
  have en₁ : InsCancelEnabled (Query.inputs c (cancelMetas receipt owner flags) sg ix₁ pid
      (prefixIndex 2 S₁.lenLe)) c := ⟨w₁, decide_eq_true auth, R.recOwn, R.recSize, R.recMagic, R.mine⟩
  have enK := (cancel_enabled (pid := pid) (receipt := receipt) (owner := owner) (c := c) (sg := sg)
    (q := flags)).mpr ⟨w₁, auth, R.recOwn, R.recSize, R.recMagic, R.mine⟩
  have h := exitStep_compose (P := insDispatch) (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    insCancel_exitStep insRequest_exitStep hSign S₁ ⟨nonempty, tag₁⟩
    ⟨Nat.lt_of_lt_of_le (by decide) R.len, R.tag⟩ trivial en₁
    (Post := fun c₂ => recOf c₂ receipt = requested c pool mkt ix { recOf c receipt with
      pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot }) (fun c₁ h₁ hslot => by
      have view := commit_view (K := cancelContract c receipt owner) h₁ fc enK
        (fun k => words_lamports _ _ _ _)
      have keep : ∀ k, k ≠ receipt → c₁.acctOrEmpty k = c.acctOrEmpty k := fun k ne =>
        (view k).trans (words_apply_other _ _ _ _ ne)
      have size : ∀ k, (c₁.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := fun k =>
        view k ▸ (Contract.metadata _ _ k).2.2.2
      have own : (c₁.acctOrEmpty receipt).owner = pid :=
        (view receipt ▸ (Contract.metadata _ _ receipt).2.1).trans R.recOwn
      have rec₁ : recOf c₁ receipt = { recOf c receipt with
          pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } :=
        (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) (view receipt)).trans
          (insCancel_rec c receipt owner R.recSize)
      have nP : pool ≠ receipt := S₂.valid ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
      have nM : receipt ≠ mkt := S₂.valid ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
      have vP := keep pool nP
      have vM := keep mkt (Ne.symm nM)
      have eP : poolOf c₁ pool = poolOf c pool := congrArg (fun a : ChainAcct => InsPool.readBytes a.data) vP
      have eC : requestCash c₁ pool mkt = requestCash c pool mkt := by
        simp only [requestCash, matching, mktOf, eP, vM]
        rfl
      have R₁ : RequestReady c₁ pid pool receipt owner mkt ix := by
        constructor
        · exact R.tag
        · exact R.len
        · exact vP ▸ R.poolOwn
        · exact vP ▸ R.poolSize
        · exact eP ▸ R.poolMagic
        · exact eP ▸ R.market
        · exact eP ▸ R.delay
        · exact eP ▸ R.total
        · exact own
        · exact (size receipt).trans R.recSize
        · exact rec₁ ▸ R.recMagic
        · exact rec₁ ▸ R.bound
        · exact rec₁ ▸ R.mine
        · exact R.pos
        · exact rec₁ ▸ R.le
        · exact eC ▸ eP ▸ R.capFit
        · exact hslot ▸ eP ▸ R.slotFit
      let S₂' : PrefixWithDup 4 (fun _ => .distinct) c₁ (requestMetas pool receipt owner mkt q) sg ix pid :=
        ⟨bounds_of_sizes S₂.bounds size, S₂.lenLe, S₂.valid⟩
      have hIn := insReq_input c₁ pid ⟨pool, q.pool⟩ ⟨receipt, q.receipt⟩ ⟨owner, q.owner⟩ ⟨mkt, q.market⟩
        q.extra sg ix S₂'.lenLe
      have idle : (recOf c₁ receipt).pending = 0 := rec₁ ▸ rfl
      have hE := price (q := q) (sg := sg) S₂'.toStrict R₁ auth idle w₂
      have en₂ : InsRequestEnabled (Query.inputs c₁ (requestMetas pool receipt owner mkt q) sg ix pid
          (prefixIndex 4 S₂'.lenLe)) c₁ :=
        ⟨_, (congrArg (fun y => (requestAction (poolOf c₁ pool).kind).eval y c₁.slot) hIn).trans hE⟩
      refine ⟨S₂', trivial, en₂, fun c₂ h₂ _ => ?_⟩
      have model : (requestContract c₁ pid pool receipt owner mkt sg ix q) =
          Contract.words receipt (requestFields (requested c₁ pool mkt ix (recOf c₁ receipt))) := by
        simp only [requestContract, Query.Update.model, hE, Query.Update.contract]
        rfl
      have h₂' : c₂.accts = (Contract.words receipt (requestFields (requested c₁ pool mkt ix
          (recOf c₁ receipt)))).commit ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁ :=
        h₂.trans (model ▸ congrArg (fun y => ((requestAction (poolOf c₁ pool).kind).model y c₁.slot).commit
          ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁) hIn)
      have fr₁ : Funded c₁ (requestMetas pool receipt owner mkt q) := fun i h => by
        rw [view, show ∀ k, ((cancelContract c receipt owner).apply c.acctOrEmpty k).lamports =
          (c.acctOrEmpty k).lamports from fun k => words_lamports _ _ _ _]
        exact fr i h
      have enK₂ := model ▸ (request_enabled (q := q) S₂'.toStrict R₁).mpr ⟨w₂, auth, idle⟩
      have view₂ := commit_view h₂' fr₁ enK₂ (fun k => words_lamports _ _ _ _) receipt
      have rec₂ := insReq_rec c₁.acctOrEmpty receipt (ixReq ix) c₁.slot
        (c₁.slot + (poolOf c₁ pool).delay) (requested c₁ pool mkt ix (recOf c₁ receipt)).exitCap
        (Nat.le_of_eq ((size receipt).trans R.recSize).symm)
      refine (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) view₂).trans (rec₂.trans ?_)
      change requested c₁ pool mkt ix (recOf c₁ receipt) = _
      simp only [requested, eC, eP, hslot, rec₁])
  refine h.conseq (fun _ e => e) (fun _ _ _ hp _ => hp) fun c₀ _ e _ ⟨c₁, r₁, S, r₂⟩ => ?_
  subst e
  have hIn := insReq_input c₁ pid ⟨pool, q.pool⟩ ⟨receipt, q.receipt⟩ ⟨owner, q.owner⟩ ⟨mkt, q.market⟩
    q.extra sg ix S.lenLe
  exact ⟨c₁, r₁, r₂.trans (congrArg (fun y => ((requestAction (poolOf c₁ pool).kind).model y c₁.slot).commit
    ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c₁) hIn)⟩

/-- **Insurance cap growth**: `nav1` is the NAV the old cap was priced at. -/
theorem ins_cancel_requeue_cap_growth {pid receipt owner pool mkt : Pubkey} {c : Chain} {sg : List Pubkey}
    {ix ix₁ : ByteArray} {q flags : QueueShape} {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}
    (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup 2 (fun _ => .distinct) c (cancelMetas receipt owner flags) sg ix₁ pid)
    (S₂ : PrefixWithDup 4 (fun _ => .distinct) c (requestMetas pool receipt owner mkt q) sg ix pid)
    (fc : Funded c (cancelMetas receipt owner flags)) (fr : Funded c (requestMetas pool receipt owner mkt q))
    (auth : owner ∈ sg) (tag₁ : byteArrayRead ix₁ 0 = 5) (nonempty : 0 < ix₁.size)
    (R : RequestReady c pid pool receipt owner mkt ix) (wc : flags.receipt = true) (wr : q.receipt = true)
    {nav1 : Nat} (hOld : (recOf c receipt).exitCap.toNat =
      (ixReq ix).toNat * nav1 / (poolOf c pool).totalShares.toNat)
    (hNav : nav1 ≤ (requestCash c pool mkt).toNat) :
    LivenessStage (DslChainStep pid insDispatch.entrypoint insDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => (recOf c receipt).exitCap.toNat ≤ (recOf c₂ receipt).exitCap.toNat ∧
        ((ixReq ix).toNat * nav1 + (poolOf c pool).totalShares.toNat ≤
            (ixReq ix).toNat * (requestCash c pool mkt).toNat →
          (recOf c receipt).exitCap.toNat < (recOf c₂ receipt).exitCap.toNat))
      (fun _ _ => True) := by
  refine (insCancelRequeue_compose hSign S₁ S₂ fc fr auth tag₁ nonempty R wc wr).conseq (fun _ e => e)
    (fun _ c₂ _ post _ => ?_) (fun _ _ _ _ _ => trivial)
  have cap : (recOf c₂ receipt).exitCap.toNat =
      (ixReq ix).toNat * (requestCash c pool mkt).toNat / (poolOf c pool).totalShares.toNat := by
    rw [post]
    exact UInt64.toNat_ofNat_of_lt' R.capFit
  have g := requeue_cap_growth (shares := (ixReq ix).toNat) (total := (poolOf c pool).totalShares.toNat) hNav
  rw [hOld, cap]
  exact ⟨g.1, g.2.2 (UInt64.lt_iff_toNat_lt.mp R.total)⟩

end Insurance

/-! ### 2. Vault: Op 6 then Op 5 -/

section Vault
open Percolator.PercolatorVault Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify Percolator.Vault.Proofs
open Percolator.Core.Kernels

variable {c : Chain} {pid vault receipt owner pfl perc : Pubkey} {tail : List TxAccMeta} {ix : ByteArray}

/-- The vault's `totalPendingShares` after the writes of an exit-queue transaction. -/
theorem pvTotal_rec (db : AccountDb) (v r : Pubkey) (total : UInt64) (fs : Contract.Words) (ne : v ≠ r)
    (size : 304 ≤ (db v).data.size) :
    PvVault.readBytes ((Contract.seq (.words v [(296, total)]) (.words r fs)).apply db v).data =
      { PvVault.readBytes (db v).data with totalPending := total } := by
  have e : (Contract.seq (.words v [(296, total)]) (.words r fs)).apply db v =
      { db v with data := patch (db v).data 296 (u64ToLeBytes total) } :=
    (words_apply_other _ _ _ _ ne).trans (by simp [Contract.words, Contract.apply])
  rw [e]
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [PvVault.readBytes, PvVault.magicOff,
    PvVault.percProgOff, PvVault.portfolioOff, PvVault.totalSharesOff, PvVault.delayOff, PvVault.totalPendingOff,
    PromiseInsBufDelayedExitFwd.patch_pk_disjoint, PromiseInsBufDelayedExitFwd.patch_u32_disjoint,
    HandlerCpiWriteback.byteArrayReadU64_patch_disjoint, Contract.byteArrayReadU64_patch_u64]

/-- The receipt after the writes of `RequestWithdrawVault`. -/
theorem pvRequest_rec (db : AccountDb) (v r : Pubkey) (total cum slot req unlock cap : UInt64) (ne : r ≠ v)
    (size : 152 ≤ (db r).data.size) :
    PvRec.readBytes ((Contract.seq (.words v [(296, total)]) (.words r
      [(136, cum), (144, slot), (88, req), (112, slot), (96, unlock), (120, cap)])).apply db r).data =
      { PvRec.readBytes (db r).data with
        cum := cum, lastAccrual := slot, pending := req, requestSlot := slot, unlock := unlock,
        exitCap := cap } := by
  simp (disch := first
    | omega
    | (simp [patch_size]
       omega)) [PvRec.readBytes, Contract.words, Contract.apply, ne,
    PvRec.magicOff, PvRec.vaultOff, PvRec.ownerOff, PvRec.sharesOff, PvRec.lastDepositOff, PvRec.pendingOff,
    PvRec.unlockOff, PvRec.startSlotOff, PvRec.requestSlotOff, PvRec.exitCapOff, PvRec.minSharesOff,
    PvRec.cumOff, PvRec.lastAccrualOff, PromiseInsBufDelayedExitFwd.patch_pk_disjoint,
    PromiseInsBufDelayedExitFwd.patch_u32_disjoint, HandlerCpiWriteback.byteArrayReadU64_patch_disjoint,
    Contract.byteArrayReadU64_patch_u64]

/-- Op 6's query on a bound receipt. -/
theorem pvCancel_eval (R : Bound pid vault receipt owner c) (ne : vault ≠ receipt) (packet : 0 < ix.size)
    (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (h3 : 3 ≤ (exitMetas vault receipt owner false tail).length) :
    cancelAction.eval (reIdx pvCanPos (Query.inputs c (exitMetas vault receipt owner false tail) [owner] ix pid
      (prefixIndex 3 h3))) c.slot =
      .ok ([(296, (vaultOf c vault).totalPending - (recOf c receipt).pending)],
        [(136, (cancelled (recOf c receipt) c.slot).cum), (144, c.slot), (88, 0), (112, 0), (96, 0), (120, 0),
          (104, c.slot)]) := by
  refine (Query.Update2.eval_ok ..).mpr ⟨packet,
    ⟨(recOf c receipt).pending, (vaultOf c vault).totalPending, (recOf c receipt).shares,
      (recOf c receipt).lastAccrual, (recOf c receipt).cum⟩, ?_,
    ⟨(vaultOf c vault).totalPending - (recOf c receipt).pending, (cancelled (recOf c receipt) c.slot).cum⟩,
    ?_, rfl, rfl⟩
  · svm_query_ok [cancelAction, cancelQuery]
    exact ⟨by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, ne],
      by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, metaIsWritable],
      by simp [Query.inputs, reIdx, pvCanPos, prefixIndex, exitMetas, metaIsWritable],
      decide_eq_true (List.mem_singleton_self _),
      ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
      decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
      decide_eq_true R.rVault, decide_eq_true R.rMine, rfl⟩
  · simp only [cancelAction, cancelCompute, Query.Scalar.bind, Query.Scalar.sub,
      Pure.pure, Query.Scalar.pure, Bind.bind, Except.bind, pend, ↓reduceIte]
    rfl

/-- Op 5's query on a bound receipt and pinned portfolio with a fresh request. -/
theorem pvRequest_eval {mkts : List TxAccMeta} (R : Bound pid vault receipt owner c)
    (N : Pinned vault pfl perc c) (ne : vault ≠ receipt) (len : 9 ≤ ix.size) (pos : 0 < ixReq ix)
    (le : ixReq ix ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix) (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64)
    (h5 : 5 ≤ (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)).length) :
    requestAction.eval (reIdx pvReqPos (Query.inputs c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix pid
      (prefixIndex 5 h5))) c.slot =
      .ok ([(296, (vaultOf c vault).totalPending + ixReq ix)],
        [(136, (requested c vault pfl ix (recOf c receipt)).cum), (144, c.slot), (88, ixReq ix), (112, c.slot),
          (96, c.slot + (vaultOf c vault).delay), (120, (requested c vault pfl ix (recOf c receipt)).exitCap)]) := by
  let res := requested c vault pfl ix (recOf c receipt)
  have hEqCap : (if equity (pflOf c pfl) == 0 then
      (Pure.pure (f := Query.Scalar) 0) else
      Query.Scalar.mulDiv (ixReq ix) (equity (pflOf c pfl)) (vaultOf c vault).totalShares).eval =
      .ok res.exitCap := by
    by_cases hz : equity (pflOf c pfl) = 0
    · simp [hz, res, requested, floorMulDiv]
      rfl
    · have hne : (vaultOf c vault).totalShares ≠ 0 := fun h =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos)
          (h ▸ UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))
      have hq : (ixReq ix).toNat * (equity (pflOf c pfl)).toNat /
          (vaultOf c vault).totalShares.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _
          (UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)))) (UInt64.toNat_lt _)
      simp only [beq_iff_eq, hz, ↓reduceIte, Query.Scalar.mulDiv, hne, hq, ne_eq, not_false_eq_true,
        and_self, res, requested, floorMulDiv]
  refine (Query.Update2.eval_ok ..).mpr ⟨len,
    ⟨ixReq ix, (recOf c receipt).shares, (vaultOf c vault).totalShares, (vaultOf c vault).delay,
      (vaultOf c vault).totalPending, (recOf c receipt).lastAccrual, (recOf c receipt).cum,
      (pflOf c pfl).capital, (pflOf c pfl).totalLockedMm⟩, ?_,
    ⟨c.slot + (vaultOf c vault).delay, res.exitCap, (vaultOf c vault).totalPending + ixReq ix, res.cum⟩, ?_,
    rfl, rfl⟩
  · svm_query_ok [requestAction, requestQuery]
    refine ⟨by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, ne],
      by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, metaIsWritable],
      by simp [Query.inputs, reIdx, pvReqPos, prefixIndex, exitMetas, metaIsWritable],
      decide_eq_true (List.mem_singleton_self _),
      ⟨decide_eq_true R.vOwner, congrArg UInt64.ofNat R.vSize, R.vMagic⟩,
      decide_eq_true N.percKey.symm, decide_eq_true R.rOwner, congrArg UInt64.ofNat R.rSize, R.rMagic,
      decide_eq_true R.rVault, decide_eq_true R.rMine, ?_, idle,
      decide_eq_true N.pflKey.symm, decide_eq_true N.owner, congrArg UInt64.ofNat N.size, N.magic, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨pos, le⟩, tot⟩, dead⟩
  · simp only [requestAction, requestCompute, requestComputeSpec, Query.Scalar.eval_ok_bind,
      Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure, Query.Scalar.add, due, N.fits, fitPend,
      ↓reduceIte, Except.ok.injEq]
    refine ⟨c.slot + (vaultOf c vault).delay, rfl, equity (pflOf c pfl), rfl, res.exitCap, ?_,
      (vaultOf c vault).totalPending + ixReq ix, rfl, ?_⟩
    · by_cases hz : equity (pflOf c pfl) = 0
      · exact Or.inl ⟨beq_iff_eq.mpr hz, by simp [hz, res, requested, floorMulDiv]⟩
      · exact Or.inr ⟨beq_eq_false_iff_ne.mpr hz, by simpa [hz] using hEqCap⟩
    · have hAct : (if (recOf c receipt).shares ≥ (recOf c receipt).pending then
          (recOf c receipt).shares - (recOf c receipt).pending else 0) = (recOf c receipt).shares := by
        simp [idle]
      simp only [res, requested, accrued, hAct]

/-- **Vault cancel then re-request**: the final receipt and vault record the new request at its new cap.
    `cover` is a flat portfolio, or the `LocalTxSetup` Op 5's leg scan uses when legs are open. -/
theorem pvCancelRequeue_compose {mkts : List TxAccMeta} {ix₂ : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ [owner], allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup 3 (fun _ => .distinct) c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : PrefixWithDup 5 (fun _ => .distinct) c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (R : Bound pid vault receipt owner c) (fc : Funded c (exitMetas vault receipt owner false []))
    (fr : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)))
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (cover : PvIdle (c.acctOrEmpty pfl) ∨
      LocalTxSetup c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (tag₁ : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    LivenessStage (DslChainStep pid pvDispatch.entrypoint pvDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => recOf c₂ receipt = requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
        vaultOf c₂ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ })
      (fun c₀ c₂ => ∃ c₁ h3 h5,
        c₁.accts = (cancelAction.model (reIdx pvCanPos (Query.inputs c₀ (exitMetas vault receipt owner false [])
          [owner] ix pid (prefixIndex 3 h3))) c₀.slot).commit
          ⟨pid, exitMetas vault receipt owner false [], [owner]⟩ c₀ ∧
        c₂.accts = (requestAction.model (reIdx pvReqPos (Query.inputs c₁
          (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid
          (prefixIndex 5 h5))) c₁.slot).commit
          ⟨pid, exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), [owner]⟩ c₁) := by
  have ne : vault ≠ receipt := S₂.valid ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have nv : vault ≠ pfl := S₂.valid ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have nr : receipt ≠ pfl := S₂.valid ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have rsz : 152 ≤ (c.acctOrEmpty receipt).data.size := Nat.le_of_eq R.rSize.symm
  have vsz : 304 ≤ (c.acctOrEmpty vault).data.size := Nat.le_of_eq R.vSize.symm
  have hE₁ := pvCancel_eval (tail := []) (ix := ix) R ne packet pend S₁.lenLe
  let K₁ : Contract := .seq (.words vault [(296, (vaultOf c vault).totalPending - (recOf c receipt).pending)])
    (.words receipt [(136, (cancelled (recOf c receipt) c.slot).cum), (144, c.slot), (88, 0), (112, 0), (96, 0),
      (120, 0), (104, c.slot)])
  have model₁ : cancelAction.model (reIdx pvCanPos (Query.inputs c (exitMetas vault receipt owner false [])
      [owner] ix pid (prefixIndex 3 S₁.lenLe))) c.slot = K₁ := by
    simp only [Query.Update2.model, hE₁, Query.Update2.contract]
    rfl
  have enK₁ : K₁.Enabled (fun _ _ => False) ⟨pid, exitMetas vault receipt owner false [], [owner]⟩
      c.acctOrEmpty :=
    model₁ ▸ (cancelAction.enabled cancelWithdrawVault_safe
      (fun i => prefixIndex 3 S₁.lenLe (pvCanPos i)) c.slot).mpr ⟨_, hE₁⟩
  have lam₁ : ∀ k, (K₁.apply c.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports := fun k =>
    (words_lamports _ _ _ _).trans (words_lamports _ _ _ _)
  have h := exitStep_compose (P := pvDispatch) (isOffCurve := isOffCurve) (isProgPda := isProgPda)
    pvCancel_exitStep pvRequest_exitStep hSign S₁ ⟨packet, tag₁⟩ ⟨Nat.lt_of_lt_of_le (by decide) len, tag₂⟩
    trivial ⟨_, hE₁⟩
    (Post := fun c₂ => recOf c₂ receipt = requested c vault pfl ix₂ (cancelled (recOf c receipt) c.slot) ∧
      vaultOf c₂ vault = { vaultOf c vault with
        totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂ })
    (fun c₁ h₁ hslot => by
      have h₁' := h₁.trans (model₁ ▸ rfl : _ = K₁.commit ⟨pid, exitMetas vault receipt owner false [], [owner]⟩ c)
      have view := commit_view h₁' fc enK₁ lam₁
      have size : ∀ k, (c₁.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := fun k =>
        view k ▸ (Contract.metadata _ _ k).2.2.2
      have own : ∀ k, (c₁.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := fun k =>
        view k ▸ (Contract.metadata _ _ k).2.1
      have keep : ∀ k ∉ [vault, receipt], c₁.acctOrEmpty k = c.acctOrEmpty k := fun k hk => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        exact (view k).trans ((words_apply_other _ _ _ _ hk.2).trans (words_apply_other _ _ _ _ hk.1))
      have rec₁ : recOf c₁ receipt = cancelled (recOf c receipt) c.slot :=
        (congrArg (fun a : ChainAcct => PvRec.readBytes a.data) (view receipt)).trans
          (pvQueue_rec c.acctOrEmpty vault receipt _ _ c.slot (Ne.symm ne) rsz)
      have vlt : vaultOf c₁ vault = { vaultOf c vault with
          totalPending := (vaultOf c vault).totalPending - (recOf c receipt).pending } :=
        (congrArg (fun a : ChainAcct => PvVault.readBytes a.data) (view vault)).trans
          (pvTotal_rec c.acctOrEmpty vault receipt _ _ ne vsz)
      have hp := keep pfl (by simp [Ne.symm nv, Ne.symm nr])
      have hP : pflOf c₁ pfl = pflOf c pfl := congrArg (fun a : ChainAcct => PortfolioHeader.readBytes a.data) hp
      have R₁ : Bound pid vault receipt owner c₁ :=
        ⟨(own vault).trans R.vOwner, (size vault).trans R.vSize, vlt ▸ R.vMagic, (own receipt).trans R.rOwner,
          (size receipt).trans R.rSize, rec₁ ▸ R.rMagic, rec₁ ▸ R.rVault, rec₁ ▸ R.rMine⟩
      have N₁ : Pinned vault pfl perc c₁ :=
        ⟨vlt ▸ N.percKey, vlt ▸ N.pflKey, hp ▸ N.owner, hp ▸ N.size, hP ▸ N.magic, hP ▸ N.fits⟩
      let S₂' : PrefixWithDup 5 (fun _ => .distinct) c₁
          (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid :=
        ⟨bounds_of_sizes S₂.bounds size, S₂.lenLe, S₂.valid⟩
      have hE₂ := pvRequest_eval (mkts := mkts) (ix := ix₂) R₁ N₁ ne len pos (rec₁ ▸ le) (rec₁ ▸ vlt ▸ tot)
        (vlt ▸ dead) (rec₁ ▸ rfl) (hslot ▸ vlt ▸ due) (vlt ▸ fitPend) S₂'.lenLe
      have pre₂ : PvRequestPre (Query.inputs c₁ (exitMetas vault receipt owner false
          (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid (prefixIndex 5 S₂'.lenLe))
          ⟨pid, exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), [owner]⟩ c₁ := by
        rcases cover with idle | L
        · exact PvRequestPre.of_idle (hp ▸ idle :)
        · have L' : LocalTxSetup c₁ (exitMetas vault receipt owner false
              (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid :=
            ⟨fun m hm => size m.key ▸ L.sizes m hm, L.count, L.packet, L.keys⟩
          exact ⟨pnl, F.after_cancel L' S₂.lenLe hslot keep, (hP ▸ navFit :), .inl L'⟩
      refine ⟨S₂', pre₂, ⟨_, hE₂⟩, fun c₂ h₂ _ => ?_⟩
      let K₂ : Contract := .seq (.words vault [(296, (vaultOf c₁ vault).totalPending + ixReq ix₂)])
        (.words receipt [(136, (requested c₁ vault pfl ix₂ (recOf c₁ receipt)).cum), (144, c₁.slot),
          (88, ixReq ix₂), (112, c₁.slot), (96, c₁.slot + (vaultOf c₁ vault).delay),
          (120, (requested c₁ vault pfl ix₂ (recOf c₁ receipt)).exitCap)])
      have model₂ : requestAction.model (reIdx pvReqPos (Query.inputs c₁ (exitMetas vault receipt owner false
          (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid (prefixIndex 5 S₂'.lenLe))) c₁.slot = K₂ := by
        simp only [Query.Update2.model, hE₂, Query.Update2.contract]
        rfl
      have h₂' := h₂.trans (model₂ ▸ rfl : _ = K₂.commit ⟨pid, exitMetas vault receipt owner false
        (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), [owner]⟩ c₁)
      have fr₁ : Funded c₁ (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) :=
        fun i hw => by
          rw [view, lam₁]
          exact fr i hw
      have enK₂ : K₂.Enabled (fun _ _ => False) ⟨pid, exitMetas vault receipt owner false
          (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts), [owner]⟩ c₁.acctOrEmpty :=
        model₂ ▸ (requestAction.enabled requestWithdrawVault_safe
          (fun i => prefixIndex 5 S₂'.lenLe (pvReqPos i)) c₁.slot).mpr ⟨_, hE₂⟩
      have view₂ := commit_view h₂' fr₁ enK₂ (fun k => (words_lamports _ _ _ _).trans (words_lamports _ _ _ _))
      refine ⟨?_, ?_⟩
      · refine (congrArg (fun a : ChainAcct => PvRec.readBytes a.data) (view₂ receipt)).trans
          ((pvRequest_rec c₁.acctOrEmpty vault receipt _ _ c₁.slot _ _ _ (Ne.symm ne)
            (size receipt ▸ rsz)).trans ?_)
        change requested c₁ vault pfl ix₂ (recOf c₁ receipt) = _
        simp only [requested, rec₁, vlt, hP, hslot]
      · refine (congrArg (fun a : ChainAcct => PvVault.readBytes a.data) (view₂ vault)).trans
          ((pvTotal_rec c₁.acctOrEmpty vault receipt _ _ ne (size vault ▸ vsz)).trans ?_)
        change { vaultOf c₁ vault with totalPending := (vaultOf c₁ vault).totalPending + ixReq ix₂ } = _
        rw [vlt])
  refine h.conseq (fun _ e => e) (fun _ _ _ hp _ => hp) fun _ _ e _ ⟨c₁, r₁, S, r₂⟩ => ?_
  subst e
  exact ⟨c₁, S₁.lenLe, S.lenLe, r₁, r₂⟩

/-- **Vault cancel then re-request succeeds** and `totalPendingShares` swaps the old request for the new one. -/
theorem vault_cancel_request_exists {mkts : List TxAccMeta} {ix₂ : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ [owner], allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup 3 (fun _ => .distinct) c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : PrefixWithDup 5 (fun _ => .distinct) c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (R : Bound pid vault receipt owner c) (fc : Funded c (exitMetas vault receipt owner false []))
    (fr : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)))
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (cover : PvIdle (c.acctOrEmpty pfl) ∨
      LocalTxSetup c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (tag₁ : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64) :
    LivenessStage (DslChainStep pid pvDispatch.entrypoint pvDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => (vaultOf c₂ vault).totalPending =
        (vaultOf c vault).totalPending - (recOf c receipt).pending + ixReq ix₂) (fun _ _ => True) :=
  (pvCancelRequeue_compose hSign S₁ S₂ R fc fr N F navFit cover tag₁ packet pend tag₂ len pos le tot dead due
    fitPend).conseq (fun _ e => e) (fun _ _ _ post _ => congrArg PvVault.totalPending post.2) (fun _ _ _ _ _ => trivial)

/-- **Vault cap growth**: `nav1` is the equity the old cap was priced at. -/
theorem vault_cancel_requeue_cap_growth {mkts : List TxAccMeta} {ix₂ : ByteArray} {isOffCurve : IsOffCurvePda}
    {isProgPda allowed : Pubkey → Prop} (hSign : ∀ k ∈ [owner], allowed k ∧ ¬ isOffCurve k)
    (S₁ : PrefixWithDup 3 (fun _ => .distinct) c (exitMetas vault receipt owner false []) [owner] ix pid)
    (S₂ : PrefixWithDup 5 (fun _ => .distinct) c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (R : Bound pid vault receipt owner c) (fc : Funded c (exitMetas vault receipt owner false []))
    (fr : Funded c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)))
    (N : Pinned vault pfl perc c) {pnl : UInt64}
    (F : PortfolioReady c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts))
      pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (cover : PvIdle (c.acctOrEmpty pfl) ∨
      LocalTxSetup c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) [owner] ix₂ pid)
    (tag₁ : byteArrayRead ix 0 = 6) (packet : 0 < ix.size)
    (pend : (recOf c receipt).pending ≤ (vaultOf c vault).totalPending)
    (tag₂ : byteArrayRead ix₂ 0 = 5) (len : 9 ≤ ix₂.size) (pos : 0 < ixReq ix₂)
    (le : ixReq ix₂ ≤ (recOf c receipt).shares) (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix₂)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : ((vaultOf c vault).totalPending - (recOf c receipt).pending).toNat + (ixReq ix₂).toNat < 2 ^ 64)
    {nav1 : Nat} (hOld : (recOf c receipt).exitCap.toNat =
      (ixReq ix₂).toNat * nav1 / (vaultOf c vault).totalShares.toNat)
    (hNav : nav1 ≤ (equity (pflOf c pfl)).toNat) :
    LivenessStage (DslChainStep pid pvDispatch.entrypoint pvDispatch.cpiHandler isOffCurve isProgPda allowed) (· = c)
      (fun c₂ => (recOf c receipt).exitCap.toNat ≤ (recOf c₂ receipt).exitCap.toNat ∧
        ((ixReq ix₂).toNat * nav1 + (vaultOf c vault).totalShares.toNat ≤
            (ixReq ix₂).toNat * (equity (pflOf c pfl)).toNat →
          (recOf c receipt).exitCap.toNat < (recOf c₂ receipt).exitCap.toNat))
      (fun _ _ => True) := by
  refine (pvCancelRequeue_compose hSign S₁ S₂ R fc fr N F navFit cover tag₁ packet pend tag₂ len pos le tot dead
    due fitPend).conseq (fun _ e => e) (fun _ c₂ _ post _ => ?_) (fun _ _ _ _ _ => trivial)
  have leTot := UInt64.le_iff_toNat_le.mp (UInt64.le_trans le tot)
  have ht : 0 < (vaultOf c vault).totalShares.toNat := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) leTot
  have cap : (recOf c₂ receipt).exitCap.toNat =
      (ixReq ix₂).toNat * (equity (pflOf c pfl)).toNat / (vaultOf c vault).totalShares.toNat := by
    rw [post.1]
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ leTot))
      (UInt64.toNat_lt _))
  have g := requeue_cap_growth (shares := (ixReq ix₂).toNat)
    (total := (vaultOf c vault).totalShares.toNat) hNav
  rw [hOld, cap]
  exact ⟨g.1, g.2.2 ht⟩

end Vault

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
