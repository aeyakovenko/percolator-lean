import Percolator.Audit.ExitStepChain
import Percolator.Audit.ExitStepReadback

/-!
# Percolator.Audit.ExitStepQueueChains

Cancel, then re-request (`percolator-lean#345`, `#351`), from the `ExitStepIff` instances:
Insurance Op 5 then Op 4. The re-request starts from any later state `c'` that keeps the records the cancel
wrote, under any signer list containing the owner, so slot and NAV may move in between. Its new exit cap is priced in `c'`. It is at least the old one when NAV has not fallen, and
strictly larger when NAV rose by enough.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt LeanSVM.Verify.DslLiveness
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-- `c'` holds the data and owner of account `k` that `c` holds. -/
def Keeps (k : Pubkey) (c c' : Chain) : Prop :=
  (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner

/-- Every signer may sign for the program. -/
abbrev Signers (isOffCurve : IsOffCurvePda) (allowed : Pubkey → Prop) (sg : List Pubkey) : Prop :=
  ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k

/-- From every state `c'`, signer list and instruction that are `Ready`, the single transaction
    `.tx metas sg ix` steps `c'` to a state satisfying `Q c' ix`. -/
def ThenFrom (step : Chain → LivenessEvent → Chain → Prop) (Sign : List Pubkey → Prop) (metas : List TxAccMeta)
    (Ready : Chain → List Pubkey → ByteArray → Prop) (Q : Chain → ByteArray → Chain → Prop) : Prop :=
  ∀ c' sg ix, Sign sg → Ready c' sg ix → ∃ c₂, step c' (.tx metas sg ix) c₂ ∧ Q c' ix c₂

/-- The transaction `.tx metas sg ix` steps `c` to a state `c₁` satisfying `F`, from which `ThenFrom` holds
    for the account list `metas'`. -/
def CancelThen (step : Chain → LivenessEvent → Chain → Prop) (Sign : List Pubkey → Prop) (c : Chain)
    (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (F : Chain → Prop) (metas' : List TxAccMeta)
    (Ready : Chain → Chain → List Pubkey → ByteArray → Prop) (Q : Chain → ByteArray → Chain → Prop) : Prop :=
  ∃ c₁, step c (.tx metas sg ix) c₁ ∧ F c₁ ∧ ThenFrom step Sign metas' (Ready c₁) Q

/-- Weaken the second transaction's postcondition, using what the first one wrote. -/
theorem CancelThen.of {step : Chain → LivenessEvent → Chain → Prop} {Sign : List Pubkey → Prop} {c : Chain}
    {metas metas' : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {F : Chain → Prop}
    {Ready : Chain → Chain → List Pubkey → ByteArray → Prop} {Q Q' : Chain → ByteArray → Chain → Prop}
    (h : CancelThen step Sign c metas sg ix F metas' Ready Q)
    (f : ∀ c₁, F c₁ → ∀ c' sg' ix', Ready c₁ c' sg' ix' → ∀ c₂, Q c' ix' c₂ → Q' c' ix' c₂) :
    CancelThen step Sign c metas sg ix F metas' Ready Q' :=
  let ⟨c₁, first, post, next⟩ := h
  ⟨c₁, first, post, fun c' sg' ix' hs r =>
    let ⟨c₂, second, q⟩ := next c' sg' ix' hs r
    ⟨c₂, second, f c₁ post c' sg' ix' r c₂ q⟩⟩

/-- A new cap is no smaller than the old one, and larger once NAV rose by a whole unit of payout. -/
abbrev CapGrows (shares total nav1 nav2 old new : Nat) : Prop :=
  old ≤ new ∧ (shares * nav1 + total ≤ shares * nav2 → old < new)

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

/-- What Insurance Op 5 needs at `c`. -/
structure InsCancelReady (pid receipt owner : Pubkey) (flags : QueueShape) (sg : List Pubkey) (ix : ByteArray)
    (c : Chain) : Prop where
  setup : PrefixWithDup 2 (fun _ => .distinct) c (cancelMetas receipt owner flags) sg ix pid
  funded : Funded c (cancelMetas receipt owner flags)
  auth : owner ∈ sg
  writable : flags.receipt = true
  tag : byteArrayRead ix 0 = 5
  nonempty : 0 < ix.size
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  mine : (recOf c receipt).owner = owner
  asked : (recOf c receipt).pending ≠ 0
  alone : flags.extra = []

/-- What Insurance Op 4 needs at `c`, a state keeping the receipt of `c₁`. -/
structure InsRequeueReady (pid pool receipt owner mkt : Pubkey) (q : QueueShape) (c₁ c : Chain)
    (sg : List Pubkey) (ix : ByteArray) : Prop where
  keeps : Keeps receipt c₁ c
  setup : PrefixWithDup 4 (fun _ => .distinct) c (requestMetas pool receipt owner mkt q) sg ix pid
  funded : Funded c (requestMetas pool receipt owner mkt q)
  auth : owner ∈ sg
  writable : q.receipt = true
  request : RequestReady c pid pool receipt owner mkt ix
  alone : q.extra = []

variable {c c₁ : Chain} {pid receipt owner pool mkt : Pubkey} {sg sg' : List Pubkey} {ix ix' : ByteArray}
  {q flags : QueueShape} {isOffCurve : IsOffCurvePda} {isProgPda allowed : Pubkey → Prop}

/-- The receipt on any chain holding Op 4's commit of an idle receipt. -/
theorem insRequeue_readback {c₂ : Chain} (N : InsRequeueReady pid pool receipt owner mkt q c₁ c sg ix)
    (idle : (recOf c receipt).pending = 0)
    (post : c₂.accts = (insReqEff (Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid
      (prefixIndex 4 N.setup.lenLe)) ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c).commit
      ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c) :
    recOf c₂ receipt = requested c pool mkt ix (recOf c receipt) := by
  have w : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true := by
    simp [requestMetas, metaIsWritable, N.writable]
  have bounds := N.setup.toStrict.bounds
  have words := request_words (q := q) bounds N.request N.auth idle w
  have en := (request_enabled (q := q) bounds N.request).mpr ⟨N.alone, w, N.auth, idle⟩
  have view := commit_view (K := requestContract c pid pool receipt owner mkt sg ix q) post N.funded en
    (fun k => by
      rw [words]
      exact words_lamports _ _ _ _) receipt
  rw [words] at view
  exact (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) view).trans
    (insReq_rec c.acctOrEmpty receipt (ixReq ix) c.slot (c.slot + (poolOf c pool).delay)
      (requested c pool mkt ix (recOf c receipt)).exitCap (Nat.le_of_eq N.request.recSize.symm))

/-- From any `nav1` the old cap was priced at, up to the NAV in `c'`, the cap of `c₂` grows. -/
def InsCapGrows (c c' c₂ : Chain) (receipt pool mkt : Pubkey) (ix : ByteArray) : Prop :=
  ∀ nav1, nav1 ≤ (requestCash c' pool mkt).toNat →
    (recOf c receipt).exitCap.toNat = (ixReq ix).toNat * nav1 / (poolOf c' pool).totalShares.toNat →
    CapGrows (ixReq ix).toNat (poolOf c' pool).totalShares.toNat nav1 (requestCash c' pool mkt).toNat
      (recOf c receipt).exitCap.toNat (recOf c₂ receipt).exitCap.toNat

theorem insCapGrows {c' c₂ : Chain} (R : RequestReady c' pid pool receipt owner mkt ix)
    (new : recOf c₂ receipt = requested c' pool mkt ix (recOf c' receipt)) :
    InsCapGrows c c' c₂ receipt pool mkt ix := fun nav1 hNav hOld => by
  have cap : (recOf c₂ receipt).exitCap.toNat =
      (ixReq ix).toNat * (requestCash c' pool mkt).toNat / (poolOf c' pool).totalShares.toNat := by
    rw [new]
    exact UInt64.toNat_ofNat_of_lt' R.capFit
  have g := requeue_cap_growth (shares := (ixReq ix).toNat) (total := (poolOf c' pool).totalShares.toNat) hNav
  rw [hOld, cap]
  exact ⟨g.1, g.2.2 (UInt64.lt_iff_toNat_lt.mp R.total)⟩

/-- **Insurance Op 4 from an idle receipt**: it queues the new shares at the cap priced now. -/
theorem insRequeue_stage (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (N : InsRequeueReady pid pool receipt owner mkt q c₁ c sg ix) (idle : (recOf c receipt).pending = 0) :
    ∃ c₂, exitChainStep pid insDispatch isOffCurve isProgPda allowed c
        (.tx (requestMetas pool receipt owner mkt q) sg ix) c₂ ∧
      recOf c₂ receipt = requested c pool mkt ix (recOf c receipt) := by
  have w : metaIsWritable (requestMetas pool receipt owner mkt q) receipt = true := by
    simp [requestMetas, metaIsWritable, N.writable]
  obtain ⟨_, eval⟩ := price (q := q) (sg := sg) N.setup.toStrict.bounds N.request N.auth idle w
  have en : InsRequestEnabled (Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid
      (prefixIndex 4 N.setup.lenLe)) ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c :=
    ⟨by simp [requestMetas, N.alone], _, eval⟩
  have tag : 0 < ix.size ∧ byteArrayRead ix 0 = 4 := ⟨Nat.lt_of_lt_of_le (by decide) N.request.len, N.request.tag⟩
  obtain ⟨c₂, step, post⟩ := exitStep_once (isProgPda := isProgPda) insRequest_exitStep hSign N.setup tag trivial en
  exact ⟨c₂, step, insRequeue_readback N idle post.1⟩

/-- **Insurance cancel, then re-request from any later state** that keeps the receipt the cancel wrote. -/
theorem insCancelRequeue_compose (hSign : ∀ k ∈ sg, allowed k ∧ ¬ isOffCurve k)
    (C : InsCancelReady pid receipt owner flags sg ix c) :
    CancelThen (exitChainStep pid insDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (cancelMetas receipt owner flags) sg ix
      (fun c₁ => recOf c₁ receipt = { recOf c receipt with
          pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (requestMetas pool receipt owner mkt q) (InsRequeueReady pid pool receipt owner mkt q)
      (fun c' ix' c₂ => recOf c₂ receipt = requested c' pool mkt ix' (recOf c' receipt)) := by
  have w : metaIsWritable (cancelMetas receipt owner flags) receipt = true := by
    simp [cancelMetas, metaIsWritable, C.writable]
  have funds : (c.acctOrEmpty receipt).lamports ≠ 0 :=
    C.funded ⟨0, by simp [cancelMetas]⟩ w
  have en : InsCancelEnabled (Query.inputs c (cancelMetas receipt owner flags) sg ix pid
      (prefixIndex 2 C.setup.lenLe)) ⟨pid, cancelMetas receipt owner flags, sg⟩ c :=
    ⟨by simp [cancelMetas, C.alone], w, decide_eq_true C.auth, C.recOwn, C.recSize, C.recMagic, funds, C.mine, C.asked⟩
  have enK := (cancel_enabled (q := flags) C.setup.toStrict.bounds C.nonempty).mpr
    ⟨C.alone, w, C.auth, C.recOwn, C.recSize, C.recMagic, C.mine, C.asked, funds⟩
  obtain ⟨c₁, step, post⟩ := exitStep_once (isProgPda := isProgPda) insCancel_exitStep hSign C.setup
    ⟨C.nonempty, C.tag⟩ trivial en
  have words := insCancel_eff (by exact C.nonempty) en
  have view := commit_view (K := cancelContract c pid receipt owner sg ix flags) post.1 C.funded enK
    (fun k => by
      rw [show cancelContract c pid receipt owner sg ix flags = _ from words]
      exact words_lamports _ _ _ _) receipt
  rw [show cancelContract c pid receipt owner sg ix flags = _ from words] at view
  have rec₁ : recOf c₁ receipt = { recOf c receipt with
      pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot } :=
    (congrArg (fun a : ChainAcct => InsReceipt.readBytes a.data) view).trans (insCancel_rec c receipt C.recSize)
  refine ⟨c₁, step, rec₁, fun c' sg' ix' hSign' N => insRequeue_stage hSign' N ?_⟩
  have kept : recOf c' receipt = recOf c₁ receipt := congrArg InsReceipt.readBytes N.keeps.1
  rw [kept, rec₁]

/-- **Insurance cap growth**: `nav1` is the NAV the old cap was priced at, `c'` prices the new one. -/
theorem ins_cancel_requeue_cap_growth (hSign : Signers isOffCurve allowed sg)
    (C : InsCancelReady pid receipt owner flags sg ix c) :
    CancelThen (exitChainStep pid insDispatch isOffCurve isProgPda allowed) (Signers isOffCurve allowed) c
      (cancelMetas receipt owner flags) sg ix
      (fun c₁ => recOf c₁ receipt = { recOf c receipt with
          pending := 0, unlock := 0, requestSlot := 0, exitCap := 0, startSlot := c.slot })
      (requestMetas pool receipt owner mkt q) (InsRequeueReady pid pool receipt owner mkt q)
      (fun c' ix' c₂ => InsCapGrows c c' c₂ receipt pool mkt ix') :=
  CancelThen.of (insCancelRequeue_compose hSign C) fun _ _ c' _ ix' N c₂ new =>
    insCapGrows N.request (new : recOf c₂ receipt = requested c' pool mkt ix' (recOf c' receipt))

end Insurance

variable {c : Chain} {pid vault receipt owner pfl perc : Pubkey} {sg : List Pubkey} {tail : List TxAccMeta}
  {ix : ByteArray}

variable {c₁ : Chain} {mkts : List TxAccMeta} {sg' : List Pubkey} {ix' : ByteArray} {isOffCurve : IsOffCurvePda}
  {isProgPda allowed : Pubkey → Prop}

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
