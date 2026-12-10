/-
  Percolator.Verify.TypedOracleAmmSpecs
  Handler specifications for the compiled `OracleAmmMatcher` entrypoints
  (`handleInitOracleAmm`, `dispatch`, `handleOracleAmmQuote` / `oracleAmmQuoteBody`).
  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero custom axioms.
-/
import Percolator.OracleAmmMatcher
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.LoopAuto

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher

namespace Percolator.Verify.TypedOracleAmmSpecs

/-! ### Pure readers and the fill cap -/

theorem pure_findAmmMarketSlotLoop (d mid idx count : UInt64) : PureM (findAmmMarketSlotLoop d mid idx count) := by
  induction hfuel : (count.toNat - idx.toNat) generalizing idx count with
  | zero =>
    unfold findAmmMarketSlotLoop
    split
    · next hlt => exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    · exact PureM.solanaPure MAX_LEGS
  | succ _ ih =>
    unfold findAmmMarketSlotLoop
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU64 d (AmmOff.allowedMarkets + idx * 8)) fun v =>
        PureM.cond (v == mid) (fun _ => PureM.solanaPure idx) fun _ => ih (idx + 1) count ?_
      rw [LoopAuto.idx_succ_toNat hlt]
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.solanaPure MAX_LEGS

theorem pure_findPflLegSlotLoop (fData mid idx : UInt64) : PureM (findPflLegSlotLoop fData mid idx) := by
  induction hfuel : (MAX_LEGS.toNat - idx.toNat) generalizing idx with
  | zero =>
    unfold findPflLegSlotLoop
    split
    · next hlt => exact absurd (UInt64.lt_iff_toNat_lt.mp hlt) (by omega)
    · exact PureM.solanaPure MAX_LEGS
  | succ _ ih =>
    unfold findPflLegSlotLoop
    split
    · next hlt =>
      refine PureM.bind (PureM.loadU8 (fData + PflOff.headerSize + idx * PflOff.legStride) LegOff.active) fun act =>
        PureM.bind (PureM.loadU64 (fData + PflOff.headerSize + idx * PflOff.legStride) LegOff.marketId) fun m =>
          PureM.cond ((act != 0) && (m == mid)) (fun _ => PureM.solanaPure idx) fun _ => ih (idx + 1) ?_
      rw [LoopAuto.idx_succ_toNat hlt]
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · exact PureM.solanaPure MAX_LEGS

/-- `fillQty` is `min(maxQty, maxFill)` and, on a reducing clip, `min` with `ammInv`. -/
theorem quotedFill_le_maxQty (maxQty maxFill ammInv : UInt64) (isReducing : Bool) :
    (let rawFill := if maxQty < maxFill then maxQty else maxFill
     if isReducing && rawFill > ammInv then ammInv else rawFill) ≤ maxQty := by
  dsimp only
  split <;> split <;>
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq] at * <;> omega

/-- The first two checks of `parseOracleFeed` pin the live feed key and owner. -/
theorem parseOracleFeed_pins_feed (feed : AccountView) (kPtr oPtr fPtr : Ptr) (ft : UInt8) (pin stale : Bool)
    (maxAge curSlot curTs price conf : UInt64) {s s' : SvmState}
    (h : parseOracleFeed feed kPtr oPtr fPtr ft pin stale maxAge curSlot curTs s = .ok (price, conf) s') :
    readPubkey s (AccountView.keyPtr feed) = readPubkey s kPtr ∧
    readPubkey s (AccountView.ownerPtr feed) = readPubkey s oPtr := by
  unfold parseOracleFeed at h
  obtain ⟨hk, h⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨ho, _⟩ := SvmPeel.bind_require_ok (SvmPeel.bind_pubkeyEq_ok h)
  exact ⟨of_decide_eq_true hk, of_decide_eq_true ho⟩

/-! ### Match: header writes and `fillQty ≤ maxQty` -/

private theorem bind_ite_join {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (k : α → SolanaM β) :
    (if c then t >>= k else e >>= k) = ((if c then t else e) >>= k) := by by_cases hc : c <;> simp [hc]

private def EndsWithHeader (d req maxQty : UInt64) (m : SolanaM Unit) : Prop :=
  ∀ s s', m s = .ok () s' → s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    s'.readU32 (d + AmmOff.status) = 0 ∧ s'.readU64 (d + AmmOff.seq) = req ∧
    s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty

private theorem header_bind {α : Type} {d req maxQty : UInt64} {m : SolanaM α} {f : α → SolanaM Unit}
    (hf : ∀ a, EndsWithHeader d req maxQty (f a)) : EndsWithHeader d req maxQty (m >>= f) := fun _ _ h =>
  let ⟨a, _, _, hf'⟩ := (bind_ok_iff ..).mp h
  hf a _ _ hf'

private theorem header_ite {d req maxQty : UInt64} {c : Prop} [Decidable c] {t e : SolanaM Unit}
    (ht : EndsWithHeader d req maxQty t) (he : EndsWithHeader d req maxQty e) :
    EndsWithHeader d req maxQty (if c then t else e) := fun s s' h =>
  if hc : c then ht s s' (by simpa [hc] using h) else he s s' (by simpa [hc] using h)

private theorem header_boolRec {c : Prop} [inst : Decidable c] {d req maxQty : UInt64}
    {t : c → SolanaM Unit} {e : ¬ c → SolanaM Unit}
    (ht : ∀ hc, EndsWithHeader d req maxQty (t hc)) (he : ∀ hnc, EndsWithHeader d req maxQty (e hnc)) :
    EndsWithHeader d req maxQty
      (Bool.rec (motive := fun b => b.Reflects c → SolanaM Unit) e t inst.decide inst.reflects_decide) :=
  fun s s' hRun => match inst with | isFalse h => he h s s' hRun | isTrue h => ht h s s' hRun

private theorem header_ite_join {α : Type} {d req maxQty : UInt64} {c : Prop} [Decidable c]
    {t e : SolanaM α} {k : α → SolanaM Unit} (hk : ∀ a, EndsWithHeader d req maxQty (k a)) :
    EndsWithHeader d req maxQty (if c then t >>= k else e >>= k) := header_ite (header_bind hk) (header_bind hk)

private theorem header_boolRec_join {α : Type} {c : Prop} [inst : Decidable c] {d req maxQty : UInt64}
    {t : c → SolanaM α} {e : ¬ c → SolanaM α} {k : α → SolanaM Unit}
    (hk : ∀ a, EndsWithHeader d req maxQty (k a)) :
    EndsWithHeader d req maxQty (Bool.rec (motive := fun b => b.Reflects c → SolanaM Unit)
      (fun h => e h >>= k) (fun h => t h >>= k) inst.decide inst.reflects_decide) :=
  header_boolRec (fun _ => header_bind hk) (fun _ => header_bind hk)

private theorem commit_header {d : Ptr} (hv : SpanValid d AmmOff.size) (execP fill req maxQty : UInt64)
    (hf : fill ≤ maxQty) :
    EndsWithHeader d req maxQty
      (storeU64 d AmmOff.quotesBase execP >>= fun _ => storeU64 d (AmmOff.quotesBase + 8) fill >>= fun _ =>
       storeU32 d AmmOff.magic MAGIC_MRET >>= fun _ => storeU32 d AmmOff.status 0 >>= fun _ =>
       storeU64 d AmmOff.seq req) := by
  intro s s' h
  svm_symexec h
  refine ⟨by svm_frame_close, by svm_frame_close, hs₅ ▸ SvmState.readU64_writeU64_same .., ?_⟩
  rw [show s'.readU64 (d + AmmOff.quotesBase + 8) = fill by
    rw [u64_add_assoc]
    svm_frame_close]
  exact hf

section
open Lean Meta Elab Tactic

private def joinId? (branch : Expr) : Option FVarId :=
  let p := match branch.cleanupAnnotations with | .lam _ _ b _ => b.cleanupAnnotations | e => e
  let fn := p.getAppFn
  if (fn.isConstOf ``Bind.bind || fn.isConstOf ``SolanaM.bind) && p.getAppArgs.size ≥ 2 then
    let k := p.getAppArgs.back!
    if k.hasLooseBVars then none else match k.cleanupAnnotations with
    | .fvar id => some id
    | .lam _ _ (.app f a) _ =>
      if a.cleanupAnnotations.isBVar && a.cleanupAnnotations.bvarIdx! == 0 && f.cleanupAnnotations.isFVar
      then some f.cleanupAnnotations.fvarId! else none
    | _ => none
  else none

private partial def proveHeader (fuel : Nat) (cache : IO.Ref (List (FVarId × Expr))) (g : MVarId) : MetaM Unit := do
  if fuel = 0 then throwError "proveHeader fuel exhausted"
  let go := proveHeader (fuel - 1) cache
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let (``EndsWithHeader, #[d, req, maxQty, raw]) := ty.getAppFnArgs | throwError "not EndsWithHeader"
    let m := raw.cleanupAnnotations
    let m ← if m.isHeadBetaTarget && !m.getAppFn.isFVar then whnf m else pure m
    let rebuild prog := mkAppN (mkConst ``EndsWithHeader) #[d, req, maxQty, prog]
    let passive (c : Meta.Config) := { c with beta := false, iota := false }
    let sameJoin a b := match joinId? a, joinId? b with | some x, some y => x == y | _, _ => false
    if m.getAppFn.isFVar && m.getAppNumArgs == 1 then
      let id := m.getAppFn.fvarId!
      if let some (.lam n ty body bi) := (← id.getDecl).value?.map Expr.cleanupAnnotations then
        let proof ← match (← cache.get).find? (·.1 == id) with
          | some (_, fp) => pure (mkApp fp m.appArg!)
          | none =>
            let fp ← withLocalDecl n bi ty fun x => do
              let sub ← mkFreshExprSyntheticOpaqueMVar (rebuild (body.instantiate1 x))
              go sub.mvarId!
              mkLambdaFVars #[x] (← instantiateMVars sub)
            cache.modify ((id, fp) :: ·)
            pure (mkApp fp m.appArg!)
        unless ← withConfig (fun c => { c with iota := false }) (isDefEq (← inferType proof) (← g.getType)) do
          throwError "jp defeq failed"
        g.assign proof
        return
    match m with
    | .lam _ _ b0 _ =>
      let b := b0.cleanupAnnotations
      if b.getAppFn.isConstOf ``SolanaM.bind.match_1 && b.getAppArgs.size ≥ 5 then
        let args := b.getAppArgs
        let ms := args[2]!
        let mExpr := (if ms.isApp && ms.appArg!.cleanupAnnotations.isBVar then ms.appFn! else ms).lowerLooseBVars 1 1
        let .lam _ _ (.lam _ _ (.app (.app f (.bvar 1)) (.bvar 0)) _) _ :=
          args[3]!.cleanupAnnotations | throwError "bind cont"
        let joined ← mkAppM ``Bind.bind #[mExpr, f.lowerLooseBVars 3 3]
        unless ← withConfig passive (isDefEq (Expr.lam `s (mkConst ``SvmState) b .default) joined) do
          throwError "bind reassoc failed"
        go (← withConfig passive (g.replaceTargetDefEq (rebuild joined)))
      else
        let .app f a := b | throwError "header lam body"
        let a := a.cleanupAnnotations
        unless a.isBVar && a.bvarIdx! == 0 && !f.hasLooseBVars do throwError "header lam app"
        go (← g.replaceTargetDefEq (rebuild f))
    | .letE n t v b _ =>
      let proof ← withLetDecl n t v fun fvar => do
        let sub ← mkFreshExprSyntheticOpaqueMVar (rebuild (b.instantiate1 fvar))
        go sub.mvarId!
        mkLetFVars #[fvar] (← instantiateMVars sub)
      g.assign proof
    | _ =>
      let fn := m.getAppFn
      let args := m.getAppArgs
      let introAll (gs : List MVarId) := gs.forM fun sg => do
        let (_, sg) ← sg.intro1
        go sg
      if fn.isConstOf ``ite && sameJoin (args[args.size - 2]!) (args[args.size - 1]!) then
        introAll (← withConfig passive <| g.apply (mkConst ``header_ite_join))
      else if fn.isConstOf ``ite then (← g.apply (mkConst ``header_ite)).forM go
      else if fn.isConstOf ``Bind.bind || fn.isConstOf ``SolanaM.bind then
        let mExpr := args[args.size - 2]!
        let isCommit := mExpr.getAppFn.isConstOf ``storeU64 &&
          match mExpr.getAppArgs with | #[] => false | mArgs => mArgs[mArgs.size - 2]!.getAppFn.isConstOf ``AmmOff.quotesBase
        if isCommit then
          for sg in (← withConfig passive <| g.apply (mkConst ``commit_header)) do
            sg.withContext do
              let sty ← instantiateMVars (← sg.getType)
              if sty.getAppFn.isConstOf ``SpanValid then
                let some hvDecl := (← getLCtx).findFromUserName? `hv | throwError "missing hv"
                sg.assign (mkFVar hvDecl.fvarId)
              else
                let sg ← sg.replaceTargetDefEq (← zetaReduce sty)
                unless (← withConfig passive <| sg.apply (mkConst ``quotedFill_le_maxQty)).isEmpty do
                  throwError "fill cap mismatch"
        else introAll (← g.apply (mkConst ``header_bind))
      else if fn.isConstOf ``Bool.rec && args.size ≥ 5 && args[1]!.isLambda && args[2]!.isLambda then
        introAll (← withConfig passive <| g.apply (mkConst
          (if sameJoin args[1]! args[2]! then ``header_boolRec_join else ``header_boolRec)))
      else if m.isHeadBetaTarget then go (← g.replaceTargetDefEq (rebuild m.headBeta))
      else throwError s!"header stuck at {fn}"

set_option hygiene false in
local elab "close_header" : tactic => do
  let g ← getMainGoal
  let g ← g.withContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "no h"
    let (``Eq, #[_, .app prog _, _]) := (← instantiateMVars hd.type).getAppFnArgs | throwError "not Eq"
    let specTy := mkAppN (mkConst ``EndsWithHeader)
      #[← Term.elabTerm (← `(d)) none, ← Term.elabTerm (← `(reqSeq)) none, ← Term.elabTerm (← `(maxQty)) none, prog]
    let spec ← mkFreshExprSyntheticOpaqueMVar specTy
    proveHeader 8000 (← IO.mkRef []) spec.mvarId!
    pure (← (← g.assert `hEnd specTy spec).intro1P).2
  replaceMainGoal [g]
  evalTactic (← `(tactic| exact ⟨_, _, _, _, _, _, _, _, _, hFeed, (parseOracleFeed_pins_feed (h := hFeed)).1,
    (parseOracleFeed_pins_feed (h := hFeed)).2, (hEnd _ _ h).1, (hEnd _ _ h).2.1, (hEnd _ _ h).2.2.1,
    (hEnd _ _ h).2.2.2⟩))

set_option hygiene false in
local macro "peelBind " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

private theorem quoteBody_header_and_fill (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8)
    {s s' : SvmState} (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () s') (hv : SpanValid d AmmOff.size) :
    ∃ (s0 s1 : SvmState) (ft : UInt8) (pin : Bool) (maxAge curSlot curTs price conf : UInt64),
      parseOracleFeed feedAcc (sPtr + AmmSlotOff.feedAccount) (sPtr + AmmSlotOff.feedOwner)
        (sPtr + AmmSlotOff.feedId) ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧
      readPubkey s0 (AccountView.keyPtr feedAcc) = readPubkey s0 (sPtr + AmmSlotOff.feedAccount) ∧
      readPubkey s0 (AccountView.ownerPtr feedAcc) = readPubkey s0 (sPtr + AmmSlotOff.feedOwner) ∧
      s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧
      s'.readU64 (d + AmmOff.seq) = reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty := by
  unfold oracleAmmQuoteBody at h
  peelBind h
  iterate 2
    rw [bind_ite_join] at h
    peelBind h
    dsimp (config := { zeta := false }) only at h
  iterate 8 peelBind h
  obtain ⟨_, _, hFeed, h⟩ := (bind_ok_iff ..).mp h
  peelBind h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  iterate 4 peelBind h
  rw [bind_ite_join] at h
  peelBind h
  dsimp (config := { zeta := false }) only at h
  iterate 4 peelBind h
  close_header

end

/-! ### Init, Quote, and Dispatch Specs -/

private theorem pure_ammPubkeyIsZero (p : Ptr) : PureM (ammPubkeyIsZero p) := by
  unfold ammPubkeyIsZero
  exact PureM.bind (PureM.loadU64 p 0) fun w0 => PureM.bind (PureM.loadU64 p 8) fun w1 =>
    PureM.bind (PureM.loadU64 p 16) fun w2 => PureM.bind (PureM.loadU64 p 24) fun w3 =>
      PureM.pure (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0)

private theorem pure_ammOptIxU64 (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (ammOptIxU64 ix minLen off) := by
  unfold ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

private theorem adapter_pda_pins_magic (adp : AccountView) (mData : Ptr) {s s' : SvmState}
    (h : verifyOracleAdapterPda adp mData s = .ok () s') :
    s.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold verifyOracleAdapterPda at h
  obtain ⟨_, s0, hD, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((rawLoadU64_ok_iff ..).mp hD).2.symm
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨mag, s1, hL, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hm, _⟩ := SvmPeel.bind_require_ok h
  exact (beq_iff_eq).mp hm ▸ (DoStep.do_loadU32_ok hL).1.symm

private theorem first_market_adapter_magic (d ixPtr percKey : Ptr) (cur : AccountView) (nMkts : UInt64)
    {s s' : SvmState} (hlt : (0 : UInt64) < nMkts)
    (h : initAmmMarketsLoop d ixPtr percKey cur 0 nMkts s = .ok () s') :
    ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
      verifyOracleAdapterPda adp mData sA = .ok () sB ∧
      sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold initAmmMarketsLoop at h
  simp only [hlt, ↓reduceDIte, beq_self_eq_true, ↓reduceIte] at h
  svm_symexec h
  obtain ⟨_, _, hadp, _⟩ := (bind_ok_iff ..).mp h
  exact ⟨_, _, _, _, hadp, adapter_pda_pins_magic _ _ hadp⟩

/-- Init requires the context signer (the authority), rejects a zero LP key (issue #30),
    requires an executable foreign `percProg`, accepts only the checked risk bounds, writes
    `MAGIC_MRET`, copies the LP and program keys, and checks the first market adapter. -/
theorem oracleAmm_init_pins_lpPfl_and_authorities {input : Ptr} {s s' : SvmState}
    (h : handleInitOracleAmm input s = .ok () s') :
    ∃ (ctx lpPflAcc percProg : AccountView) (progId : Ptr) (paused nMkts8 : UInt8)
      (baseSpread reduceSpread maxSkew impact confMult maxUtil : UInt64) (cross tox bas quad vol : UInt16),
      AccountView.isSigner ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s ∧
      (∃ b, pubkeyEq (AccountView.keyPtr percProg) progId s = .ok b s ∧ b = false) ∧
      (decide (paused ≤ 1) && decide (nMkts8.toUInt64 ≥ 1) && decide (nMkts8.toUInt64 ≤ MAX_LEGS)) = true ∧
      (decide (baseSpread ≥ 1) && decide (reduceSpread ≤ baseSpread) && decide (baseSpread ≤ BPS_DEN) &&
        decide (cross.toUInt64 ≤ baseSpread) && decide (maxSkew ≤ BPS_DEN) &&
        decide (maxSkew + cross.toUInt64 ≤ baseSpread + reduceSpread) && decide (impact ≤ BPS_DEN) &&
        decide (quad.toUInt64 ≤ BPS_DEN) && decide (tox.toUInt64 ≤ BPS_DEN) && decide (bas.toUInt64 ≤ 50000) &&
        decide (vol.toUInt64 ≤ 50000) && decide (confMult ≥ 10000) && decide (confMult ≤ 50000) &&
        decide (maxUtil ≥ 1) && decide (maxUtil ≤ 20000)) = true ∧
      ∃ (d : Ptr), d = AccountView.dataPtr ctx ∧
        (∃ (sMag : SvmState), sMag.readU32 (d + AmmOff.magic) = MAGIC_MRET) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.lpPfl) (AccountView.keyPtr lpPflAcc) s1 = .ok () s2) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg) s1 = .ok () s2) ∧
        ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState),
          verifyOracleAdapterPda adp mData sA = .ok () sB ∧
          sA.readU32 (AccountView.dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER := by
  unfold handleInitOracleAmm at h
  svm_symexec h
  obtain ⟨nz, sNz, hNz, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_ammPubkeyIsZero _) _ _ _ hNz).symm
  svm_symexec h
  obtain ⟨_, sOpt, hOpt, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_ammOptIxU64 _ _ _) _ _ _ hOpt).symm
  iterate 3 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, sMag, hMagic, h⟩ := (bind_ok_iff ..).mp h
  iterate 5 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, _, hCopyLp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hCopyPerc, h⟩ := (bind_ok_iff ..).mp h
  iterate 14 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  have hlt : (0 : UInt64) < (s.readU8 (ix.ptr + 2)).toUInt64 :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp hreq_10.1.2))
  refine ⟨ctx, lpPflAcc, percProg, progId, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by simp [AccountView.isSigner, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_2],
    ⟨nz, hNz, by simpa using hreq_7⟩,
    by simp [AccountView.isExecutable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_8],
    ⟨false, (pubkeyEq_ok_iff ..).mpr ⟨by simp [hreq_9], rfl⟩, rfl⟩,
    by simpa [Bool.and_eq_true] using hreq_10, by simpa [Bool.and_eq_true] using hreq_12,
    AccountView.dataPtr ctx, rfl, ⟨sMag, (storeU32_ok_iff ..).mp hMagic ▸ readU32_writeU32_same ..⟩,
    ⟨_, _, hCopyLp⟩, ⟨_, _, hCopyPerc⟩, first_market_adapter_magic _ _ _ _ _ hlt h⟩

/-- Quote checks context magic and the pinned LP key, then writes a matcher header whose
    `fillQty` is at most `maxQty`. The live feed key and owner are the quote-time adapter pin. -/
theorem oracleAmm_match_bounds_and_return_header {input : Ptr} {s s' : SvmState}
    (h : handleOracleAmmQuote input s = .ok () s') :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
      d = AccountView.dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧
      maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
      readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
      (SpanValid d AmmOff.size →
        s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧
        s'.readU64 (d + AmmOff.seq) = reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
        ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64) (ft : UInt8) (pin : Bool)
          (maxAge curSlot curTs price conf : UInt64),
          nAllowed = (s.readU8 (d + AmmOff.allowedCount)).toUInt64 ∧
          1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
          parseOracleFeed feedAcc (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedId) ft pin false maxAge curSlot
            curTs s0 = .ok (price, conf) s1 ∧
          readPubkey s0 (AccountView.keyPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
          readPubkey s0 (AccountView.ownerPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)) := by
  unfold handleOracleAmmQuote at h
  svm_symexec h
  obtain ⟨mSlot, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_findAmmMarketSlotLoop _ _ _ _) _ _ _ hLoop).symm
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, AccountView.dataPtr ctx,
    s.readU64 (ix.ptr + 24), s.readU64 (ix.ptr + 32 + 16), hparse, rfl, rfl, rfl, hreq_4, hreq_14, fun hv => ?_⟩
  obtain ⟨s0, s1, ft, pin, maxAge, curSlot, curTs, price, conf, hFP, hKey, hOwn, hm, hst, hq, hf⟩ :=
    quoteBody_header_and_fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hv
  exact ⟨hm, hst, hq, hf, s0, s1, mSlot, (s.readU8 (AccountView.dataPtr ctx + AmmOff.allowedCount)).toUInt64,
    ft, pin, maxAge, curSlot, curTs, price, conf, rfl, UInt64.le_iff_toNat_le.mp hreq_7.1, hreq_7.2, hreq_8,
    hFP, hKey, hOwn⟩

/-- `dispatch` succeeds only for init (`op = 0`), quote (`op = 2`), and the LP-owner exit ops
    `RequestAmmExit` / `CancelAmmExit` (`op = 3 / 4`). -/
theorem oracleAmm_config_requires_authority {input : Ptr} {s s' : SvmState}
    (h : OracleAmmMatcher.dispatch input s = .ok () s') :
    ∃ (op : UInt8), (op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 4) ∧
      (op = 0 → ∃ (ctx lpPflAcc : AccountView), AccountView.isSigner ctx s = .ok true s ∧
        ∃ nz, ammPubkeyIsZero (AccountView.keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      (op = 2 → ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
        Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
        s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (AccountView.keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size → s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
          s'.readU32 (d + AmmOff.status) = 0 ∧ s'.readU64 (d + AmmOff.seq) = reqSeq ∧
          s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec +split h
  · obtain ⟨ctx, lpPflAcc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSig, hNz, _, _, _, _, _⟩ :=
      oracleAmm_init_pins_lpPfl_and_authorities h
    exact ⟨0, Or.inl rfl, fun _ => ⟨ctx, lpPflAcc, hSig, hNz⟩, fun h2 => absurd h2 (by decide)⟩
  · obtain ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty, hP, _, hS, hM, hPre, hPin, hPost⟩ :=
      oracleAmm_match_bounds_and_return_header h
    exact ⟨2, Or.inr (Or.inl rfl), fun h0 => absurd h0 (by decide), fun _ =>
      ⟨ctx, feedAcc, lpPfl, ix, progId, d, reqSeq, maxQty, hP, hS, hM, hPre, hPin, fun hv =>
        let ⟨hm, hst, hq, hf, _⟩ := hPost hv
        ⟨hm, hst, hq, hf⟩⟩⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · cases h

end Percolator.Verify.TypedOracleAmmSpecs
