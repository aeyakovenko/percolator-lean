import Percolator.OracleAmmMatcher
import Percolator.Matchers.Proofs.OracleAmmMatcherRef
import LeanSVM.Verify.Specs

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherDslEq

The declarative handlers compiled into `Percolator.OracleAmmMatcher` (Ops 2, 3, 4) equal the
hand-written reference bodies of `Percolator.Matchers.Proofs.OracleAmmMatcherRef`, as `SolanaM`
functions on every state.
-/
set_option autoImplicit false

namespace Percolator.OracleAmmMatcher

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI Percolator
open LeanSVM.Verify

private theorem query_bind_run {ι α β : Type} {l : Nat} (q : Query ι l α) (f : α → Query ι l β) (p : Query.Cursor ι) :
    (q >>= f).run p = q.run p >>= fun a => (f a).run p := rfl

private theorem require_true (err : UInt64) : SolanaM.require true err = pure () := rfl

theorem handleCancelAmmExit_eq : handleCancelAmmExit = handleCancelAmmExitRef := by
  funext input s
  unfold handleCancelAmmExit handleCancelAmmExitRef checkAmmExitAuth
  refine congrFun ?_ s
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte,
    bind_assoc, pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true]
  rfl

theorem handleRequestAmmExit_eq : handleRequestAmmExit = handleRequestAmmExitRef := by
  funext input s
  unfold handleRequestAmmExit handleRequestAmmExitRef checkAmmExitAuth
  refine congrFun ?_ s
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, bind_assoc,
    pure_bind, ge_iff_le, UInt64.zero_le, decide_true, require_true, checkedAdd64Err, checkedAdd64]
  rfl

/-- The merged header word writes `magic` and then `status = 0`. -/
private theorem header_store (d : Ptr) :
    storeU64 d AmmOff.magic MAGIC_MRET.toUInt64 =
      (storeU32 d AmmOff.magic MAGIC_MRET >>= fun _ => storeU32 d AmmOff.status 0) := by
  funext s
  have h : d + AmmOff.magic + 4 = d + AmmOff.status := by
    rw [show AmmOff.magic = 0 from rfl, show AmmOff.status = 4 from rfl, UInt64.add_zero]
  show SvmStep.ok () (s.writeU64 (d + AmmOff.magic) MAGIC_MRET.toUInt64) =
    SvmStep.ok () ((s.writeU32 (d + AmmOff.magic) MAGIC_MRET).writeU32 (d + AmmOff.status) 0)
  unfold SvmState.writeU64
  rw [h]
  rfl

/-- The declarative header writes and the reference header stores, for any quote. -/
private theorem header_leaf (d : Ptr) (execPrice fillQty reqSeq : UInt64) :
    (storeU64 d AmmOff.quotesBase execPrice >>= fun _ => storeU64 d (AmmOff.quotesBase + 8) fillQty >>= fun _ =>
      storeU64 d AmmOff.magic MAGIC_MRET.toUInt64 >>= fun _ => storeU64 d AmmOff.seq reqSeq) =
    (storeU64 d AmmOff.quotesBase execPrice >>= fun _ => storeU64 d (AmmOff.quotesBase + 8) fillQty >>= fun _ =>
      storeU32 d AmmOff.magic MAGIC_MRET >>= fun _ => storeU32 d AmmOff.status 0 >>= fun _ =>
      storeU64 d AmmOff.seq reqSeq) := by
  rw [header_store, bind_assoc]

/-! ### Pushing a continuation through the quote body

The two bodies share every step and differ only in their single leaf. `Splits k a b` says
`a >>= k = b`. `splits_walk` proves it step by step, proving each `do` join point once. -/

private structure Splits {α β : Type} (k : α → SolanaM β) (a : SolanaM α) (b : SolanaM β) : Prop where
  eq : a >>= k = b

private theorem Splits.bind {α β γ : Type} {k : α → SolanaM β} {x : SolanaM γ}
    {f : γ → SolanaM α} {g : γ → SolanaM β} (h : ∀ c, Splits k (f c) (g c)) : Splits k (x >>= f) (x >>= g) :=
  ⟨by
    rw [bind_assoc]
    exact bind_congr fun c => (h c).eq⟩

private theorem Splits.ite {α β : Type} {k : α → SolanaM β} {p : Prop} [Decidable p] {a b : SolanaM α}
    {c d : SolanaM β} (h₁ : Splits k a c) (h₂ : Splits k b d) :
    Splits k (if p then a else b) (if p then c else d) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact h₁
  · simp only [hp, ↓reduceIte]
    exact h₂

private theorem Splits.fail {α β : Type} {k : α → SolanaM β} {e : UInt64} :
    Splits k (SolanaM.fail e) (SolanaM.fail e) :=
  ⟨rfl⟩

private theorem Splits.leaf {α β : Type} {k : α → SolanaM β} {r : α} {b : SolanaM β} (h : k r = b) :
    Splits k (pure r) b :=
  ⟨by
    rw [pure_bind]
    exact h⟩

open Lean Meta in
/-- Proof term of `Splits k a b`, built by walking `a` and `b` together. `leaf r b` proves the single
`pure r` leaf and `hyps` maps each abstracted join point of `a` to its hypothesis. No metavariables:
nested tactic `intro`s make their instantiation blow up on a body of this size. -/
private partial def splitsProof (α β k : Expr) (leaf : Expr → Expr) (hyps : List (FVarId × Expr))
    (a b : Expr) : MetaM Expr := do
  let a := a.consumeMData.headBeta
  let b := b.consumeMData.headBeta
  if let .letE n ty v body _ := a then
    let .letE n' ty' v' body' _ := b | throwError "splits: binding on the left only"
    if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
      let spec (j j' : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
        mkForallFVars xs (mkAppN (mkConst ``Splits) #[α, β, k, (mkAppN j xs).headBeta, (mkAppN j' xs).headBeta])
      let hv ← forallTelescope ty fun xs _ => do
        mkLambdaFVars xs (← splitsProof α β k leaf hyps (mkAppN v xs) (mkAppN v' xs))
      let hb ← withLocalDeclD n ty fun j => withLocalDeclD (n'.appendAfter "'") ty' fun j' => do
        withLocalDeclD `hjp (← spec j j') fun h => do
          let pf ← splitsProof α β k leaf ((j.fvarId!, h) :: hyps) (body.instantiate1 j) (body'.instantiate1 j')
          mkLambdaFVars #[j, j', h] pf
      return mkApp3 hb v v' hv
    else
      return ← splitsProof α β k leaf hyps (body.instantiate1 v) (body'.instantiate1 v')
  if let .fvar f := a.getAppFn then
    let some h := hyps.lookup f | throwError "splits: unknown join point"
    return mkAppN h a.getAppArgs
  if a.isAppOfArity ``Bind.bind 6 && b.isAppOfArity ``Bind.bind 6 then
    let γ := a.getArg! 2
    let x := a.getArg! 4
    let f := a.getArg! 5
    let g := b.getArg! 5
    let h ← withLocalDeclD `c γ fun c => do
      mkLambdaFVars #[c] (← splitsProof α β k leaf hyps (mkApp f c) (mkApp g c))
    return mkAppN (mkConst ``Splits.bind) #[α, β, γ, k, x, f, g, h]
  if a.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 then
    let h₁ ← splitsProof α β k leaf hyps (a.getArg! 3) (b.getArg! 3)
    let h₂ ← splitsProof α β k leaf hyps (a.getArg! 4) (b.getArg! 4)
    return mkAppN (mkConst ``Splits.ite)
      #[α, β, k, a.getArg! 1, a.getArg! 2, a.getArg! 3, a.getArg! 4, b.getArg! 3, b.getArg! 4, h₁, h₂]
  if let some ma ← matchMatcherApp? a then
    let some mb ← matchMatcherApp? b | throwError "splits: `match` on the left only"
    let #[pair] := ma.discrs | throwError "splits: one discriminant expected"
    let pairTy ← whnfR (← inferType pair)
    let_expr Prod γ δ := pairTy | throwError "splits: pair `match` expected"
    let motive ← withLocalDeclD `p pairTy fun p => do
      let spec := mkAppN (mkConst ``Splits) #[α, β, k, { ma with discrs := #[p] }.toExpr,
        { mb with discrs := #[p] }.toExpr]
      mkLambdaFVars #[p] spec
    let alt ← withLocalDeclD `x γ fun x => withLocalDeclD `y δ fun y => do
      let pf ← splitsProof α β k leaf hyps (mkApp2 ma.alts[0]! x y) (mkApp2 mb.alts[0]! x y)
      mkLambdaFVars #[x, y] pf
    return mkAppN (mkConst ``Prod.casesOn [.zero, .zero, .zero]) #[γ, δ, motive, pair, alt]
  if a.isAppOf ``SolanaM.fail then
    return mkAppN (mkConst ``Splits.fail) #[α, β, k, a.appArg!]
  if a.isAppOf ``Pure.pure then
    return mkAppN (mkConst ``Splits.leaf) #[α, β, k, a.appArg!, b, leaf a.appArg!]
  throwError "splits: unexpected program{indentExpr a}"

open Lean Meta Elab Tactic in
/-- Close a `Splits k a b` goal whose leaf is proved by `t r`. -/
elab "splits_walk " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Splits 5 do throwError "splits_walk: not a `Splits` goal"
  let #[α, β, k, a, b] := tgt.getAppArgs | throwError "splits_walk: arity"
  let leaf ← elabTerm t none
  g.assign (← splitsProof α β k (fun r => (mkApp leaf r).headBeta) [] a b)
  replaceMainGoal []

private theorem quoteStage_store (d sPtr fData : Ptr) (feedAcc : AccountView)
    (reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64) (mode takerIsLong isRamping : UInt8) :
    Splits (fun r : UInt64 × UInt64 =>
        storeU64 d AmmOff.quotesBase r.1 >>= fun _ => storeU64 d (AmmOff.quotesBase + 8) r.2 >>= fun _ =>
        storeU64 d AmmOff.magic MAGIC_MRET.toUInt64 >>= fun _ => storeU64 d AmmOff.seq reqSeq)
      (Dsl.quoteStage d sPtr fData feedAcc mid maxQty markP maxMove mSlot nAllowed mode takerIsLong isRamping)
      (oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
        isRamping) := by
  unfold Dsl.quoteStage oracleAmmQuoteBody
  splits_walk fun r : UInt64 × UInt64 => header_leaf d r.1 r.2 reqSeq

theorem handleOracleAmmQuote_eq : handleOracleAmmQuote = handleOracleAmmQuoteRef := by
  funext input s
  unfold handleOracleAmmQuote handleOracleAmmQuoteRef
  refine congrFun ?_ s
  simp only [LeanSVM.Verify.DslEvent.verifiedBody, gt_iff_lt, bind_assoc, pure_bind, ge_iff_le, UInt64.zero_le,
    decide_true, require_true, bind_pure_unit]
  repeat' (refine bind_congr fun _ => ?_)
  exact (quoteStage_store _ _ _ _ _ _ _ _ _ _ _ _ _ _).eq

end Percolator.OracleAmmMatcher
