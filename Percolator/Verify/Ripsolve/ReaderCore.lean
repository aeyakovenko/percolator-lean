/- Proof tool, not part of any promise. The reader runs any `SolanaM Unit` term from the start of a transaction, and builds the decision tree of the handler
together with the proof that the handler does exactly what the tree says. Nothing here is trusted: a wrong step gives a proof
that Lean rejects. A step without a rule stops the reader with the term that it could not run.
-/
import Percolator.Verify.Ripsolve.Rules
open Lean Meta Elab
namespace Ripsolve.Any.Read
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Ripsolve.Any


/-- What never changes during a run. -/
structure Env where
  S : Expr
  hl : Expr
  x : Expr
  n : Nat
  ms : Expr
  ix : Expr
  pid : Expr
  pre : Expr
  cpi : Expr
  /-- `c ms sg ix pid n S hl`, the first arguments of every rule -/
  base : Array Expr
  /-- instruction bytes fixed by a premise: (byte offset, value, proof) -/
  known : List (Nat × Expr × Expr)
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- calls that the reader does not enter -/
  stops : List Name
  /-- premises under which the parser refuses the accounts: the lemma's name and its last arguments -/
  refuse : Option (String × Array Expr) := none

def Env.lem (e : Env) (l : Name) (xs : Array Expr) : Expr := mkAppN (mkAppN (mkConst l) e.base) xs

/-- What changes: the state, the writes so far (newest first), the free stack, the proof of `At`, the checks passed. -/
structure Now where
  t : Expr
  ws : Expr
  room : Nat
  h : Expr
  facts : List (Expr × Expr)
  /-- the newest stack buffer: address, size, cells, proof of `Stk` -/
  stk : Option (Expr × Nat × Expr × Expr) := none

structure Stats where
  leaves : Nat := 0
  steps : Nat := 0

abbrev M := ReaderT Env (StateRefT Stats MetaM)

def refuse {α} (what : String) (e : Expr) : M α := do throwError "ANYLEAN cannot read this ({what}):{indentExpr e}"

/-- Progress lines, when ANYLEAN_TRACE names a file. -/
def trace (s : String) : MetaM Unit := do
  if let some f ← IO.getEnv "ANYLEAN_TRACE" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {s}"

/-- Lean's kernel on one declaration, now (`addDecl` checks in the background). -/
def kernel (d : Declaration) : MetaM Unit := do
  match (← getEnv).toKernelEnv.addDecl (← getOptions) d with
  | .ok _ => pure ()
  | .error e => throwKernelException e

def lit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  let t ← whnfR (← inferType e)
  let e ← if t.isConstOf ``UInt64 then mkAppM ``UInt64.toNat #[e] else pure e
  return (← withTransparency .all (whnf e)).rawNatLit?

def rflNat (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Beta, known projections, known matches. Only computation, so Lean sees the same term. -/
def clean (e : Expr) (zeta := true) : MetaM Expr := do
  Core.transform (← instantiateMVars e)
    (pre := fun e => do
      let e := e.consumeMData.headBeta
      if let .letE _ _ v b _ := e then if zeta || !v.isLambda then return .visit (b.instantiate1 v)
      return .continue e)
    (post := fun e => do
      let e := e.headBeta
      if let .proj _ i s := e then
        if let some (c, as) := (← ctor? s) then return .visit as[c.numParams + i]!
      if let .const f _ := e.getAppFn then
        if let some p ← getProjectionFnInfo? f then
          if !p.fromClass && e.getAppNumArgs > p.numParams then
            if let some (c, as) := (← ctor? (e.getArg! p.numParams)) then
              return .visit (mkAppN as[c.numParams + p.i]! e.getAppArgs[p.numParams + 1:])
        if (← isMatcher f) && !e.hasLooseBVars then
          if let .reduced e' ← reduceMatcher? e then return .visit e'
      return .done e)
where
  ctor? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
    let .const f _ := e.consumeMData.getAppFn | return none
    let some (.ctorInfo c) := (← getEnv).find? f | return none
    return some (c, e.consumeMData.getAppArgs)

/-! ### Pointers -/

inductive Base | data (i : Nat) | slot (k : Nat) | after | ix | program
  deriving Repr, BEq

def monadBind : Expr := mkApp2 (mkConst ``Monad.toBind [0, 0]) (mkConst ``SolanaM) (mkConst ``LeanSVM.SolanaM.instMonad)

def fin (i : Nat) : M Expr := do
  match (← read).n with
  | 0 => throwError "no accounts"
  | n + 1 => return toExpr (Fin.ofNat (n + 1) i)

def u64 (n : Nat) : Expr := toExpr (UInt64.ofNat n)

partial def baseExpr (b : Base) : M Expr := do
  let S := (← read).S
  match b with
  | .data i => mkAppM ``AccountView.dataPtr #[← mkAppM ``slotp #[S, ← fin i]]
  | .slot k => mkAppM ``TxSlotBundle.slotPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S], mkNatLit k]
  | .after => mkAppM ``afterAccsPtr #[mkConst ``ACC_MEM_LO, ← mkAppM ``TxSlotBundle.specs #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]]
  | .ix => mkAppM ``HAdd.hAdd #[← baseExpr .after, u64 8]
  | .program => mkAppM ``TxSlotBundle.progIdPtr #[← mkAppM ``HandlerContract.StrictInput.Prefix.slots #[S]]

/-- `p = base + offset`, with the offset term, its number if it is fixed, and the proof. -/
partial def ptr (p : Expr) : M (Base × Expr × Expr) := do
  let p := p.consumeMData
  let whole (b : Base) : M (Base × Expr × Expr) := return (b, u64 0, ← mkAppM ``off0 #[p])
  match p.getAppFnArgs with
  | (``TxSlotBundle.slotPtr, as) =>
    let some k ← lit? as.back! | refuse "account number" p
    whole (.slot k)
  | (``afterAccsPtr, _) => whole .after
  | (``AccountView.dataPtr, #[s]) =>
    let (.slot k, o, _) ← ptr s | refuse "pointer" p
    unless (← lit? o) == some 0 do refuse "pointer" p
    unless k < (← read).n do refuse "account beyond the given account count" p
    whole (.data k)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (B, o, h) ← ptr a
    let o' ← mkAppM ``HAdd.hAdd #[o, b]
    if B == .after && (← lit? o) == some 0 && (← lit? b) == some 8 then return (.ix, u64 0, ← mkAppM ``off0 #[p])
    if B == .ix && (← lit? o) == some 0 && b.isAppOf ``UInt64.ofNat then if ← isDefEq b.appArg! (← mkAppM ``ByteArray.size #[(← read).ix]) then
      return (.program, u64 0, ← mkAppM ``off0 #[p])
    if (← lit? o) == some 0 then
      -- `a` is the base itself
      return (B, b, ← mkEqRefl p)
    return (B, o', ← mkAppOptM ``add_off #[none, some b, none, none, some h])
  | (``Neg.neg, _) => refuse "pointer" p
  | _ => match ← unfoldDefinition? p with
    | some p' => ptr (← clean p')
    | none => refuse "pointer" p

/-! ### Facts -/

/-- From the passed checks: the largest known `k` with `k ≤ size`, as (k, proof of `k ≤ size`). -/
partial def bound (size : Expr) : List (Expr × Expr) → M (Option (Nat × Expr))
  | [] => return none
  | (C, h) :: r => do
    let a ← one C h
    let b ← bound size r
    match a, b with
    | some x, some y => return some (if x.1 ≥ y.1 then x else y)
    | some x, none => return some x
    | none, b => return b
where
  one (C h : Expr) : M (Option (Nat × Expr)) := do
    let isSize (e : Expr) : MetaM Bool := do
      if e.isAppOf ``UInt64.ofNat then withReducible (isDefEq e.appArg! size) else return false
    let fin (l : Name) (b : Expr) (d : Nat) : M (Option (Nat × Expr)) := do
      let some k ← lit? b | return none
      let h ← mkAppM l #[h]
      return some (k + d, ← mkExpectedTypeHint h (← mkAppM ``LE.le #[mkRawNatLit (k + d), size]))
    match C.getAppFnArgs with
    | (``Eq, #[_, a, b]) => if ← isSize a then fin ``fact_len b 0 else return none
    | (``LE.le, #[_, _, a, b]) => if ← isSize b then fin ``fact_le a 0 else return none
    | (``LT.lt, #[_, _, a, b]) => if ← isSize b then fin ``fact_lt a 1 else return none
    | (``And, #[_, _]) => bound size [(C.getArg! 0, ← mkAppM ``And.left #[h]), (C.getArg! 1, ← mkAppM ``And.right #[h])]
    | (``Or, #[p, q]) =>
      let side (p : Expr) : M (Option (Nat × Expr)) := withLocalDeclD `h p fun x => do
        let some (k, e) ← bound size [(p, x)] | return none
        return some (k, ← mkLambdaFVars #[x] e)
      let (some (a, ha), some (b, hb)) := (← side p, ← side q) | return none
      let e ← mkAppM ``fact_or #[h, ha, hb]
      return some (min a b, ← mkExpectedTypeHint e (← mkAppM ``LE.le #[mkRawNatLit (min a b), size]))
    | _ => return none

/-- Proof of `need ≤ size`, or stop. -/
def fits (now : Now) (need : Nat) (size : Expr) (at_ : Expr) : M Expr := do
  let some (k, h) ← bound size now.facts | refuse "no check before this access gives a length" at_
  unless need ≤ k do refuse s!"access needs {need} bytes, the checks give {k}" at_
  mkAppOptM ``fit_of #[mkRawNatLit need, none, none, h, rflTrue]

def factFor (now : Now) (C : Expr) : M (Option Expr) :=
  now.facts.findSomeM? fun (D, h) => do if ← withReducible (isDefEq C D) then return some h else return none

/-! ### Reading back the program's own writes -/

def width : Name → Nat | ``byteArrayRead => 1 | ``byteArrayReadU32 => 4 | ``byteArrayReadU64 => 8 | _ => 32

/-- The length of the bytes of a write. -/
def lenOf (bs : Expr) : Option Nat :=
  match bs.getAppFnArgs with
  | (``u64ToLeBytes, _) => some 8
  | (``u32ToLeBytes, _) => some 4
  | (``pubkeyToBytes, _) => some 32
  | (``List.cons, _) => some 1
  | (``List.replicate, #[_, m, _]) => m.rawNatLit?
  | _ => none

/-- `f (dat d i ws) k = v`, with `v` as far back as the writes allow. -/
partial def back (f : Name) (d i : Expr) (iv : Nat) (k : Nat) (fitd : Expr) (ws : Expr) : M (Expr × Expr) := do
  let here ← mkAppM f #[← mkAppM ``dat #[d, i, ws], mkRawNatLit k]
  let ws' ← whnfR ws
  match ws'.getAppFnArgs with
  | (``List.nil, _) =>
    let v ← mkAppM f #[d, mkRawNatLit k]
    return (v, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq here v))
  | (``List.cons, #[_, w, r]) =>
    let #[_, j, o, bs] := w.getAppArgs | refuse "write" w
    let some jv ← lit? (← mkAppM ``Fin.val #[j]) | refuse "write" w
    let some ov ← lit? o | refuse "write" w
    let some len := lenOf bs
      | refuse "write" w
    let wd := width f
    if jv ≠ iv then
      let (v, h) ← back f d i iv k fitd r
      let ne ← mkDecideProof (← mkAppM ``Ne #[j, i])
      let e ← mkAppOptM ``dat_other #[none, d, i, j, o, bs, r, ne]
      let e ← mkCongrArg (← withLocalDeclD `a (← inferType d) fun a => do mkLambdaFVars #[a] (← mkAppM f #[a, mkRawNatLit k])) e
      return (v, ← mkEqTrans e h)
    if k + wd ≤ ov || ov + len ≤ k then
      let (v, h) ← back f d i iv k fitd r
      let l := match f with | ``byteArrayRead => ``miss_8 | ``byteArrayReadU32 => ``miss_32 | ``byteArrayReadU64 => ``miss_64 | _ => ``miss_key
      let A := mkNatLE (mkRawNatLit (k + wd)) (mkRawNatLit ov)
      let B := mkNatLE (mkRawNatLit (ov + len)) (mkRawNatLit k)
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      let p := if k + wd ≤ ov then mkApp3 (mkConst ``Or.inl) A B (le (k + wd) ov) else mkApp3 (mkConst ``Or.inr) A B (le (ov + len) k)
      let e ← mkAppOptM l #[none, d, i, j, o, mkRawNatLit k, bs, r, p]
      return (v, ← mkEqTrans e h)
    if k == ov && wd == len && wd == 8 then
      return (bs.appArg!, ← mkAppOptM ``hit_64 #[none, d, i, o, r, bs.appArg!, fitd])
    if bs.isAppOf ``List.replicate && wd == 8 && ov ≤ k && k + wd ≤ ov + len then
      let v := u64 0
      let le (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit a) (mkRawNatLit b) rflTrue
      return (v, ← mkAppOptM ``zero_64 #[none, d, i, o, mkRawNatLit k, r, mkRawNatLit len, fitd, le ov k, le (k + wd) (ov + len)])
    if k == ov && wd == len && wd == 1 && bs.isAppOf ``List.cons then
      return (bs.getArg! 1, ← mkAppOptM ``hit_8 #[none, d, i, o, r, bs.getArg! 1, fitd])
    return (here, ← mkEqRefl here)
  | _ => return (here, ← mkEqRefl here)
where mkNatLE (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b

end Ripsolve.Any.Read
