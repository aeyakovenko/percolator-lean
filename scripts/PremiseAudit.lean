import Percolator

/-! Lists the sentences of the Audit pages whose premises no example is seen to meet together.
`lake env lean scripts/PremiseAudit.lean` after a build. -/

open Lean Meta

def isSentence (module : Name) (info : ConstantInfo) : Bool :=
  let defined := match info with
    | .defnInfo _ => true
    | _ => false
  defined && module.components.contains `Audit && info.type.consumeMData == .sort .zero

/-- One implication of a sentence: its premises, and how many arguments give them all. -/
structure Leaf where
  premises : Array String
  keys : Array Name
  arity : Nat

/-- The head of a premise, with the type of the call it speaks of. -/
def keyOf (p : Expr) : MetaM Name := do
  let p := p.consumeMData
  let head := p.getAppFn.constName?.getD `other
  if let some first := p.getAppArgs.back? then
    let t ← inferType first
    if let some c := t.getAppFn.constName? then
      if `Percolator |>.isPrefixOf c then return c ++ head
  return head

partial def leaves (e : Expr) (premises : Array String) (keys : Array Name) (arity depth : Nat) :
    MetaM (Array Leaf) := do
  let e := e.consumeMData
  match e with
  | .forallE n t b _ =>
    let isPremise ← isProp t
    let text ← if isPremise then pure (toString (← ppExpr t)) else pure ""
    let key ← if isPremise then keyOf t else pure `other
    withLocalDeclD n t fun x => do
      if isPremise then
        leaves (b.instantiate1 x) (premises.push (text.replace "\n" " ")) (keys.push key) (depth + 1) (depth + 1)
      else leaves (b.instantiate1 x) premises keys arity (depth + 1)
  | .app (.app (.const ``And _) a) b =>
    return (← leaves a premises keys arity depth) ++ (← leaves b premises keys arity depth)
  | .letE _ _ v b _ => leaves (b.instantiate1 v) premises keys arity depth
  | _ =>
    if premises.isEmpty then
      if let some c := e.getAppFn.constName? then
        if (`Percolator).isPrefixOf c then
          if let some (.defnInfo d) := (← getEnv).find? c then
            if d.type.getForallBody == .sort .zero then
              if let some u ← unfoldDefinition? e then
                return ← leaves u premises keys arity depth
      return #[]
    return #[{ premises, keys, arity }]

/-- The sentence that a proof term states, if it is a named theorem or a part of one. -/
partial def sentenceOf (env : Environment) (e : Expr) : Option Name :=
  let part (p : Expr) (i : Nat) : Option Name := do
    let bundle ← sentenceOf env p
    let value ← (← env.find? bundle).value?
    let rec nth (v : Expr) : Option Name :=
      match v.consumeMData with
      | .app (.app (.const ``And _) a) b =>
        if i == 0 then a.consumeMData.constName? else b.consumeMData.constName?
      | .const n _ => (env.find? n).bind (·.value?) |>.bind nth
      | _ => none
    nth value
  match e.consumeMData with
  | .const c _ => do
    let info ← env.find? c
    let n ← info.type.consumeMData.constName?
    let d ← env.find? n
    if d.type == .sort .zero then some n else none
  | .proj ``And i p => part p i
  | .app (.app (.app (.const ``And.left _) _) _) p => part p 0
  | .app (.app (.app (.const ``And.right _) _) _) p => part p 1
  | _ => none

/-- Applications of sentences in `e`: the sentence and the number of arguments. -/
partial def uses (env : Environment) (e : Expr) : StateM (Std.HashSet Expr × Array (Name × Nat)) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, found) => (seen.insert e, found)
  let head := e.getAppFn
  let args := e.getAppArgs
  -- `And.left A B p x y`: the part is the first three arguments
  let (core, rest) :=
    if (head.isConstOf ``And.left || head.isConstOf ``And.right) && args.size ≥ 3 then
      (mkAppN head (args.extract 0 3), args.size - 3)
    else (head, args.size)
  if let some s := sentenceOf env core then modify fun (seen, found) => (seen, found.push (s, rest))
  match e with
  | .app .. => uses env head; for a in args do uses env a
  | .lam _ t b _ | .forallE _ t b _ => uses env t; uses env b
  | .letE _ t v b _ => uses env t; uses env v; uses env b
  | .mdata _ b => uses env b
  | .proj _ _ b => uses env b
  | _ => pure ()

/-- The heads of the statements that `e` says hold, through `∃`, `∧` and names of sentences. -/
partial def atoms (e : Expr) (depth : Nat) : MetaM (Array Name) := do
  match e.consumeMData with
  | .app (.app (.const ``And _) a) b => return (← atoms a depth) ++ (← atoms b depth)
  | .app (.app (.const ``Exists _) t) (.lam n _ b _) =>
    withLocalDeclD n t fun x => atoms (b.instantiate1 x) depth
  | e' =>
    if let some c := e'.getAppFn.constName? then
      if (`Percolator).isPrefixOf c && depth < 3 then
        if let some (.defnInfo d) := (← getEnv).find? c then
          if d.type.getForallBody == .sort .zero then
            if let some u ← unfoldDefinition? e' then
              return #[← keyOf e'] ++ (← atoms u (depth + 1))
    return #[← keyOf e']

def weak : List Name := [``Eq, ``Ne, ``LT.lt, ``LE.le, ``Not, ``Or, `other, ``Membership.mem]

def isExample (module : Name) : Bool :=
  let last := module.components.getLast!.toString
  ["Example", "Story", "Witness", "NV"].any fun w => (last.splitOn w).length > 1

#eval show MetaM Unit from do
  let env ← getEnv
  let mut sentences : Array (Name × Name) := #[]
  let mut applied : Std.HashMap Name (List (Nat × Name)) := {}
  let mut shown : NameSet := {}
  -- A closed theorem takes no assumption. What it uses of the examples had its assumptions met.
  let mut examples : NameSet := {}
  let mut todo : Array Name := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `Percolator do continue
    for name in data.constNames do
      let some info := env.find? name | continue
      if isSentence module info then sentences := sentences.push (module, name)
      if isExample module then
        examples := examples.insert name
        if let .thmInfo t := info then
          let isClosed ← forallTelescope t.type fun xs body => do
            for x in xs do
              if ← isProp (← inferType x) then return false
            return !body.isAppOf ``Not
          if isClosed then todo := todo.push name
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if reached.contains name then continue
    reached := reached.insert name
    let some (.thmInfo t) := env.find? name | continue
    for used in t.value.getUsedConstants do
      if examples.contains used then todo := todo.push used
    let found ← forallTelescope t.type fun _ body => atoms body 0
    for k in found do shown := shown.insert k
    for (s, n) in ((uses env t.value).run ({}, #[])).2.2 do
      applied := applied.insert s ((n, name) :: applied.getD s [])
  -- A sentence that says "there is" is proved (AxiomAudit), so what it says of the thing is met.
  for (_, name) in sentences do
    let some (.defnInfo d) := env.find? name | continue
    if d.value.find? (·.isConstOf ``Exists) matches some _ then
      for k in ← atoms d.value 0 do shown := shown.insert k
  let mut total := 0
  let mut withPremises := 0
  let mut open_ := 0
  for (module, name) in sentences do
    total := total + 1
    let some (.defnInfo d) := env.find? name | continue
    let found ← leaves d.value #[] #[] 0 0
    if found.isEmpty then continue
    withPremises := withPremises + 1
    let uncovered := found.filter fun leaf => !(applied.getD name []).any fun (n, _) => n ≥ leaf.arity
    if uncovered.isEmpty then continue
    open_ := open_ + 1
    let mut printed : Std.HashSet String := {}
    for leaf in uncovered do
      let strong := (leaf.keys.toList.filter fun k => !weak.contains k).eraseDups
      let missing := strong.filter fun k => !shown.contains k
      let calls := strong.all fun k => k.toString.endsWith "Attempt.ok" || k.toString.endsWith ".Allowed"
      let cls := if !missing.isEmpty then "missing" else
        if leaf.premises.size == 1 then "one" else if calls && strong.length ≤ 1 then "oneCall" else "together"
      let line := s!"{cls}\t{name}\t{missing}\t{" ;; ".intercalate leaf.premises.toList}"
      unless printed.contains line do IO.println line
      printed := printed.insert line
  IO.println s!"TOTAL sentences {total}, with premises {withPremises}, without a seen example {open_}"
