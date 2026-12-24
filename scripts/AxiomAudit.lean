import Percolator

/-! Three checks of every `Percolator` module that the root imports. Run after the build:
`lake env lean scripts/AxiomAudit.lean`.

1. Every declaration rests on Lean's three axioms only, and no module declares one of its own.
2. Every sentence of an Audit page has a proof. A sentence is a `def … : Prop` or `structure … : Prop` without
   parameters in a module under `Audit/`. The pages of `AuditCheckerNeg` are wrong on purpose and are left out.
3. With parameters such a definition is a word, if a page uses it to say something else. If no page does, it is a
   sentence too: a theorem has to state it for all values of the parameters, and with no premise. -/

open Lean Meta

/-- All declarations of the `Percolator` modules, each with its module. -/
def declarations (env : Environment) : Array (Name × Name) := Id.run do
  let mut found := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    if module.getRoot == `Percolator then found := found ++ data.constNames.map (module, ·)
  return found

/-- Adds to `found` every axiom that `start` rests on. `seen` is shared by all calls: each constant is read once. -/
partial def visit (env : Environment) (start : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains start then return
  modify fun (seen, found) => (seen.insert start, found)
  let some info := env.checked.get.find? start | return
  if let .axiomInfo _ := info then modify fun (seen, found) => (seen, found.insert start)
  let mut used := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then used := used ++ value.getUsedConstants
  if let .inductInfo i := info then used := used ++ i.ctors.toArray
  for name in used do visit env name

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut state : NameSet × NameSet := ({}, {})
  let mut bad : Array MessageData := #[]
  let all := declarations env
  for (module, name) in all do
    let before := state.2
    state := ((visit env name).run state).2
    for ax in state.2 do
      unless allowed.contains ax || before.contains ax do bad := bad.push m!"{module}: {name} rests on {ax}"
  if all.isEmpty then throwError "no Percolator declaration found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{all.size} declarations rest on {state.2.toList} only"

/-! ## The sentences of the Audit pages -/

/-- `false`: sentences without a proof are listed. `true`: they are an error. It becomes `true` with the switch to the
new Core. -/
def refuseOpenSentences : Bool := false

/-- `svm_call` writes these two for every call. They are promises only where a page puts them into one. -/
def offered : List Name := [`AtLeastThisManyAccounts, `ExactlyThisManyAccounts]

def isSentence (module : Name) (info : ConstantInfo) : Bool :=
  let defined := match info with
    | .defnInfo _ | .opaqueInfo _ | .inductInfo _ => true
    | _ => false
  let parts := module.components
  defined && parts.contains `Audit && !parts.contains `AuditCheckerNeg && info.type.consumeMData == .sort .zero &&
    !offered.any (·.isSuffixOf info.name)

/-- Adds the sentences that `statement` states: `P ∧ Q` states both, and a name what it stands for. -/
partial def states (env : Environment) (statement : Expr) (found : NameSet) : NameSet := Id.run do
  match statement.consumeMData with
  | .app (.app (.const ``And _) a) b => return states env b (states env a found)
  | .const name _ =>
    if found.contains name then return found
    let some info := env.find? name | return found
    unless info.type.consumeMData == .sort .zero do return found
    let found := found.insert name
    let .defnInfo d := info | return found
    return states env d.value found
  | _ => return found

#eval show CoreM Unit from do
  let env ← getEnv
  let mut sentences : Array (Name × Name) := #[]
  let mut proved : NameSet := {}
  let mut conditional : NameSet := {}
  for (module, name) in declarations env do
    let some info := env.find? name | continue
    if isSentence module info then sentences := sentences.push (module, name)
    if let .thmInfo t := info then
      if t.type.isForall then conditional := states env t.type.getForallBody conditional
      else proved := states env t.type proved
  let missing := sentences.filter (!proved.contains ·.2)
  let lines := missing.toList.map fun (module, name) =>
    m!"{module}: {name}{if conditional.contains name then " (only under premises)" else ""}"
  let count := m!"{missing.size} of {sentences.size} sentences on the Audit pages have no proof"
  if refuseOpenSentences && !missing.isEmpty then throwError MessageData.joinSep (count :: lines) "\n"
  logInfo (MessageData.joinSep (count :: lines) "\n")

/-! ## The sentences with parameters -/

/-- `P ∧ Q` states both. -/
partial def conjuncts (e : Expr) : List Expr :=
  match e.consumeMData with
  | .app (.app (.const ``And _) a) b => conjuncts a ++ conjuncts b
  | e => [e]

/-- The names that `statement` states, each with whether it does so for all values of its parameters: they are then
different variables. Nothing under a premise counts. -/
def statesForAll (statement : Expr) : MetaM (List (Name × Bool)) :=
  forallTelescope statement fun parameters conclusion => do
    for x in parameters do
      if ← isProp (← inferType x) then return []
    return (conjuncts conclusion).filterMap fun e => e.getAppFn.constName?.map fun name =>
      let given := e.getAppArgs.toList
      (name, given.all (·.isFVar) && given.eraseDups.length == given.length)

#eval show MetaM Unit from do
  let env ← getEnv
  let mut open_ : Array (Name × Name) := #[]
  let mut used : NameSet := {}
  for (module, name) in declarations env do
    let parts := module.components
    unless parts.contains `Audit && !parts.contains `AuditCheckerNeg do continue
    let some info := env.find? name | continue
    if info.isTheorem then continue
    let mut inside := info.type.getUsedConstants
    if let some value := info.value? then inside := inside ++ value.getUsedConstants
    if let .inductInfo i := info then
      for c in i.ctors do
        if let some c := env.find? c then inside := inside ++ c.type.getUsedConstants
    for u in inside do
      if u != name && !name.isPrefixOf u then used := used.insert u
    let defined := match info with
      | .defnInfo _ | .inductInfo _ => true
      | _ => false
    let isProposition := info.type.isForall && info.type.getForallBody.consumeMData == .sort .zero
    if defined && isProposition && !name.isInternal && !env.isProjectionFn name then
      open_ := open_.push (module, name)
  open_ := open_.filter (!used.contains ·.2)
  let count := open_.size
  let mut stated : NameSet := {}
  let mut forSome : NameSet := {}
  for (_, name) in declarations env do
    if let some (.thmInfo t) := env.find? name then
      if open_.any fun (_, s) => t.type.getUsedConstants.contains s then
        for (n, all) in ← statesForAll t.type do
          if all then stated := stated.insert n else forSome := forSome.insert n
  open_ := open_.filter (!stated.contains ·.2)
  let lines := open_.toList.map fun (module, name) =>
    m!"{module}: {name}{if forSome.contains name then " (only for some values)" else ""}"
  let count := m!"{open_.size} of {count} sentences with parameters have no proof"
  if refuseOpenSentences && !open_.isEmpty then throwError MessageData.joinSep (count :: lines) "\n"
  logInfo (MessageData.joinSep (count :: lines) "\n")
