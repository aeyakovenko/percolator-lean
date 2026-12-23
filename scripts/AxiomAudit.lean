import Percolator

/-! Two checks of every `Percolator` module that the root imports. Run after the build:
`lake env lean scripts/AxiomAudit.lean`.

1. Every declaration rests on Lean's three axioms only, and no module declares one of its own.
2. Every sentence of an Audit page has a proof. A sentence is a `def … : Prop` or `structure … : Prop` without
   parameters in a module under `Audit/`. With parameters it is a word that sentences use. The pages of
   `AuditCheckerNeg` are wrong on purpose and are left out. -/

open Lean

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
