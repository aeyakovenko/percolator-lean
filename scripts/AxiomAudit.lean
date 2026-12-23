import Percolator

/-! Every declaration of every `Percolator` module that the root imports rests on Lean's three axioms only, and no
module declares one of its own. Run after the build: `lake env lean scripts/AxiomAudit.lean`. -/

open Lean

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
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `Percolator do continue
    for name in data.constNames do
      count := count + 1
      let before := state.2
      state := ((visit env name).run state).2
      for ax in state.2 do
        unless allowed.contains ax || before.contains ax do bad := bad.push m!"{module}: {name} rests on {ax}"
  if count == 0 then throwError "no Percolator declaration found"
  unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
  logInfo m!"{count} declarations rest on {state.2.toList} only"
