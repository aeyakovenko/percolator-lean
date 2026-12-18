import Percolator.Verify.TypedCertifiedIndex

/- Print the elaborated theorem types with lake env lean scripts/DispatchStatements.lean. -/
open Lean Meta LeanSVM.Verify.CheckedDispatch

run_meta do
  let mut rows := #[]
  for (name, info) in (← getEnv).constants do
    unless name.getPrefix.getPrefix == `Percolator.Verify && info.isTheorem do continue
    let some head := info.type.getForallBody.getAppFn.constName? | continue
    if head ∈ [``Dispatches, ``CursorReplayChainCommit, ``RejectsFrom] then
      rows := rows.push (name, head)
  for (name, _) in rows.qsort (fun a b => a.1.toString < b.1.toString) do
    logInfo m!"{name} : {(← getConstInfo name).type}"
  for (head, expected) in [(``Dispatches, 10), (``CursorReplayChainCommit, 10), (``RejectsFrom, 8)] do
    let found := rows.countP (·.2 == head)
    unless found == expected do throwError "Expected {expected} declarations of {head}, found {found}"
