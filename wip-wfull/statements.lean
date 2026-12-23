import Percolator
/-! One line per theorem of every `Percolator` module: module, name, hash of the statement. A changed definition that a
statement reads is not seen. Two runs on two builds are compared with `diff`. -/
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let out ← IO.getStdout
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless module.getRoot == `Percolator do continue
    for info in data.constants do
      if let .thmInfo t := info then
        unless t.name.isInternal do out.putStrLn s!"{module} {t.name} {t.type.hash}"
