import ExitRunH
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for (n, c) in env.constants.map₁.toList do
    if (toString n).contains "_simp_" && ((toString c.type).splitOn "Exists").length > 1 then
      if (`Percolator).isPrefixOf n then IO.println s!"{n}: {c.type}"
