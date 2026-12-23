#!/usr/bin/env python3
"""No sentence of the new Core may speak of an old record. A promise over the old layout compiles and says next to
nothing: it reads unrelated bytes of the new accounts.

For every definition and theorem statement in the new `Core.Audit` files this follows the constants it uses, through
all of this repository, and lists every one that reaches the old records, offsets or magic numbers of
`Percolator/Layout.lean`, or that is defined in `Audit/Money`, `Vocabulary` or `Ledger`. Needs the `.olean` files of
those modules (`lake build`). Exit code 1 if anything is listed."""
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from check_new_core_imports import new_modules  # noqa: E402

PROGRAM = r'''
open Lean in
run_cmd do
  let env ← getEnv
  let olds : List Name := [`Percolator.Dex, `Percolator.Market, `Percolator.PortfolioHeader, `Percolator.Leg,
    `Percolator.DexOff, `Percolator.MktOff, `Percolator.PflOff, `Percolator.LegOff, `Percolator.portfolioLayout,
    `Percolator.MAGIC_DEX, `Percolator.MAGIC_MARKET, `Percolator.MAGIC_PORTFOLIO, `Percolator.MAGIC_CLOSED]
  let oldModules : List Name := [`Percolator.Core.Audit.Money, `Percolator.Core.Audit.Vocabulary,
    `Percolator.Core.Audit.Ledger]
  let moduleOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => env.mainModule
  let isOld (n : Name) : Bool := olds.any (·.isPrefixOf n) || oldModules.contains (moduleOf n)
  let ours (n : Name) : Bool := (`Percolator).isPrefixOf (moduleOf n)
  -- the first old constant that `n` leads to, with the way there
  let mut memo : NameMap (Option (List Name)) := {}
  let rec find (fuel : Nat) (n : Name) : StateM (NameMap (Option (List Name))) (Option (List Name)) := do
    if let some r := (← get).find? n then return r
    if isOld n then return some [n]
    if !ours n then return none
    let fuel' + 1 := fuel | return none
    modify (·.insert n none)
    let some info := env.find? n | return none
    let used := info.type.getUsedConstants ++ match info with
      | .defnInfo d => d.value.getUsedConstants
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    let mut found := none
    for c in used do
      if let some path ← find fuel' c then
        found := some (n :: path)
        break
    modify (·.insert n found)
    return found
  let mut bad : Array String := #[]
  for (n, _) in env.constants.toList do
    if NEW.contains (moduleOf n) && !n.isInternalDetail then
      let (r, memo') := (find 200 n).run memo
      memo := memo'
      if let some path := r then
        bad := bad.push s!"{moduleOf n}: {" -> ".intercalate (path.map toString)}"
  for line in bad.qsort (· < ·) do IO.println line
  IO.println s!"{bad.size} sentences and words of the new pages use old words"
'''


def main():
    audit = [m for m in new_modules() if ".Audit." in m]
    source = "import Lean\n" + "".join(f"import {m}\n" for m in audit)
    source += "def NEW : List Lean.Name := [" + ", ".join(f"`{m}" for m in audit) + "]\n" + PROGRAM
    with tempfile.TemporaryDirectory() as directory:
        path = pathlib.Path(directory, "Check.lean")
        path.write_text(source)
        run = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
    print(run.stdout.rstrip())
    if run.returncode:
        print(run.stderr)
        return 2
    return 0 if "\n0 sentences" in "\n" + run.stdout else 1


if __name__ == "__main__":
    sys.exit(main())
