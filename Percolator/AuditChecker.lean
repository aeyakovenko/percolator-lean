import Lean
import Percolator.AuditCheckerNeg.Audit.Bad
/-!
# Percolator.AuditChecker

Reusable CI audit-surface checker (`#audit_check <ProgPrefix>` and
`#audit_report <ProgPrefix>`) enforcing all 5 rules of `percolator-lean#247`:
1. Directory import rules (`Impl`, `Audit`, `Proofs`) with an explicit audited SDK
   module whitelist (never blanket `LeanSVM.*`, never `Hygiene` or `Compiler.*`).
2. Reach walk from `<ProgPrefix>.Audit.*` AND `AllPromises` (walking BOTH def bodies
   and theorem values so no `Proofs` or `Percolator.Verify` constant can leak).
3. `<ProgPrefix>.Proofs.audit_complete : <ProgPrefix>.Audit.AllPromises` axiom check.
4. Witness-per-promise check over `AllPromises` conjuncts (rejecting missing, duplicate,
   unrecognized, trivial `True`, vacuous `False →`, and non-`∃` witnesses).
5. Exact code-line surface report table (`AUDIT_SURFACE[<ProgPrefix>]`), resolving
   `.lake/packages/lean-svm/` paths and failing if any tracked source file is missing.
-/
open Lean Elab Command Meta

namespace Percolator.AuditChecker

private def nameParts (n : Name) : List String :=
  n.components.map fun c => match c with
    | .str _ s => s
    | _ => ""

private def isPrefixParts : List String → List String → Bool
  | [], _ => true
  | x :: xs, y :: ys => x == y && isPrefixParts xs ys
  | _ :: _, [] => false

private def subDirOf (pfx m : Name) : Option String :=
  let pp := nameParts pfx
  let mp := nameParts m
  if isPrefixParts pp mp then (mp.drop pp.length).head? else none

private def isCoreMod (m : Name) : Bool :=
  match nameParts m with
  | s :: _ => ["Init", "Lean", "Std"].contains s
  | [] => false

/-- Exact whitelist of audited LeanSVM SDK modules directly importable by `Impl/` or `Audit/`.
    Explicitly excludes `LeanSVM.Verify.Hygiene`, `LeanSVM.Compiler.*`, and `Percolator.Verify.*`. -/
private def auditedSdkImportMods : List Name :=
  [ `LeanSVM.Verify.VerifiedHandler
  , `LeanSVM.Verify.VerifiedCpiHandler
  , `LeanSVM.Verify.TypedStruct
  , `LeanSVM.Verify.TypedProgram
  , `LeanSVM.Verify.Query
  , `LeanSVM.Verify.QueryUpdate
  , `LeanSVM.Verify.Memory
  , `LeanSVM.Verify.World
  , `LeanSVM.Verify.StrictInput
  , `LeanSVM.Verify.ConstructiveChainAuto
  , `LeanSVM.Verify.HandlerContract
  , `LeanSVM.Verify.TxForward
  , `LeanSVM.Verify.TxCommitFrame
  , `LeanSVM.Verify.CheckedDispatch ]

/-- Exact whitelist of audited LeanSVM runtime/spec modules reachable from `Impl/` or `Audit/`
    (strictly excludes `LeanSVM.Verify.Hygiene`, `LeanSVM.Compiler.*`, and `Percolator.Verify.*`). -/
private def auditedSdkReachMods : List Name :=
  [ `LeanSVM.CPI
  , `LeanSVM.Ed25519
  , `LeanSVM.Input
  , `LeanSVM.Math
  , `LeanSVM.Runtime
  , `LeanSVM.Sha256
  , `LeanSVM.Token2022
  , `LeanSVM.Types
  , `LeanSVM.Verify.AccountRegion
  , `LeanSVM.Verify.ChainExt
  , `LeanSVM.Verify.CommitLift
  , `LeanSVM.Verify.ConstructiveChainAuto
  , `LeanSVM.Verify.Cpi
  , `LeanSVM.Verify.DoStep
  , `LeanSVM.Verify.HandlerContract
  , `LeanSVM.Verify.HandlerScaffolding
  , `LeanSVM.Verify.Layout
  , `LeanSVM.Verify.Memory
  , `LeanSVM.Verify.MessageLayer
  , `LeanSVM.Verify.Query
  , `LeanSVM.Verify.QueryByte
  , `LeanSVM.Verify.QueryCpiUpdate
  , `LeanSVM.Verify.QueryUpdate
  , `LeanSVM.Verify.Specs
  , `LeanSVM.Verify.TypedAccounts
  , `LeanSVM.Verify.TypedArray
  , `LeanSVM.Verify.TypedArrayExt
  , `LeanSVM.Verify.TypedProgram
  , `LeanSVM.Verify.TypedStruct
  , `LeanSVM.Verify.TypedTrail
  , `LeanSVM.Verify.VerifiedHandler
  , `LeanSVM.Verify.VerifiedCpiHandler
  , `LeanSVM.Verify.World ]

/-- Read-only compiled program & layout modules importable by `Impl/` & `Audit/`. -/
private def allowedProgImportMods : List Name :=
  [ `Percolator.Layout
  , `Percolator.Core.Dispatch ]

/-- Read-only compiled program modules reachable through `Percolator.Core.Dispatch`. -/
private def allowedProgReachMods : List Name :=
  allowedProgImportMods ++
  [ `Percolator.TypedAccounts
  , `Percolator.Core.Kernels
  , `Percolator.Core.SimpleOps
  , `Percolator.Core.VaultOps
  , `Percolator.Core.TradeAndLiqOps ]

private def isAllowedImport (pfx : Name) (dir : String) (imp : Name) : Bool :=
  if isCoreMod imp || auditedSdkImportMods.contains imp || allowedProgImportMods.contains imp then
    true
  else match dir, subDirOf pfx imp with
    | "Impl", some "Impl" => true
    | "Audit", some "Impl" => true
    | "Audit", some "Audit" => true
    | _, _ => false

private def isAllowedReachMod (pfx m : Name) : Bool :=
  isCoreMod m || auditedSdkReachMods.contains m || allowedProgReachMods.contains m ||
    subDirOf pfx m == some "Impl" || subDirOf pfx m == some "Audit"

private def isForbiddenLocalConst (pfx d : Name) : Bool :=
  let u := (privateToUserName? d).getD d
  subDirOf pfx u == some "Proofs" ||
    match nameParts u with
    | "Percolator" :: "Verify" :: _ => true
    | _ => false

/-- Resolve a Lean module name to its source file path, including `.lake/packages/lean-svm/`. -/
def srcPath (m : Name) : System.FilePath :=
  let rel := String.intercalate "/" (m.components.map toString) ++ ".lean"
  match nameParts m with
  | "LeanSVM" :: _ => System.FilePath.mk (".lake/packages/lean-svm/" ++ rel)
  | _ => System.FilePath.mk rel

/-- Accurate per-line code mask: true iff the line contains at least one non-whitespace
    character outside nested block comments and `--` line comments
    (preserving comment tokens inside string literals and handling mixed code/comment lines). -/
def codeMask (src : String) : Array Bool := Id.run do
  let mut out := #[]
  let mut depth : Nat := 0
  for l in src.splitOn "\n" do
    let chars := l.toList.toArray
    let n := chars.size
    let mut i : Nat := 0
    let mut inStr : Bool := false
    let mut hasCode : Bool := false
    while i < n do
      let c := chars[i]!
      let nxt := if i + 1 < n then chars[i + 1]! else '\x00'
      if depth > 0 then
        if c == '/' && nxt == '-' then
          depth := depth + 1
          i := i + 2
        else if c == '-' && nxt == '/' then
          depth := depth - 1
          i := i + 2
        else
          i := i + 1
      else if inStr then
        hasCode := true
        if c == '\\' && i + 1 < n then
          i := i + 2
        else if c == '"' then
          inStr := false
          i := i + 1
        else
          i := i + 1
      else
        if c == '"' then
          inStr := true
          hasCode := true
          i := i + 1
        else if c == '/' && nxt == '-' then
          depth := 1
          i := i + 2
        else if c == '-' && nxt == '-' then
          break
        else
          if !c.isWhitespace then
            hasCode := true
          i := i + 1
    out := out.push hasCode
  return out

def countCode (mask : Array Bool) : Nat :=
  mask.foldl (fun n b => if b then n + 1 else n) 0

private def modOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

/-- Walk all constants reachable from `roots`. For non-theorems this walks BOTH type and value,
    and for theorems it walks BOTH type and value when `thmValues = true` (default for bad-set checks). -/
partial def walkReach (env : Environment) (pfx : Name) (roots : List Name)
    (thmValues : Bool) : NameSet × List (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  let mut bad := []
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let deps := match ci with
        | .thmInfo t => if thmValues then ci.getUsedConstantsAsSet else t.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      for d in deps.toList do
        match modOf env d with
        | some m =>
          if isCoreMod m then pure ()
          else if isAllowedReachMod pfx m then stack := d :: stack
          else bad := (n, d) :: bad
        | none =>
          if isForbiddenLocalConst pfx d then bad := (n, d) :: bad
          else stack := d :: stack
  return (seen, bad)

private partial def rangeOf (n : Name) : CommandElabM (Option (Nat × Nat)) := do
  match ← findDeclarationRanges? n with
  | some r => return some (r.range.pos.line, r.range.endPos.line)
  | none =>
    if n.getPrefix.isAnonymous then return none
    else rangeOf n.getPrefix

private partial def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | e => e

private partial def collectAndExprs (e : Expr) : List Expr :=
  let e' := e.consumeMData
  if e'.isAppOfArity ``And 2 then
    collectAndExprs e'.appFn!.appArg! ++ collectAndExprs e'.appArg!
  else
    [e']

private def lastSeg (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

private def isWitnessName (s : String) : Bool :=
  s.endsWith "NV" || s.endsWith "Witness"

private def fmtRatio (num den : Nat) : String :=
  if den == 0 then "n/a"
  else
    let scaled := (num * 100 + den / 2) / den
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}x"

private def checkWitnessBody (pfx : Name) (w : Name) : CommandElabM (List String) := do
  let env ← getEnv
  let mut errs : List String := []
  match modOf env w with
  | some m =>
    unless subDirOf pfx m == some "Audit" do
      errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} must originate in {pfx}.Audit.* (found in {m})"]
  | none =>
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} has no originating module"]
  match env.find? w with
  | some (.defnInfo d) =>
    let body ← liftTermElabM do
      let b := d.value.consumeMData
      whnf b
    let raw := d.value.consumeMData
    if body.isConstOf ``True || raw.isConstOf ``True then
      errs := errs ++ [s!"WITNESS RULE [{pfx}]: trivial True witness {w}"]
    else
      let isVacFalse ← liftTermElabM do
        match raw with
        | .forallE _ dom _ _ =>
          let d' ← whnf dom
          return d'.isConstOf ``False
        | _ =>
          match body with
          | .forallE _ dom _ _ =>
            let d' ← whnf dom
            return d'.isConstOf ``False
          | _ => return false
      if isVacFalse then
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: vacuous False → witness {w}"]
      else
        let hasEx := raw.getUsedConstantsAsSet.contains ``Exists ||
                     body.getUsedConstantsAsSet.contains ``Exists
        unless hasEx do
          errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} contains no existential (∃)"]
  | _ =>
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: witness {w} must be a definition in {pfx}.Audit.*"]
  return errs

/-- Run all 5 `#247` audit rules on `pfx` and return `(errors, summary)` for both
    enforcement (`#audit_check`) and programmatic negative testing. -/
def collectAuditErrors (pfx : Name) : CommandElabM (List String × String) := do
  let env ← getEnv
  let mut errs : List String := []
  let mods := env.header.moduleNames
  -- (1) Directory import rules
  for i in [0:mods.size] do
    let m := mods[i]!
    match subDirOf pfx m with
    | some "Impl" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Impl" imp.module do
          errs := errs ++ [s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"]
    | some "Audit" =>
      for imp in env.header.moduleData[i]!.imports do
        unless isAllowedImport pfx "Audit" imp.module do
          errs := errs ++ [s!"IMPORT RULE [{pfx}]: {m} imports forbidden module {imp.module}"]
    | _ => pure ()
  -- (2) Reach walk from `<pfx>.Audit.*` AND `AllPromises` (walking theorem values too!)
  let allName := pfx ++ `Audit ++ `AllPromises
  let auditConsts := env.constants.toList.filterMap fun (n, _) =>
    match modOf env n with
    | some m => if subDirOf pfx m == some "Audit" then some n else none
    | none => none
  if auditConsts.isEmpty then
    errs := errs ++ [s!"REACH RULE [{pfx}]: no declarations found under {pfx}.Audit.*"]
  match modOf env allName with
  | some m =>
    unless subDirOf pfx m == some "Audit" do
      errs := errs ++ [s!"REACH RULE [{pfx}]: {allName} must originate in {pfx}.Audit.* (found in {m})"]
  | none =>
    errs := errs ++ [s!"REACH RULE [{pfx}]: {allName} not found in any imported {pfx}.Audit.* module"]
  let roots := allName :: auditConsts
  let (reach, badReach) := walkReach env pfx roots true
  for (a, b) in badReach do
    errs := errs ++ [s!"REACH RULE [{pfx}]: {a} reaches forbidden constant {b}"]
  -- (3) `audit_complete` existence, type equality to `AllPromises`, and axiom whitelist
  let completeName := pfx ++ `Proofs ++ `audit_complete
  match env.find? completeName, env.find? allName with
  | none, _ => errs := errs ++ [s!"AXIOM RULE [{pfx}]: missing {completeName}"]
  | _, none => errs := errs ++ [s!"AXIOM RULE [{pfx}]: missing {allName}"]
  | some ciComp, some _ =>
    let tyOk ← liftTermElabM (isDefEq ciComp.type (mkConst allName))
    unless tyOk do
      errs := errs ++ [s!"AXIOM RULE [{pfx}]: {completeName} does not have type {allName}"]
    let axs ← liftCoreM (collectAxioms completeName)
    let okAx := [``propext, ``Classical.choice, ``Quot.sound]
    let badAx := axs.toList.filter fun a => !okAx.contains a
    unless badAx.isEmpty do
      errs := errs ++ [s!"AXIOM RULE [{pfx}]: {completeName} uses forbidden axioms {badAx}"]
  -- (4) Witness-per-promise check over `AllPromises` conjuncts
  let mut numPromises := 0
  let mut numWitnesses := 0
  match env.find? allName with
  | some (.defnInfo d) =>
    let conjs := collectAndExprs d.value
    let mut headNames : List Name := []
    for c in conjs do
      match (stripForalls c).getAppFn with
      | .const n _ => headNames := headNames ++ [n]
      | _ => errs := errs ++ [s!"WITNESS RULE [{pfx}]: unrecognized conjunct in {allName}"]
    let mut seenHeads : NameSet := {}
    for n in headNames do
      if seenHeads.contains n then
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: duplicate conjunct {n} in {allName}"]
      seenHeads := seenHeads.insert n
    let witNames := headNames.filter fun n => isWitnessName (lastSeg n)
    let promNames := headNames.filter fun n => !isWitnessName (lastSeg n)
    let witSegs := witNames.map lastSeg
    let promSegs := promNames.map lastSeg
    numPromises := promNames.length
    numWitnesses := witNames.length
    if promNames.isEmpty then
      errs := errs ++ [s!"WITNESS RULE [{pfx}]: {allName} contains 0 promise conjuncts"]
    for p in promSegs do
      let hasWit := witSegs.contains (p ++ "NV") || witSegs.contains (p ++ "Witness")
      unless hasWit do
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: promise `{p}` in {allName} lacks paired `{p}NV` or `{p}Witness`"]
    for w in witNames do
      let ws := lastSeg w
      let hasProm := promSegs.any fun p => ws == p ++ "NV" || ws == p ++ "Witness"
      unless hasProm do
        errs := errs ++ [s!"WITNESS RULE [{pfx}]: unpaired witness `{ws}` in {allName}"]
      let wErrs ← checkWitnessBody pfx w
      errs := errs ++ wErrs
  | _ =>
    errs := errs ++ [s!"WITNESS RULE [{pfx}]: {allName} must be a definition bundling promises and witnesses"]
  -- (5) Surface report table (resolving `.lake/packages/lean-svm/` & failing on missing files)
  let mut perDir : Std.HashMap String Nat := {}
  let mut masks : Std.HashMap Name (Array Bool) := {}
  let mut svmLines : Std.HashMap Name (Std.HashSet Nat) := {}
  for n in reach.toList do
    if let some m := modOf env n then
      if auditedSdkReachMods.contains m then
        if let some (a, b) ← rangeOf n then
          let mut s := svmLines.getD m {}
          for l in [a:b+1] do
            s := s.insert l
          svmLines := svmLines.insert m s
  for m in mods do
    let inProgDir := match subDirOf pfx m with
      | some d => ["Impl", "Audit", "Proofs", "Abi"].contains d
      | none => false
    let inSvmReached := svmLines.contains m
    if inProgDir || inSvmReached then
      let fp := srcPath m
      if ← fp.pathExists then
        let src ← IO.FS.readFile fp
        let mask := codeMask src
        masks := masks.insert m mask
        if let some d := subDirOf pfx m then
          perDir := perDir.insert d (perDir.getD d 0 + countCode mask)
      else
        errs := errs ++ [s!"SURFACE RULE [{pfx}]: missing source file {fp} for tracked module {m}"]
  let mut svmAud : Nat := 0
  for (m, s) in svmLines.toList do
    let mask := masks.getD m #[]
    for l in s.toList do
      if mask.getD (l - 1) false then
        svmAud := svmAud + 1
  let implLoc := perDir.getD "Impl" 0
  let audLoc := perDir.getD "Audit" 0
  let proofsLoc := perDir.getD "Proofs" 0
  let abiLoc := perDir.getD "Abi" 0
  let r1 := fmtRatio audLoc implLoc
  let r2 := fmtRatio (implLoc + audLoc) implLoc
  let summary :=
    s!"AUDIT_SURFACE[{pfx}]: Impl={implLoc} Audit={audLoc} SvmAud={svmAud} " ++
    s!"Proofs={proofsLoc} Abi={abiLoc} Audit/Impl={r1} (Impl+Audit)/Impl={r2} " ++
    s!"promises={numPromises}/{numWitnesses}"
  return (errs, summary)

def runAudit (pfx : Name) (strict : Bool) : CommandElabM Unit := do
  let (errs, summary) ← collectAuditErrors pfx
  for e in errs do
    if strict then logError e else logWarning e
  logInfo summary

elab "#audit_check " pfx:ident : command =>
  runAudit pfx.getId true

elab "#audit_report " pfx:ident : command =>
  runAudit pfx.getId false

/-! ### Negative Self-Tests: Rules 1, 2 (Imported Def + Thm Leak), 3, 4 & `codeMask` -/

#eval show CommandElabM Unit from do
  -- (A) `codeMask` mixed code + comment tests
  let sample := String.intercalate "\n"
    [ "-- pure comment"
    , "def x := 1 -- trailing comment"
    , "/- block comment -/"
    , "/- block -/ def y := 2"
    , "def z := \"-- not a comment\""
    , "/- multi"
    , "   nested /- inner -/ still comment"
    , "   end -/ def w := 3" ]
  let expected := #[false, true, false, true, true, false, false, true]
  let got := codeMask sample
  unless got == expected do
    throwError s!"codeMask self-test FAILED: expected {expected}, got {got}"
  -- (B) Imported-module negative fixture covering Rules 1, 2 (def & thm), 3, and 4
  let (errs, _) ← collectAuditErrors `Percolator.AuditCheckerNeg
  let hasSub (sub : String) : Bool :=
    errs.any fun e => (e.splitOn sub).length > 1
  let required :=
    [ ("Rule 1 (forbidden import)", "IMPORT RULE")
    , ("Rule 2a (imported def proof leak)", "leakyDef reaches forbidden constant")
    , ("Rule 2b (imported thm-value proof leak)", "leakyThm reaches forbidden constant")
    , ("Rule 3 (wrong audit_complete type)", "does not have type")
    , ("Rule 4a (missing witness)", "lacks paired")
    , ("Rule 4b (trivial True witness)", "trivial True witness")
    , ("Rule 4c (vacuous False → witness)", "vacuous False")
    , ("Rule 4d (non-∃ witness)", "contains no existential") ]
  for (label, pat) in required do
    unless hasSub pat do
      throwError s!"AuditChecker negative test FAILED for {label} (missing `{pat}` in {errs})"

end Percolator.AuditChecker
