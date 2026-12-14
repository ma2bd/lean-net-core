import NetCore
import NetCoreSpec
import Lean.Util.CollectAxioms
import Lean.CoreM
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr

/-!
# Proof-Axiom, Runtime TCB Allowlist, and Import-Purity Audit (`Audit.lean`)

Checks three independent gates over the compiled `NetCore` + `NetCoreSpec` environment:
1. **Gate 1 — Proof Axioms:**
   - Every declaration in `NetCore.Spec.*` depends on no axiom beyond
     `propext`, `Classical.choice`, and `Quot.sound`.
   - No declaration anywhere in `NetCore.*` uses `sorryAx`, `Lean.ofReduceBool`,
     `Lean.trustCompiler`, or any custom `axiom`.
2. **Gate 2 — Runtime TCB Allowlist (`TCB.allowlist`):**
   - Walks every non-`Init`/`Std`/`Lean` declaration in runtime `NetCore.*`,
     recording every `@[extern]`, `@[implemented_by]`, `opaque`, `partial`, `unsafe`,
     and custom `axiom`.
   - Compares the sorted set **exactly** against `TCB.allowlist` (zero unapproved, zero stale).
3. **Gate 3 — Spec / Runtime & Zero-`libLean` Import-Graph Boundary Purity:**
   - Verifies that `NetCoreSpec` does NOT transitively import `NetCore.FFI` (or any FFI runtime module).
   - Verifies that runtime `NetCore` does NOT transitively import any `NetCore.Spec.*` module.
   - Verifies that runtime `NetCore` does NOT transitively import ANY `Lean.*` module
     (zero `libLean` linkage).

Run after building with: `lake env lean Audit.lean`
-/

open Lean

/-- The axioms allowed in pure specifications and proofs (`NetCore.Spec.*`). -/
def allowedProofAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Forbidden axioms anywhere in the development. -/
def forbiddenAnywhere : List Name := [``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

def moduleOf (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some idx => some env.header.moduleNames[idx.toNat]!
  | none => none

def isStdRoot (n : Name) : Bool :=
  let r := n.getRoot
  r == `Init || r == `Std || r == `Lean || r == `IO || r == `System || r == `Lake

def loadAllowlist (path : System.FilePath) : IO (Array String) := do
  let text ← IO.FS.readFile path
  let lines := text.splitOn "\n"
    |>.map String.trimAscii
    |>.map (fun s => s.toString)
    |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  return lines.toArray.qsort (· < ·)

#eval show CoreM Unit from do
  let env ← getEnv

  -- =========================================================================
  -- Gate 1: Proof-Axiom Audit over NetCore.*
  -- =========================================================================
  let mut checkedSpec := 0
  let mut checkedAll := 0
  let mut badSpec : Array (Name × Array Name) := #[]
  let mut badAny : Array (Name × Array Name) := #[]
  let mut runtimeRoots : List Name := []

  for (c, _) in env.constants.map₁.toList do
    if c.isInternal then continue
    let some m := moduleOf env c | continue
    let inProject := (`NetCore).isPrefixOf m || m == `NetCoreSpec
    if !inProject then continue
    checkedAll := checkedAll + 1
    let axioms ← collectAxioms c
    let badA := axioms.filter fun a => forbiddenAnywhere.contains a
    if !badA.isEmpty then
      badAny := badAny.push (c, badA)
    if (`NetCore.Spec).isPrefixOf m || m == `NetCoreSpec then
      checkedSpec := checkedSpec + 1
      let badS := axioms.filter fun a => !allowedProofAxioms.contains a
      if !badS.isEmpty then
        badSpec := badSpec.push (c, badS)
    else
      runtimeRoots := c :: runtimeRoots

  if !badSpec.isEmpty || !badAny.isEmpty then
    for (c, ax) in badAny do
      IO.eprintln s!"axiom audit (forbidden): {c} depends on {ax}"
    for (c, ax) in badSpec do
      IO.eprintln s!"axiom audit (NetCore.Spec): {c} depends on {ax}"
    throwError s!"axiom audit failed: {badAny.size} forbidden, {badSpec.size} spec violations"

  -- =========================================================================
  -- Gate 2: Runtime TCB Allowlist Walk over all NetCore runtime declarations
  -- =========================================================================
  let mut visited : NameSet := {}
  let mut queue : List Name := runtimeRoots
  let mut discovered : Array String := #[]
  let mut hardErrors : Array String := #[]

  while !queue.isEmpty do
    let name :: rest := queue | break
    queue := rest
    if visited.contains name then continue
    visited := visited.insert name
    if isStdRoot name then continue
    let some info := env.find? name | continue
    let some m := moduleOf env name | continue
    if !((`NetCore).isPrefixOf m) || (`NetCore.Spec).isPrefixOf m then continue

    if isExtern env name then
      discovered := discovered.push s!"extern {name}"
    else if let some impl := Compiler.getImplementedBy? env name then
      let isCompilerCtorIdx := name.toString.endsWith ".ctorIdx" && impl == name ++ `_impl
      if !isCompilerCtorIdx then
        if impl.toString.endsWith "._unsafe_rec" then
          discovered := discovered.push s!"partial {name}"
        else
          discovered := discovered.push s!"implemented_by {name} -> {impl}"
    else
      match info with
      | .axiomInfo _ =>
        hardErrors := hardErrors.push s!"custom axiom: {name}"
      | .opaqueInfo _ =>
        if env.contains (name ++ `_unsafe_rec) then
          discovered := discovered.push s!"partial {name}"
        else
          discovered := discovered.push s!"opaque {name}"
      | _ =>
        if info.isUnsafe && !name.toString.endsWith "._unsafe_rec" then
          hardErrors := hardErrors.push s!"unsafe decl: {name}"

    for dep in info.type.getUsedConstants do
      if !visited.contains dep then queue := dep :: queue
    if let some val := info.value? then
      for dep in val.getUsedConstants do
        if !visited.contains dep then queue := dep :: queue

  if !hardErrors.isEmpty then
    for e in hardErrors do IO.eprintln s!"runtime TCB audit (forbidden): {e}"
    throwError s!"runtime TCB audit failed with {hardErrors.size} forbidden declarations"

  let sortedDiscovered := discovered.qsort (· < ·)
  let allowlistPath : System.FilePath := "TCB.allowlist"
  if !(← allowlistPath.pathExists) then
    IO.println "=== Discovered Runtime TCB Entries ==="
    for entry in sortedDiscovered do
      IO.println entry
    throwError "TCB.allowlist not found; create TCB.allowlist with the approved entries above"

  let allowed ← loadAllowlist allowlistPath
  let unapproved := sortedDiscovered.filter fun e => !allowed.contains e
  let stale := allowed.filter fun e => !sortedDiscovered.contains e

  if !unapproved.isEmpty || !stale.isEmpty then
    for e in unapproved do
      IO.eprintln s!"runtime TCB audit (UNAPPROVED): {e}"
    for e in stale do
      IO.eprintln s!"runtime TCB audit (STALE in TCB.allowlist): {e}"
    throwError s!"runtime TCB audit failed: {unapproved.size} unapproved, {stale.size} stale entries"

  -- =========================================================================
  -- Gate 3: Spec / Runtime & Zero-libLean Import-Graph Boundary Purity
  -- =========================================================================
  let mdata := env.header.moduleData
  let mnames := env.header.moduleNames
  let mut idxOf : Std.HashMap Name Nat := {}
  for h : i in [0:mnames.size] do
    idxOf := idxOf.insert mnames[i] i

  let transitiveImports (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut stack : List Name := [root]
    while !stack.isEmpty do
      let cur :: rest := stack | break
      stack := rest
      if seen.contains cur then continue
      seen := seen.insert cur
      if let some i := idxOf[cur]? then
        if h : i < mdata.size then
          for imp in mdata[i].imports do
            if !seen.contains imp.module then
              stack := imp.module :: stack
    return seen

  let specDeps := transitiveImports `NetCoreSpec
  if specDeps.contains `NetCore.FFI then
    throwError "boundary purity audit failed: `NetCoreSpec` transitively imports `NetCore.FFI` (@[extern])"

  let runtimeDeps := transitiveImports `NetCore
  let leakedSpecs := runtimeDeps.toList.filter fun m => (`NetCore.Spec).isPrefixOf m || m == `NetCoreSpec
  if !leakedSpecs.isEmpty then
    throwError s!"boundary purity audit failed: runtime root `NetCore` imports proof modules {leakedSpecs}"

  let leakedLean := runtimeDeps.toList.filter fun m => m.getRoot == `Lean
  if !leakedLean.isEmpty then
    throwError s!"boundary purity audit failed: runtime root `NetCore` imports `Lean.*` modules {leakedLean}"

  IO.println s!"axiom audit: {checkedAll} NetCore declarations (0 sorry/unsafe/custom-axiom), {checkedSpec} NetCore.Spec declarations (none beyond {allowedProofAxioms})"
  IO.println s!"runtime TCB audit: {sortedDiscovered.size} entries match TCB.allowlist exactly (0 unapproved, 0 stale)"
  IO.println "boundary purity audit: `NetCoreSpec` has 0 `NetCore.FFI` imports; runtime `NetCore` has 0 `NetCore.Spec` and 0 `Lean.*` imports"
