import Lake
import Lake.Load.Workspace
import Lake.Load.Resolve

/-!
Resolve a closed set of source files with Lake. This program runs **only** in the build
sandbox. Its output is untrusted. The parent validates all paths and compiler options, builds
each module from source, and checks the actual module closure in a different process.
-/

open Lake Lean System

private def packageName (p : Package) := p.baseName.toString (escape := false)

private def dependency (d : Dependency) : Json :=
  let fields := match d.src? with
    | some (.path dir false) => [("path", toJson dir.toString)]
    | some (.git url rev none) => [("url", toJson url), ("revision", toJson rev)]
    | _ => []
  Json.mkObj (("name", toJson (d.name.toString (escape := false))) :: fields)

private def resolve (ws : Workspace) (target : Name) : IO Json := do
  let localPackages := ws.packages.filter fun p => p.dir.toString.startsWith "/sources/"
  let mut modules := #[]
  let mut todo := [target]
  let mut seen : NameSet := {}
  while let m :: tail := todo do
    todo := tail
    if seen.contains m then continue
    seen := seen.insert m
    let owners := localPackages.flatMap fun p =>
      p.leanLibs.filterMap (·.findModule? m)
    if owners.isEmpty then
      if m == target then throw <| IO.userError s!"no project library owns {m}"
      -- The caller checks other imports against the provisioned search path.
      continue
    let #[mod] := owners
      | throw <| IO.userError s!"ambiguous module ownership for {m}"
    if m == target && !mod.pkg.isRoot then
      throw <| IO.userError s!"{m} belongs to a dependency"
    unless mod.leanArgs.isEmpty && mod.weakLeanArgs.isEmpty && mod.lib.plugins.isEmpty && mod.lib.dynlibs.isEmpty do
      throw <| IO.userError s!"unsupported compiler flags or native plugins for {m}"
    let path := mod.leanFile
    unless ← path.pathExists do throw <| IO.userError s!"missing source for {m} at {path}"
    let header ← Lean.parseImports' (← IO.FS.readFile path) path.toString
    let imports := header.imports.map (·.module)
    todo := imports.toList ++ todo
    modules := modules.push <| Json.mkObj [
      ("module", toJson m), ("package", toJson (packageName mod.pkg)),
      ("source", toJson mod.relLeanFile.toString), ("imports", toJson imports),
      ("options", toJson mod.leanOptions)]
  let packages := localPackages.map fun p => Json.mkObj [
    ("name", toJson (packageName p)), ("declared", toJson (p.origName.toString (escape := false))),
    ("dependencies", toJson (p.depConfigs.map dependency))]
  return Json.mkObj [("packages", toJson packages), ("modules", toJson modules)]

def main (args : List String) : IO Unit := do
  let [target] := args | throw <| IO.userError "expected one module name"
  let (_, some lean, some lake) ← findInstall?
    | throw <| IO.userError "Lean or Lake is unavailable"
  let lakeEnv ← IO.ofExcept (← (Lake.Env.compute lake lean none (some true)).toBaseIO)
  let wsDir ← IO.currentDir
  let manifest ← Manifest.load (wsDir / "lake-manifest.json")
  -- Override locations only. Never fetch a package, run a post-update hook or reuse a
  -- compiled configuration from the consumer.
  let overrides := (← Manifest.load "/locations.json").packages
  let some root ← (loadWorkspaceRoot {lakeEnv, wsDir, reconfigure := true}).toBaseIO
    | throw <| IO.userError "cannot load the project Lake configuration"
  let some ws ← (root.materializeDeps manifest {} true overrides).toBaseIO
    | throw <| IO.userError "cannot resolve the project's Lake dependencies"
  IO.FS.writeFile "/out/plan.json" (← resolve ws target.toName).compress
