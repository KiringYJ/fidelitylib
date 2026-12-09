/-
Copyright (c) 2026 FidelityLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FidelityLib contributors
-/
import Lake.CLI.Main

/-!
# Tracked Lean source inventory

Run `lake env lean --run scripts/priority_independence_inventory.lean` to emit a JSON
inventory of the tracked Lean sources. The inventory identifies direct Lake targets for
each source. It does not infer transitive imports of individual targets.

Nested Lake configurations are loaded without resolving their dependencies. If a
configuration cannot be loaded, its tracked sources still appear under its package
directory, with a note explaining that their targets could not be resolved.
-/

open Lake Lean System

private structure PackageScope where
  path : String
  package? : Option Package

private structure Route where
  moduleName : String
  targetName : String

private def isLakeConfig (path : String) : Bool :=
  let name := (path.splitOn "/").getLast!
  name == "lakefile.lean" || name == "lakefile.toml"

private def trackedPaths (root : FilePath) : IO (Array String) := do
  let stdout ← IO.Process.run {
    cmd := "git"
    args := #["ls-files", "-z", "--deduplicate", "--", "*.lean", "lakefile.toml", "*/lakefile.toml"]
    cwd := some root
  }
  return (stdout.splitOn (String.singleton '\x00')).toArray.filter (! ·.isEmpty)

private def packageScopes (cfg : LoadConfig) (root : Package)
    (paths : Array String) : IO (Array PackageScope) := do
  let mut scopes : Array PackageScope := #[⟨".", some root⟩]
  for path in paths do
    if !isLakeConfig path then
      continue
    let components := path.splitOn "/"
    let dir := "/".intercalate components.dropLast
    if dir.isEmpty || scopes.any (·.path == dir) then
      continue
    let configName := components.getLast!
    let pkgDir := (root.dir / FilePath.mk dir).normalize
    let nested := {
      cfg with
        wsDir := pkgDir
        pkgDir := pkgDir
        relConfigFile := FilePath.mk configName
        configFile := pkgDir / FilePath.mk configName
    }
    let some ws ← (loadWorkspaceRoot nested).toBaseIO
      | scopes := scopes.push ⟨dir, none⟩
        continue
    scopes := scopes.push ⟨dir, some ws.root⟩
  return scopes.qsort (fun a b => a.path.length > b.path.length)

private def sourceRoutes (pkg : Package) (path : FilePath) : Array Route := Id.run do
  let mut routes := #[]
  for exe in pkg.leanExes do
    if exe.root.leanFile.normalize == path then
      routes := routes.push ⟨exe.root.name.toString (escape := false),
        exe.name.toString (escape := false)⟩
  for lib in pkg.leanLibs.reverse do
    if let some mod := lib.findModuleBySrc? path then
      if mod.leanFile.normalize == path then
        routes := routes.push ⟨mod.name.toString (escape := false),
          lib.name.toString (escape := false)⟩
  return routes

private def inventoryEntry (root : Package) (scopes : Array PackageScope) (path : String) : Json :=
  let scope := (scopes.find? fun scope => path.startsWith (scope.path ++ "/"))
    |>.getD ⟨".", some root⟩
  let matching := scope.package?.map (sourceRoutes · ((root.dir / FilePath.mk path).normalize))
    |>.getD #[]
  let route? := matching[0]?
  let invocation :=
    if isLakeConfig path then "lake-config"
    else if scope.path != "." then "nested-lake"
    else if route?.isSome then "lake-module"
    else "standalone"
  let note? :=
    if isLakeConfig path then none
    else if scope.package?.isNone then some "The nested Lake configuration could not be loaded."
    else if scope.path != "." && route?.isNone then
      some "The nested Lake configuration has no buildable target for this file."
    else if matching.any (fun route => some route.moduleName != route?.map (·.moduleName)) then
      some "This file is buildable under more than one module name."
    else none
  Json.mkObj [
    ("path", toJson path),
    ("package", toJson scope.path),
    ("module", toJson (route?.map (·.moduleName))),
    ("targets", toJson (matching.map (·.targetName))),
    ("invocation", toJson invocation),
    ("note", toJson note?)
  ]

private def emitInventory : IO Unit := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let cfg ← MonadError.runEIO <| mkLoadConfig {elanInstall?, leanInstall?, lakeInstall?}
  let some ws ← (loadWorkspace cfg).toBaseIO
    | throw <| IO.userError "failed to load the root Lake workspace"
  let root := ws.root
  let paths ← trackedPaths root.dir
  let scopes ← packageScopes cfg root paths
  let files := paths.filter (·.endsWith ".lean")
    |>.map (inventoryEntry root scopes)
  IO.println <| (Json.mkObj [("schema_version", toJson (1 : Nat)), ("files", .arr files)]).compress

/-- Emit the tracked Lean source inventory for the current Lake workspace. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--with-native-lake"] then
    emitInventory
    return 0
  unless args.isEmpty do
    throw <| IO.userError "the inventory takes no arguments"
  -- The interpreter must load Lake's native symbols at startup to evaluate Lake configurations.
  let (_, _, some lakeInstall) ← findInstall?
    | throw <| IO.userError "failed to locate the Lake installation"
  let lean ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := lean.toString
    args := #[s!"--load-dynlib={lakeInstall.sharedLib}", "--run",
      "scripts/priority_independence_inventory.lean", "--with-native-lake"]
  }
  child.wait
