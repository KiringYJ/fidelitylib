/-
Copyright (c) 2026 FidelityLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FidelityLib contributors
-/
module

import Lake.Build.Module
import Lake.Build.Run
import Lake.CLI.Main
import all Lake.Load.Resolve
import Lake.Load.Workspace
import Lake.Util.Git
import Lean.Compiler.Options
import Lean.Elab.Import
import Lean.Util.Path

/-!
# Tracked Lean source inventory

Run `python scripts/priority_independence_audit.py --inventory-only` to emit a JSON
inventory of the tracked Lean sources. The runner loads the pinned Lake native library before
starting this interpreter script. The inventory identifies direct Lake targets for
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
    let pkgDir := (root.dir / FilePath.mk dir).normalize
    let nested := {
      cfg with
        wsDir := pkgDir
        pkgDir := pkgDir
        relConfigFile := FilePath.mk "lakefile"
        configFile := pkgDir / FilePath.mk "lakefile"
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

private def readLoadConfig : IO LoadConfig := do
  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  MonadError.runEIO <| mkLoadConfig {elanInstall?, leanInstall?, lakeInstall?}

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
    ("targets", toJson (matching.toList.map (·.targetName)).eraseDups),
    ("invocation", toJson invocation),
    ("note", toJson note?)
  ]

private def emitInventory : IO Unit := do
  let cfg ← readLoadConfig
  let some ws ← (loadWorkspaceRoot cfg).toBaseIO
    | throw <| IO.userError "failed to load the root Lake workspace"
  let root := ws.root
  let paths ← trackedPaths root.dir
  let scopes ← packageScopes cfg root paths
  let files := paths.filter (·.endsWith ".lean")
    |>.map (inventoryEntry root scopes)
  IO.println <| (Json.mkObj [("schema_version", toJson (1 : Nat)), ("files", .arr files)]).compress

/-- Inspect a native module in the current Lake package without loading its dependencies. -/
private def describeModule (source : String) : IO Unit := do
  let cfg ← readLoadConfig
  let some ws ← (loadWorkspaceRoot cfg).toBaseIO
    | throw <| IO.userError "failed to load the owning Lake package configuration"
  let pkg := ws.root
  let path := (pkg.dir / FilePath.mk source).normalize
  let routes := sourceRoutes pkg path
  let some route := routes[0]?
    | throw <| IO.userError s!"no Lake target includes {source}"
  if routes.any (·.moduleName != route.moduleName) then
    throw <| IO.userError s!"conflicting Lake module names for {source}"
  IO.println <| (Json.mkObj [
    ("directory", toJson pkg.dir.toString), ("config", toJson pkg.configFile.toString),
    ("manifest", toJson pkg.manifestFile.toString), ("package", toJson pkg.id?),
    ("module", toJson route.moduleName), ("dependency_count", toJson pkg.depConfigs.size),
    ("targets", toJson (routes.toList.map (·.targetName)).eraseDups)]).compress

-- Validate the locked source before considering explicit Lake package overrides.
private def checkLockedSource (ws : Workspace) (owner : Package) (dep : Dependency)
    (entry : PackageEntry) : LoggerIO Unit := do
  let stale what := s!"manifest out of date: {what} of dependency '{dep.name}' changed"
  unless dep.scope.isEmpty || dep.scope == entry.scope do
    error (stale "registry scope")
  match dep.src?, entry.src with
  | some (.path dir), .path lockedDir =>
    let declared ← resolvePath? (owner.dir / dir)
    let locked ← resolvePath? (ws.dir / lockedDir)
    unless declared.isSome && declared == locked do error (stale "local path")
  | some (.git url rev subDir), .git lockedUrl _ lockedRev lockedSubDir =>
    unless url == lockedUrl do error (stale "Git URL")
    unless rev == lockedRev do error (stale "requested Git revision")
    unless (subDir.getD ".").normalize == (lockedSubDir.getD ".").normalize do
      error (stale "Git subdirectory")
  | none, .git _ _ lockedRev _ =>
    match dep.version with
    | .none => pure ()
    | .git rev => unless lockedRev == some rev do error (stale "requested registry Git revision")
    | .ver _ => error s!"dependency {dep.name} has an unverified registry version constraint"
  | _, _ => error (stale "source kind")

-- Resolve only workspaces whose dependencies are already checked out at the pinned revisions.
private def loadExistingWorkspace (cfg : LoadConfig) : LoggerIO Workspace := do
  let cfg := {cfg with lakeEnv.noCache := true}
  let ws ← loadWorkspaceRoot cfg
  if ws.root.depConfigs.isEmpty then return ws
  let some manifest ← Manifest.load? ws.manifestFile
    | error "the owning Lake package has dependencies but no resolved manifest"
  if let some packagesDir := manifest.packagesDir? then
    unless packagesDir.normalize == ws.relPkgsDir.normalize do
      error "manifest out of date: the Lake packages directory changed"
  let overrides ← Manifest.tryLoadEntries ws.packageOverridesFile
  let insertEntry (entries : NameMap PackageEntry) (entry : PackageEntry) :=
    entries.insert entry.name entry
  let locked := manifest.packages.foldl insertEntry {}
  let entries := overrides.foldl insertEntry locked
  let pkgsDir := manifest.packagesDir?.getD ws.relPkgsDir
  let resolve (owner : Package) (dependency : Dependency) (_ : Workspace) : LoggerIO MaterializedDep := do
    let some lockedEntry := locked.find? dependency.name
      | error s!"dependency {dependency.name} is missing from the owning Lake manifest"
    checkLockedSource ws owner dependency lockedEntry
    let some entry := entries.find? dependency.name
      | error s!"dependency {dependency.name} is missing from the effective Lake manifest"
    let (relativeDir, remoteUrl) ← match entry.src with
      | .path dir => pure (dir, "")
      | .git url revision _ subDir? => do
        let checkout := pkgsDir / entry.dirName
        unless (← (ws.dir / checkout / ".git").pathExists) do
          error s!"dependency {dependency.name} has no existing checkout"
        -- Inspect the checkout itself without inheriting Git's temporary command configuration.
        let head ← IO.Process.output {
          cmd := "git"
          args := #["rev-parse", "--verify", "HEAD"]
          cwd := some (ws.dir / checkout)
          env := #[ ("GIT_CONFIG_COUNT", none), ("GIT_CONFIG_PARAMETERS", none),
            ("GIT_DIR", none), ("GIT_WORK_TREE", none) ]
        }
        unless head.exitCode == 0 && head.stdout.trimAscii.toString == revision do
          error s!"dependency {dependency.name} is unavailable at its pinned revision"
        pure (subDir?.elim checkout (checkout / ·), Git.filterUrl? url |>.getD "")
    let some pkgDir ← resolvePath? (ws.dir / relativeDir)
      | error s!"dependency {dependency.name} has no existing package directory"
    let manifest? ← match entry.manifestFile? with
      | some file => Manifest.load (pkgDir / file) |>.toBaseIO
      | none => pure (.error (.noFileOrDirectory "" 0 ""))
    return {pkgDir, relPkgDir := relativeDir, remoteUrl, manifest?, manifestEntry := entry}
  ws.resolveDepsCore resolve ws.root.wsIdx ws.wsIdx_root_lt ws.packages.size ws.wsIdx_root_lt
    cfg.leanOpts cfg.reconfigure

private def existingWorkspace : IO Workspace := do
  let cfg ← readLoadConfig
  let some ws ← (loadExistingWorkspace cfg).toBaseIO
    | throw <| IO.userError "could not load the existing Lake workspace"
  return ws

-- A plain `lake env lean --run` uses Lean's module-name inference, CLI options and
-- search path. Lake's external editor setup is used for the warm check only.
private def standaloneRunSetup (ws : Workspace) (source : String) (warm : ModuleSetup) :
    IO (ModuleSetup × Json) := do
  if warm.name != `_unknown || warm.package?.isSome then
    throw <| IO.userError "the standalone source now belongs to a Lake module"
  let input ← IO.FS.readFile source
  if input.startsWith "#lang" then throw <| IO.userError "standalone #lang dispatch is unsupported"
  let inputCtx := Parser.mkInputContext input source
  let (header, _, messages) ← Parser.parseHeader inputCtx
  let header : Elab.HeaderSyntax := header
  if messages.hasErrors || header.isModule then
    throw <| IO.userError "expected a plain standalone Lean header"

  let sysroot := ws.lakeEnv.lean.sysroot
  let builtin ← getLibDir sysroot
  Lean.searchPathRef.set (ws.augmentedLeanPath ++ [builtin])
  let original ← IO.Process.output {
    cmd := ws.lakeEnv.lean.lean.toString
    args := #["--deps", source]
    env := ws.augmentedEnvVars
  }
  if original.exitCode != 0 then
    throw <| IO.userError ("standalone lean --deps failed:\n" ++ original.stderr)
  let reported := (original.stdout.splitOn "\n").map (·.trimAscii.toString) |>.filter (! ·.isEmpty)
  let direct ← header.imports.mapM fun imp => (·.toString) <$> findOLean imp.module
  if direct.toList != reported then
    throw <| IO.userError "standalone import paths differ from stock lean --deps"

  let opts := Compiler.compiler.postponeCompile.set {} false
  let opts := Elab.async.set (internal.cmdlineSnapshots.set opts true) true
  let some options := LeanOptions.fromOptions? opts
    | throw <| IO.userError "could not record the stock Lean frontend options"
  let env ← importModules header.imports opts
  if env.header.moduleNames.size != env.header.moduleData.size then
    throw <| IO.userError "expected complete standalone import data"
  let builtinRoot ← IO.FS.realPath builtin
  let builtinPrefix := builtinRoot.normalize.toString ++ FilePath.pathSeparator.toString
  let mut importArts := mkNameMap ImportArtifacts
  let mut compilerImports := #[]
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    let file ← findOLean name
    let olean := if data.isModule then
      #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
    else #[file]
    let irSig := file.withExtension "ir.sig"
    let ir := if ← irSig.pathExists then #[irSig, file.withExtension "ir"] else #[]
    let actual := ImportArtifacts.ofArrays #[olean, ir]
    let resolved ← IO.FS.realPath file
    if builtinPrefix.isPrefixOf resolved.normalize.toString then
      compilerImports := compilerImports ++ (olean ++ ir).map (·.toString)
    else
      let some expected := warm.importArts.find? name
        | throw <| IO.userError s!"standalone import {name} has no verified warm Lake artifact"
      unless (olean ++ ir).all (fun file => expected.toArrays.any (·.contains file)) do
        throw <| IO.userError s!"standalone import {name} differs from the verified warm Lake artifacts"
      importArts := importArts.insert name actual
  let name ← moduleNameOfFileName source none
  return ({name, options, importArts}, Json.mkObj [
    ("direct_imports", toJson direct), ("compiler_imports", toJson compilerImports),
    ("module", toJson name)])

private def emitSetup (source : String) (standalone := false) : IO Unit := do
  let ws ← existingWorkspace
  -- Use Lake's normalized workspace spelling for the module lookup on Windows.
  let path := (ws.dir / FilePath.mk source).normalize
  let warm ← ws.runBuild (cfg := {noBuild := true, out := .stderr}) do
    setupServerModule source path none
  let (setup, evidence) ← if standalone then standaloneRunSetup ws source warm else pure (warm, Json.null)
  let mut inputs := #[]
  for pkg in ws.packages do
    inputs := inputs.push pkg.configFile.toString
    if ← pkg.manifestFile.pathExists then
      inputs := inputs.push pkg.manifestFile.toString
  if ← ws.packageOverridesFile.pathExists then
    inputs := inputs.push ws.packageOverridesFile.toString
  let version ← IO.Process.output {cmd := ws.lakeEnv.lean.lean.toString, args := #["--version"]}
  unless version.exitCode == 0 do throw <| IO.userError "could not identify the Lake compiler"
  IO.println <| (Json.mkObj [("setup", toJson setup), ("configuration", toJson inputs),
    ("lean_version", toJson version.stdout.trimAscii.toString), ("standalone_evidence", evidence)]).compress

private def runInExistingWorkspace (args : List String) : IO UInt32 := do
  let ws ← existingWorkspace
  let child ← IO.Process.spawn {
    cmd := ws.lakeEnv.lean.lean.toString
    args := args.toArray
    env := ws.augmentedEnvVars
  }
  child.wait

-- Initialize the pinned interpreter's Lake configuration support before reading a nested TOML file.
-- The bootstrap reads the root configuration only and the owning workspace is loaded separately.
private def initializeLake (root : FilePath) : IO Unit := do
  let cfg ← readLoadConfig
  let cfg := { cfg with
    wsDir := root
    pkgDir := root
    configFile := root / "lakefile" }
  let some _ ← (loadWorkspaceRoot cfg).toBaseIO
    | throw <| IO.userError "could not initialize the pinned Lake configuration loader"

/-- Emit the tracked Lean source inventory for the current Lake workspace. -/
public def main (args : List String) : IO UInt32 := do
  let args ← match args with
    | "--bootstrap" :: root :: args => do
      initializeLake (FilePath.mk root)
      pure args
    | args => pure args
  if args.isEmpty then
    emitInventory
    return 0
  if let ["--describe-module", source] := args then
    describeModule source
    return 0
  if let ["--setup-existing", source] := args then
    emitSetup source
    return 0
  if let ["--setup-standalone-run", source] := args then
    emitSetup source true
    return 0
  if let "--run-existing" :: leanArgs := args then
    return ← runInExistingWorkspace leanArgs
  throw <| IO.userError "invalid inventory or existing-workspace invocation"
