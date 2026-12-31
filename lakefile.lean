import Lake
open Lake DSL System

/-! `lake build` builds every Lean file of the repository: this package (the con-leche port, its scripts, the sources
of the certificates) and then the package of the new core, `newcore/`.  The new core stays a package of its own because
it needs other versions of con-leche and Flapjack, and Lean modules of one name cannot be there twice in one build.

Parts: `lake build ConPanqueque` or `ConPanquequeCode` (the port), `lake build newcore` (the new core).
`scripts/check_lean_files.py` checks that no Lean file is left out. -/

package «con-panqueque» where
  version := v!"0.1.0"
  -- Our files are not module-system files, though Mathlib is.
  allowNonModules := true

require «con-leche» from "deps" / "con-leche"
require Flapjack from "deps" / "flapjack"

/-- The con-leche port without its code table. -/
lean_lib ConPanqueque

/-- The concrete code table and the proofs that it meets every code assumption, up to the end theorems. -/
lean_lib ConPanquequeCode where
  roots := #[`ConPanqueque.Code.Top, `ConPanqueque.Code.Layout, `ConPanqueque.Start.Boot,
    `ConPanqueque.Start.Stores, `ConPanqueque.Start.Empty, `ConPanqueque.Start.InitSR,
    `ConPanqueque.Start.InitCtx, `ConPanqueque.Start.PinName, `ConPanqueque.Start.PinList,
    `ConPanqueque.Start.PinCtx, `ConPanqueque.Start.PinPhase, `ConPanqueque.Start.Main,
    `ConPanqueque.Start.Model, `ConPanqueque.Pipeline.Ext, `ConPanqueque.Pipeline.Prepare,
    `ConPanqueque.Pipeline.NameInj, `ConPanqueque.Start.Forbid, `ConPanqueque.Start.Names,
    `ConPanqueque.Start.Rest2, `ConPanqueque.Start.Main3, `ConPanqueque.Start.Main4,
    `ConPanqueque.Code.Pool, `ConPanqueque.Prelude.PoolPost, `ConPanqueque.Start.MainPool,
    `ConPanqueque.Start.PoolTop]

/-- Every module of the port: whatever is in `ConPanqueque/`. -/
@[default_target]
lean_lib ConPanquequeAll where
  roots := #[`ConPanqueque]
  globs := #[.andSubmodules `ConPanqueque]

/-- `scripts/*.lean`.  `Emit` and `EmitPool` write `pancake/checker.pnk` and `pancake/checker_pool.pnk`. -/
@[default_target]
lean_lib Scripts where
  srcDir := "scripts"
  roots := #[`Emit, `EmitPool, `CheckPinDumps, `CodeScan, `ScanImplicitFields]

/-- The proofs behind the certificates of the new core's program (`pancake/nm/tools/pins/README.md`). -/
@[default_target]
lean_lib PinSources where
  srcDir := "pancake/nm/tools/pins"
  roots := #[`Short_new]

-- con-ron's Lean twin of the checker and its Theorem 1 (the twin refines con-leche), built from the `deps/con-ron`
-- submodule. They depend on con-leche only (no Aeneas, no Mathlib).
lean_lib ConRonArena where
  srcDir := "deps/con-ron/proof"
  roots := #[`ConRon.Arena]

lean_lib ConRonBridge where
  srcDir := "deps/con-ron/proof"
  roots := #[`ConRon.Bridge]
  globs := #[.andSubmodules `ConRon.Bridge]

/-- Lake in `newcore/`: the generated files, then every module there.  Its messages go straight to the terminal. -/
def buildNewcore (root : FilePath) : JobM Unit := do
  let child ← IO.Process.spawn {cmd := (root / "newcore" / "scripts" / "build.sh").toString}
  let code ← child.wait
  unless code == 0 do
    error s!"the build of newcore/ failed (exit code {code}); its messages are above"

/-- The proofs of the new core, alone. -/
target newcore pkg : Unit :=
  Job.async do buildNewcore pkg.dir

/-- Every Lean file: the libraries that are default targets, and after them, whether they succeed or not, the new core.
(One after the other, so that two builds do not compete for the memory.) -/
@[default_target]
target all pkg : Unit := do
  let mut libs := #[]
  for lib in pkg.leanLibs do
    if pkg.defaultTargets.contains lib.name then
      libs := libs.push (← lib.elabArts.fetch)
  Job.async do
    for job in libs do
      discard <| job.wait
    buildNewcore pkg.dir
