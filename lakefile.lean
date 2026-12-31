import Lake
open Lake DSL System

/-! `lake build` builds every Lean file of the repository: the proofs about the checker's program (`pancake/nm`), the
check that they are about the present text of it, the tests, and the sources of the certificates.
`lake build ConPanqueque` builds the end theorems and what they need.
`scripts/check_lean_files.py` checks that no Lean file is left out. -/

package «con-panqueque» where
  version := v!"0.2.4"
  -- Our files are not module-system files, though Mathlib is.
  allowNonModules := true

require «con-leche» from "deps" / "con-leche"
require Flapjack from "deps" / "flapjack"

/-- The two Lean files that `scripts/generate.sh` makes from the program's text, `Lift/Checker/Nm.lean` and
`NmLift.lean`.  The libraries wait for them.  The generator needs Flapjack's parser, which is built first. -/
target generated pkg : Unit := do
  let mut parser := #[]
  for m in [`Flapjack.Parser, `Flapjack.Pancake.PanLang.Decl, `Flapjack.Pancake.PanLang.Prog] do
    let some mod ← findModule? m | error s!"no module {m}: git submodule update --init"
    parser := parser.push (← mod.olean.fetch)
  (Job.collectArray parser).mapM fun _ => do
    proc {cmd := (pkg.dir / "scripts" / "generate.sh").toString} (quiet := true)
    -- What the files say counts, not how they came about: their own hashes are in the traces of their modules.
    setTrace .nil

/-- What `lake build` of our libraries is: the modules, after the library's extra targets.  Lake on its own reads the
imports of all modules first, and on a fresh checkout the generated files are not there yet. -/
library_facet afterGenerated lib : Unit := do
  discard (← lib.extraDep.fetch).await
  lib.elabArts.fetch

/-- The end theorems (`ConPanqueque/Lift/Checker/MachModel.lean`) and what they need. -/
lean_lib ConPanqueque where
  extraDepTargets := #[`generated]
  defaultFacets := #[`lean_lib.afterGenerated]

/-- Every module: whatever is in `ConPanqueque/`, with the tests and the check of the generated files. -/
@[default_target]
lean_lib ConPanquequeAll where
  roots := #[`ConPanqueque]
  globs := #[.andSubmodules `ConPanqueque]
  extraDepTargets := #[`generated]
  defaultFacets := #[`lean_lib.afterGenerated]

/-- The proofs behind the certificates of the program (`pancake/nm/tools/pins/README.md`). -/
@[default_target]
lean_lib PinSources where
  srcDir := "pancake/nm/tools/pins"
  roots := #[`Short_new]
