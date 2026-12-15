import Audit
import LeanExport.Basic
import LeanExport.Parse

open Lean

/-- Supply actual names to the exporter, including scoped names that
    cannot be passed through its command-line name parser. Check the
    file itself so an incomplete export cannot pass a replay. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a temporary output path")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Examples }, { module := `Examples.Univalence }] {}
  let roots ← IO.ofExcept (proofRoots env)
  unless roots.contains `Jihoo.Examples.Higher.univalence do
    throw (IO.userError "missing univalence certificate")
  IO.FS.withFile path .write fun file =>
    IO.withStdout (.ofHandle file) (LeanExport.dumpEnv env (some roots.toList))
  let parsed ← IO.FS.withFile path .read fun file => LeanExport.parseStream (.ofHandle file)
  for name in roots do
    unless parsed.constMap.contains name do
      throw (IO.userError s!"missing declaration {name} in proof export")
  IO.println s!"Verified export of {roots.size} local declarations."
