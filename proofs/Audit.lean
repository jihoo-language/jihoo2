import Cell
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Replay

-- Check the transitive dependencies of the published results, including
-- any helper declarations brought in by future extensions.
open Lean in
run_cmd do
  for result in [``FVDD.check_iff, ``FVDD.check_sound, ``FVDD.bound_sound,
                 ``FVDD.no_false, ``FVDD.proves_sound,
                 ``FVDD.no_bad_bound, ``FVDD.covers_sound, ``FVDD.counterexample,
                 ``FVDD.replay, ``FVDD.feasible_iff, ``FVDD.cell_spec] do
    let deps ← collectAxioms result
    for dep in deps do
      unless dep == ``propext || dep == ``Quot.sound do
        throwError m!"{result} depends on unexpected axiom {dep}"
    logInfo m!"{result} verified with {deps}"
