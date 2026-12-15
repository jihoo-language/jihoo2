import Lean.Environment

open Lean

/-- Include private proofs and generated logical declarations from
    the standalone project. Lean also generates code for its evaluator
    such as _unsafe_rec. These definitions are outside the logic. -/
def proofRoots (env : Environment) : Except String (Array Name) := do
  let mut names := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Kernel).isPrefixOf mod || (`Word).isPrefixOf mod || (`Examples).isPrefixOf mod do continue
    if info.isUnsafe || info.isPartial then
      unless (privateToUserName name).isInternal do
        throw s!"unexpected non-logical definition {name}"
      continue
    names := names.push name
  unless names.contains `Jihoo.check_iff do throw "missing kernel declarations"
  return names.qsort Name.quickLt
