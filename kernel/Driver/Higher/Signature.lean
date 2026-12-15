import Driver.Higher.Read

/-! Read the restricted syntax of inductive signatures. Recursive
inputs are kept out of the scope of all ordinary field types. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

private structure Fields where
  scope : Scope
  domains : List Term
  inputs : List String

private def fields (s : Scope) (raw : Form) : Result Fields := do
  let .group entries := raw | throw "expected a field list"
  let mut scope := s
  let mut domains := []
  let mut inputs := []
  for entry in entries do
    let .group [v,a] := entry | throw "expected a (field type) pair"
    let x ← identifier v
    if scope.vars.contains x || inputs.contains x then throw s!"duplicate field '{x}'"
    if let .atom "self" := a then
      inputs := x :: inputs
    else
      unless inputs.isEmpty do throw "ordinary fields must precede recursive inputs"
      domains := (← term 256 scope a) :: domains
      scope := { scope with vars := x :: scope.vars }
  return ⟨scope,domains.reverse,inputs.reverse⟩

private def endPoint (s : Scope) (inputs : List String) (prior : List (String × Constructor))
    (f : Form) : Result Boundary := do
  let (name,args) ← match f with
    | .atom x => pure (x,[])
    | .group (.atom x :: args) => pure (x,args)
    | _ => throw "expected a recursive input or an earlier constructor"
  if let some j := inputs.idxOf? name then
    arity name 0 args.length
    return .input j
  let some k := (prior.map Prod.fst).idxOf? name
    | throw s!"expected an earlier constructor or recursive input, got '{name}'"
  let some (_,c) := prior[k]? | throw "missing boundary constructor"
  arity name (c.count+c.arity) args.length
  let xs ← (args.take c.fields.length).mapM (term 256 s)
  let js ← ((args.drop c.fields.length).take c.recursive).mapM fun raw => do
    let x ← identifier raw
    let some j := inputs.idxOf? x | throw s!"'{x}' must be a recursive input"
    return j
  return .node k (.args xs) js (← (args.drop c.count).mapM (dim s.dims))

def readSignature (ns : Names) (key params : Form) (ctors : List Form) :
    Result (Family × List Term) := do
  let l ← label key
  ns.fresh l.name
  let ps ← fields {names := ns, levels := l.levels} params
  unless ps.inputs.isEmpty do throw "parameters cannot be recursive"
  let mut cs := []
  for raw in ctors do
    let .group (v :: fs :: faces) := raw
      | throw "expected a constructor, its fields and its opposite faces"
    let name ← identifier v
    ns.fresh name
    if name == l.name || (cs.map Prod.fst).contains name then
      throw s!"duplicate constructor '{name}'"
    let xs ← fields ps.scope fs
    let sides ← faces.mapM fun
      | .group [d,a,b] => do return (← identifier d,a,b)
      | _ => throw "expected (dimension zero-face one-face)"
    let dims := (sides.map Prod.fst).reverse
    distinct dims
    let read := endPoint { xs.scope with dims } xs.inputs cs
    let ends ← sides.mapM fun (_,lo,hi) => do return (← read lo,← read hi)
    cs := cs ++ [(name,⟨xs.domains,xs.inputs.length,ends⟩)]
  return (⟨l,ps.domains.length,cs⟩,ps.domains)

end Jihoo.Driver.Cubical
