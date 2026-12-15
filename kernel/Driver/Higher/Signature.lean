import Driver.Higher.Read

/-! Read the restricted syntax of inductive signatures. Recursive
inputs are kept out of the scope of all ordinary field types. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

private structure Fields where
  scope : Scope
  domains : List Term
  inputs : List String
  paths : List (String × Nat × Nat)
  functions : List (String × Term)

private def fields (s : Scope) (raw : Form) : Result Fields := do
  let .group entries := raw | throw "expected a field list"
  let mut scope := s
  let mut domains := []
  let mut inputs : List String := []
  let mut paths : List (String × Nat × Nat) := []
  let mut functions : List (String × Term) := []
  for entry in entries do
    let .group [v,a] := entry | throw "expected a (field type) pair"
    let x ← identifier v
    if scope.vars.contains x || inputs.contains x || (paths.map Prod.fst).contains x ||
        (functions.map Prod.fst).contains x then
      throw s!"duplicate field '{x}'"
    match a with
    | .atom "self" =>
      unless paths.isEmpty && functions.isEmpty do
        throw "recursive points must precede recursive paths and functions"
      inputs := inputs ++ [x]
    | .group [.atom "Path",.atom "self",.atom left,.atom right] =>
      unless functions.isEmpty do throw "recursive paths must precede recursive functions"
      let some i := inputs.idxOf? left | throw s!"'{left}' must be a recursive point"
      let some j := inputs.idxOf? right | throw s!"'{right}' must be a recursive point"
      paths := paths ++ [(x,i,j)]
    | .group [.atom "->",dom,.atom "self"] =>
      functions := functions ++ [(x,← term 256 scope dom)]
    | _ =>
      unless inputs.isEmpty && functions.isEmpty do throw "ordinary fields must precede recursive inputs"
      domains := (← term 256 scope a) :: domains
      scope := { scope with vars := x :: scope.vars }
  return ⟨scope,domains.reverse,inputs,paths,functions⟩

/-- Lower nested constructor arguments to local points. Each new point
comes before the existing inputs. Ordinary terms and dimensions keep
their original scopes. -/
private def endPoint (s : Scope) (fs : Fields) (prior : List (String × Constructor)) :
    Nat → Nat → Form → Result Boundary
  | 0,_,_ => throw "constructor boundary nesting exceeded"
  | fuel+1,offset,f => do
    let (name,args) ← match f with
      | .atom x => pure (x,[])
      | .group (.atom x :: args) => pure (x,args)
      | _ => throw "expected a recursive input or an earlier constructor"
    let inputs := fs.inputs ++ fs.paths.map Prod.fst ++ fs.functions.map Prod.fst
    if name == "at" then
      let [.atom p,coord] := args | throw "expected (at recursive-path dimension)"
      let some k := (fs.paths.map Prod.fst).idxOf? p | throw s!"'{p}' must be a recursive path"
      let some (_,a,b) := fs.paths[k]? | throw "unknown recursive path"
      return .link (fs.inputs.length+k+offset) (a+offset) (b+offset) (← dim s.dims coord)
    if let some j := fs.inputs.idxOf? name then
      arity name 0 args.length
      return .input (j+offset)
    if let some k := (fs.functions.map Prod.fst).idxOf? name then
      let [arg] := args | throw "expected one recursive function argument"
      return .branch (fs.inputs.length+fs.paths.length+k+offset) (← term 256 s arg)
    let some k := (prior.map Prod.fst).idxOf? name
      | throw s!"expected an earlier constructor or recursive input, got '{name}'"
    let some (_,c) := prior[k]? | throw "missing boundary constructor"
    arity name (c.count+c.arity) args.length
    let xs ← (args.take c.fields.length).mapM (term 256 s)
    let mut locals : List Boundary := []
    let mut js : List Nat := []
    for (raw,j) in ((args.drop c.fields.length).take c.recursive).zipIdx do
      if let .atom x := raw then
        if let some k := inputs.idxOf? x then
          js := (k+offset+locals.length) :: js
          continue
      unless j < c.points do throw "expected a recursive path or function input"
      let child ← endPoint s fs prior fuel (offset+locals.length) raw
      locals := child :: locals
      js := 0 :: js.map Nat.succ
    let root := Boundary.node k (.args xs) js.reverse (← (args.drop c.count).mapM (dim s.dims))
    return locals.foldl (fun body v => .letPoint v body) root

def readSignature (ns : Names) (key params : Form) (ctors : List Form) :
    Result (Family × List Term) := do
  let l ← label key
  ns.fresh l.name
  let ps ← fields {names := ns, levels := l.levels} params
  unless ps.inputs.isEmpty && ps.functions.isEmpty do throw "parameters cannot be recursive"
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
    let read := endPoint { xs.scope with dims } xs cs 256 0
    let ends ← sides.mapM fun (_,lo,hi) => do return (← read lo,← read hi)
    cs := cs ++ [(name,⟨xs.domains,xs.inputs.length,xs.paths.map Prod.snd,xs.functions.map Prod.snd,ends⟩)]
  return (⟨l,ps.domains.length,cs⟩,ps.domains)

end Jihoo.Driver.Cubical
