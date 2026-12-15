import Driver.Form
import Kernel.Higher

/-! Names belong to the reader. The checker receives indices, interval
expressions and level expressions. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

def identifier : Form → Result String
  | .atom s => do
    if s.toNat?.isSome || ["U", "@", "pi", "sigma", "lam", "line", "Path", "PathP", "->",
        "at", "transp", "transport", "hfill", "hcomp", "fill", "comp", "pair", "fst", "snd", "Contr",
        "Fiber", "IsEquiv", "Equiv", "Glue", "glue", "unglue", "elim", "ann", "with",
        "hit", "ind", "max", "+", "meet", "join", "rev"].contains s then
      throw s!"reserved name '{s}'"
    return s
  | _ => throw "expected a name"

def distinct (ss : List String) : Result Unit := do
  unless ss.Nodup do throw "duplicate name in binder or declaration"

structure Label where
  name : String
  levels : List String := []

def label : Form → Result Label
  | .group (h :: ts) => do
    let ls ← ts.mapM identifier
    distinct ls
    return ⟨← identifier h,ls⟩
  | f => do return ⟨← identifier f,[]⟩

structure Data where
  name : String
  cells : List (String × Nat)
  shape : Shape

structure Family where
  label : Label
  arity : Nat
  constructors : List (String × Constructor)

structure Names where
  families : Array Family := #[]
  defs : Array Label := #[]
  types : Array Data := #[]

inductive Global where
  | defn (idx n : Nat)
  | type (idx : Nat)
  | ctor (idx tag n : Nat)
  | family (idx : Nat)
  | intro (idx tag : Nat)

def Names.lookup (ns : Names) (name : String) : Option Global := Id.run do
  for d in ns.defs, i in [0:ns.defs.size] do
    if name == d.name then return some (.defn i d.levels.length)
  for d in ns.types, i in [0:ns.types.size] do
    if name == d.name then return some (.type i)
    for (s,n) in d.cells, k in [0:d.cells.length] do
      if name == s then return some (.ctor i k n)
  for d in ns.families, i in [0:ns.families.size] do
    if name == d.label.name then return some (.family i)
    for (s,_) in d.constructors, k in [0:d.constructors.length] do
      if name == s then return some (.intro i k)
  return none

def Names.fresh (ns : Names) (s : String) : Result Unit := do
  if (ns.lookup s).isSome then throw s!"duplicate declaration '{s}'"

def level (ls : List String) : Form → Result Level
  | .atom s => do
    if let some n := s.toNat? then return ⟨n,[]⟩
    let some i := ls.idxOf? s | throw s!"unknown universe level '{s}'"
    return .param i
  | .group [.atom "+", l, .atom s] => do
    let some n := s.toNat? | throw "expected a natural level offset"
    return (← level ls l).plus n
  | .group [.atom "max",l,m] => return (← level ls l).join (← level ls m)
  | _ => throw "expected a universe level"

def dim (ds : List String) : Form → Result Dim
  | .atom "0" => pure .zero
  | .atom "1" => pure .one
  | .atom s => do
    let some i := ds.idxOf? s | throw s!"unknown dimension '{s}'"
    return .var i
  | .group [.atom "rev",r] => Dim.rev <$> dim ds r
  | .group [.atom "meet",r,s] => Dim.meet <$> dim ds r <*> dim ds s
  | .group [.atom "join",r,s] => Dim.join <$> dim ds r <*> dim ds s
  | _ => throw "expected a dimension"

def arity (s : String) (expected got : Nat) : Result Unit := do
  unless expected == got do throw s!"'{s}' expects {expected} arguments, got {got}"

private def endpoint (cells : List (String × Nat)) (ds : List String) (f : Form) :
    Result Point := do
  let (s, rs) ← match f with
    | .atom s => pure (s, [])
    | .group (.atom s :: rs) => pure (s,rs)
    | _ => throw "expected a boundary constructor"
  let some k := (cells.map Prod.fst).idxOf? s
    | throw s!"expected an earlier constructor of this type, got '{s}'"
  let some (_,n) := cells[k]? | throw "missing constructor"
  arity s n rs.length
  return ⟨k,← rs.mapM (dim ds)⟩

def readData (ns : Names) (tag : Form) (ctors : List Form) : Result Data := do
  let name ← identifier tag
  ns.fresh name
  let mut names := []
  let mut cells := []
  for ctor in ctors do
    let .group (x :: faces) := ctor | throw "expected a constructor and pairs of opposite faces"
    let s ← identifier x
    ns.fresh s
    if s == name || (names.map Prod.fst).contains s then throw s!"duplicate constructor '{s}'"
    let triples ← faces.mapM fun
      | .group [d,l,r] => do return (← identifier d,l,r)
      | _ => throw "expected (dimension zero-face one-face)"
    let dims := (triples.map Prod.fst).reverse
    distinct dims
    let ends ← triples.mapM fun (_,l,r) => do
      return (← endpoint names dims l,← endpoint names dims r)
    names := names ++ [(s,ends.length)]
    cells := cells ++ [Cell.mk ends]
  return ⟨name,names,cells⟩

end Jihoo.Driver.Cubical
