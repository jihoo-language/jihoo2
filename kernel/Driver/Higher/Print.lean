import Driver.Higher.Run

/-! Render weak head results in the same language as the input.
The strings used here never enter the conversion test. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

private def form (xs : List String) := "(" ++ String.intercalate " " xs ++ ")"
private def call (f : String) (xs : List String) := if xs.isEmpty then f else form (f :: xs)
private def nested (op unit : String) : List String → String
  | [] => unit
  | [x] => x
  | x :: xs => form [op, x, nested op unit xs]

private def printLevel (l : Level) :=
  nested "max" "0" (toString l.floor :: (l.vars.map fun (i,k) =>
    form ["+", "u" ++ toString i, toString k]))

private structure Env where
  ns : Names
  vars : Nat := 0
  dims : Nat := 0
  stem : String

private def Env.x (e : Env) (i : Nat) := e.stem ++ "x" ++ toString i
private def Env.d (e : Env) (i : Nat) := e.stem ++ "i" ++ toString i
private def Env.bind (e : Env) := { e with vars := e.vars + 1 }
private def Env.next (e : Env) := { e with dims := e.dims + 1 }

private def Env.dim (e : Env) (r : Dim) :=
  nested "join" "0" <| r.clauses.map fun f =>
    nested "meet" "1" <| f.map fun k =>
      let x := e.d (e.dims - 1 - k.index)
      if k.negative then form ["rev",x] else x

private def Env.data (e : Env) (i : Nat) :=
  e.ns.types[i]?.getD ⟨"?",[],[]⟩

private def Env.cell (e : Env) (i k : Nat) :=
  ((e.data i).cells[k]?.getD ("?",0)).1

private def arms : Term → List (Dim × Term)
  | .cons r u w => (r,u) :: arms w
  | _ => []

private def printTerm : Nat → Env → Term → String
  | 0, _, _ => "…"
  | n+1, e, t =>
    let go := printTerm n e
    let x := e.x e.vars
    let d := e.d e.dims
    let wall := fun (p : Dim × Term) =>
      let (φ,b) := p
      if φ.faces.isEmpty then form [e.dim φ]
      else form [e.dim φ,printTerm n e.next ((b.body? 1).getD b)]
    match t with
    | .var i => e.x (e.vars - 1 - i)
    | .ref i us =>
      let name := (e.ns.defs[i]?.map Label.name).getD "?"
      if us.isEmpty then name else form ("@" :: name :: us.map printLevel)
    | .family i us ps =>
      let name := (e.ns.families[i]?.map (·.label.name)).getD "?"
      let head := if us.isEmpty then name else form ("@" :: name :: us.map printLevel)
      call head (ps.items.map go)
    | .intro (.family i us ps) k xs rs =>
      let c := e.ns.families[i]?.bind fun d => d.constructors[k]?
      let name := (c.map Prod.fst).getD "?"
      let head := if us.isEmpty then name else form ("@" :: name :: us.map printLevel)
      call head ((ps.items ++ xs.items).map go ++ rs.map e.dim)
    | .ind (.family i us ps) a w u =>
      let cs := (e.ns.families[i]?.map (·.constructors)).getD []
      let ms := (w.items.zip cs).map fun (b,(name,c)) =>
        let k := c.count + c.recursive
        let xs := (List.range k).map (fun j => e.x (e.vars+j))
        let ds := (List.range c.arity).map (fun j => e.d (e.dims+j))
        let scope := {e with vars := e.vars+k, dims := e.dims+c.arity}
        form ([name] ++ xs ++ ds ++ [printTerm n scope ((c.branchBody? b).getD b)])
      form (["ind",go (.family i us ps),form [x,printTerm n e.bind a],go u] ++ ms)
    | .hit i => (e.data i).name
    | .cell i p => call (e.cell i p.tag) (p.args.map e.dim)
    | .univ l => form ["U",printLevel l]
    | .pi a b => form ["pi",form [x,go a],printTerm n e.bind b]
    | .sigma a b => form ["sigma",form [x,go a],printTerm n e.bind b]
    | .lam b => form ["lam",x,printTerm n e.bind b]
    | .app f y => form [go f,go y]
    | .pair a b => form ["pair",go a,go b]
    | .fst p => form ["fst",go p]
    | .snd p => form ["snd",go p]
    | .line b => form ["line",d,printTerm n e.next b]
    | .path a u v => form ["PathP",d,printTerm n e.next a,go u,go v]
    | .atp p r _ _ => form ["at",go p,e.dim r]
    | .coe a r u => form ["transp",d,printTerm n e.next a,e.dim r,go u]
    | .hfill a w cap r =>
      let ws := (arms w).map wall
      form ["hfill",go a,d,form ws,go cap,e.dim r]
    | .fill a w cap r =>
      let ws := (arms w).map wall
      form ["fill",d,printTerm n e.next a,form ws,go cap,e.dim r]
    | .glue a w =>
      let ws := (arms w).map fun
        | (φ,.pair b v) => if φ.faces.isEmpty then form [e.dim φ] else form [e.dim φ,go b,go v]
        | _ => "?"
      form ("Glue" :: go a :: ws)
    | .pack _ w v => form ("glue" :: go v :: (arms w).map fun (φ,u) => form [e.dim φ,go u])
    | .unglue a u => form ["unglue",go a,go u]
    | .elim i a w u =>
      let data := e.data i
      let ms := ((arms w).zip data.cells).map fun ((_,b),(name,k)) =>
        let ds := (List.range k).map fun j => e.d (e.dims+j)
        let body := printTerm n { e with dims := e.dims + k } ((b.body? k).getD b)
        form (name :: ds ++ [body])
      form (["elim",data.name,form [x,printTerm n e.bind a],go u] ++ ms)
    | .ann a v => form ["ann",go a,go v]
    | _ => "?"

def render (ns : Names) (t : Term) : String :=
  let all := ns.defs.toList.map Label.name ++ ns.types.toList.flatMap
    (fun d => d.name :: d.cells.map Prod.fst)
  let all := all ++ ns.families.toList.flatMap
    (fun d => d.label.name :: d.constructors.map Prod.fst)
  let m := all.foldl (fun i s => if s.startsWith "$" then max i s.length else i) 0
  printTerm 1024 { ns, stem := String.ofList (List.replicate (m+1) '$') } t

def messages (s : Session) : List String :=
  s.events.toList.filterMap fun
    | .check .. | .same .. => some "ok"
    | .eval _ _ result => some (render s.names result)
    | _ => none

end Jihoo.Driver.Cubical
