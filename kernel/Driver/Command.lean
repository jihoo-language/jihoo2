import Driver.Print
import Driver.Emit

namespace Jihoo.Driver
open Proof

structure Output where
  messages : Array String := #[]
  code : Option String := none

private structure State where
  names : Form.Paths := {}
  paths : Scope := #[]
  output : Output := {}

private def State.report (s : State) (msg : String) : State :=
  { s with output.messages := s.output.messages.push msg }

private def value (r : Tm × Tm) := s!"{render r.2} : {render r.1}"

private def step (s : State) (cmd : Form) : Except String State := do
  let path := Form.path s.names
  match cmd with
  | .group [.atom "path",.atom name,raw] =>
    if s.names.contains name then throw s!"duplicate path '{name}'"
    let p ← path raw
    let paths ← (Scope.define s.paths p).mapError pathError
    return { s with names := s.names.insert name s.paths.size, paths := paths }
  | .group [.atom "infer",raw] =>
    let c ← ((← path raw).infer s.paths).mapError pathError
    return s.report s!"{render c.source.ty} -> {render c.target.ty}"
  | .group [.atom "run",raw,x] =>
    let r ← ((← path raw).run (← x.term) s.paths).mapError issue
    return s.report (value r)
  | .group [.atom "check",raw,x,y] =>
    ((← path raw).check (← x.term) (← y.term) s.paths).mapError issue
    return s.report "ok"
  | .group [.atom "same",p,q] =>
    ((← path p).same (← path q) s.paths).mapError issue
    return s.report "ok"
  | .group [.atom "square",a,b,p,q] =>
    ((← path p).square (← path q) (← a.domain) (← b.domain) s.paths).mapError issue
    return s.report "ok"
  | .group [.atom "fill",a,.group ws,.group stage,x] =>
    let walls ← Form.walls s.names ws
    let dims := (← stage.mapM Form.dim).toArray
    let stage := fun i => dims[i]?.getD (Dim.var i)
    let input ← x.term
    let r ← match a.domain with
      | .ok d => (Walls.run d walls stage input s.paths).mapError wallError
      | .error _ => (Walls.runOpen (← a.term) walls stage input s.paths).mapError wallError
    return s.report (value r)
  | .group [.atom "emit",raw] =>
    if s.output.code.isSome then throw "duplicate emit command"
    let p ← ((← path raw).expect Word.tripleCode Word.tripleCode s.paths).mapError issue
    return { s with output.code := some (emitPair p) }
  | _ => throw "expected path, infer, run, check, same, square, fill or emit with its arguments"

/-- Delay all output until every command has been checked. -/
def run (text : String) : Except String Output := do
  let forms ← Form.parse text
  if forms.isEmpty then throw "no commands"
  let mut s : State := {}
  for form in forms, i in [1:forms.length + 1] do
    s ← (step s form).mapError fun e => s!"form {i} failed ({e})"
  return s.output

end Jihoo.Driver
