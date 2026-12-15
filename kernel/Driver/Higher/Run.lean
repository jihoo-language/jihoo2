import HigherLibrary
import Driver.Higher.Read

/-! A module grows monotonically. No earlier term can refer to a later
definition. Preserve checked terms so another checker can replay them. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

inductive Event where
  | decl (idx : Nat)
  | data (idx : Nat)
  | check (type value : Term)
  | eval (type value result : Term)
  | same (type left right : Term)

structure Session where
  theory : Theory := Theory.empty
  names : Names := {}
  events : Array Event := #[]
  library : Bool := false

private def Session.log (s : Session) (event : Event) :=
  { s with events := s.events.push event }

private def command (s : Session) (f : Form) : Result Session := do
  let read := term 256 { names := s.names }
  match f with
  | .group (.atom "data" :: tag :: ctors) =>
    let d ← readData s.names tag ctors
    let T ← context d.name (s.theory.declare d.shape)
    let names := { s.names with types := s.names.types.push d }
    return { s.log (.data s.names.types.size) with theory := T, names }
  | .group [.atom "def",key,ty,value] =>
    let l ← label key
    s.names.fresh l.name
    let resolve := term 256 { names := s.names, levels := l.levels }
    let T ← context l.name do
      let a ← resolve ty
      let t ← resolve value
      s.theory.define a t
    let names := { s.names with defs := s.names.defs.push l }
    return { s.log (.decl s.names.defs.size) with theory := T, names }
  | .group [.atom "check",ty,value] =>
    let t ← s.theory.check (← read ty) (← read value)
    return s.log (.check t.goal.term t.value)
  | .group [.atom "eval",ty,value] =>
    let t ← s.theory.evaluate (← read ty) (← read value)
    return s.log (.eval t.input.goal.term t.input.value t.term)
  | .group [.atom "same",ty,x,y] =>
    let t ← s.theory.compare (← read ty) (← read x) (← read y)
    return s.log (.same t.goal.term t.left t.right)
  | _ => throw "expected data, def, check, eval, same or (use univalence)"

def loadLibrary (s : Session) : Result Session := do
  if s.library then return s
  let mut state := s
  for f in ← Form.parse librarySource do
    state ← command state f
  return { state with library := true }

/-- Collect every verdict before printing any result. -/
def run (text : String) (initial : Session := {}) : Result Session := do
  let fs ← Form.parse text
  if fs.isEmpty then throw "no commands"
  let mut s := initial
  for f in fs, i in [1:fs.length + 1] do
    let result := match f with
      | .group [.atom "use",.atom "univalence"] => loadLibrary s
      | _ => command s f
    s ← context s!"form {i}" result
  return s

end Jihoo.Driver.Cubical
