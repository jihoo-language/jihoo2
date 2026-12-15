import HigherLibrary
import Driver.Emit
import Word.Higher
import Driver.Higher.Signature

/-! A module grows monotonically. No earlier term can refer to a later
definition. Preserve checked terms so another checker can replay them. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

inductive Event where
  | decl (idx : Nat)
  | data (idx : Nat)
  | signature (idx : Nat)
  | check (type value : Term)
  | eval (type value result : Term)
  | same (type left right : Term)
  | witness (type left right : Term)

structure Session where
  theory : Theory := Theory.empty
  names : Names := {}
  events : Array Event := #[]
  libraries : List String := []
  code : Option String := none

private def Session.log (s : Session) (event : Event) :=
  { s with events := s.events.push event }

/-- Replay the original transports on all eight triples in each
direction. Only the checked circuits go to the Jihoo printer. -/
private def specialize (s : Session) (name : String) (path : Term) : Higher.Result Session := do
  if s.code.isSome then throw "duplicate emit command"
  let some (.type i) := s.names.lookup name | throw "emit needs a two-point data type"
  let p ← Bits.compile s.theory i path
  let forward := p.forward.circuit
  let backward := p.backward.circuit
  let mut out := { s with code := some (emitCircuits forward backward) }
  for (rev,circuit) in [(false,forward),(true,backward)] do
    for v in Bits.inputs do
      out := out.log (.witness (Bits.type i) (Bits.transport i p.path rev v)
        (Bits.encode i (Word.Circuit.eval circuit v)))
  return out

private def command (s : Session) (f : Form) : Higher.Result Session := do
  let read := term 256 { names := s.names }
  match f with
  | .group (.atom "hit" :: key :: params :: ctors) =>
    let (d,ps) ← readSignature s.names key params ctors
    let T ← context d.label.name (s.theory.signature d.label.levels.length ps
      (d.constructors.map Prod.snd))
    let names := { s.names with families := s.names.families.push d }
    return { s.log (.signature s.names.families.size) with theory := T, names }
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
  | .group [.atom "emit",.atom name,q] => specialize s name (← read q)
  | .group [.atom "check",ty,value] =>
    let t ← s.theory.check (← read ty) (← read value)
    return s.log (.check t.goal.term t.value)
  | .group [.atom "eval",ty,value] =>
    let t ← s.theory.evaluate (← read ty) (← read value)
    return s.log (.eval t.input.goal.term t.input.value t.term)
  | .group [.atom "same",ty,x,y] =>
    let t ← s.theory.compare (← read ty) (← read x) (← read y)
    return s.log (.same t.goal.term t.left t.right)
  | _ => throw "expected data, hit, def, check, eval, same, emit or use"

def loadLibrary (s : Session) (name : String) : Higher.Result Session := do
  let univalence := ("univalence", librarySource)
  let hits := ("hits", hitSource)
  let sets := ("sets", setSource)
  let modules ← match name with
    | "univalence" => pure [univalence]
    | "hits" => pure [hits]
    | "sets" => pure [sets]
    | "universal" => pure [univalence,hits,sets,("universal",universalSource)]
    | _ => throw s!"unknown library '{name}'"
  let mut state := s
  for (key,src) in modules do
    unless state.libraries.contains key do
      for f in ← Form.parse src do
        state ← context key (command state f)
      state := {state with libraries := key :: state.libraries}
  return state

/-- Collect every verdict before printing any result. -/
def run (text : String) (initial : Session := {}) : Higher.Result Session := do
  let fs ← Form.parse text
  if fs.isEmpty then throw "no commands"
  let mut s := initial
  for f in fs, i in [1:fs.length + 1] do
    let result := match f with
      | .group [.atom "use",.atom name] => loadLibrary s name
      | _ => command s f
    s ← context s!"form {i}" result
  return s

end Jihoo.Driver.Cubical
