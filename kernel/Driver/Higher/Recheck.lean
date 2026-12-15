import Driver.Higher.Run

/-! Recheck a session from its explicit terms. Start with an empty
world and replay the declarations in order. Each check receives the
current terms in the world rebuilt from earlier declarations. -/
namespace Jihoo.Driver.Cubical
open Higher

/-- The prefix ending at univalence is shared by native timing and
kernel replay. The certificate checks the type and computation itself. -/
def univalenceTerms : Higher.Result (List Defn × Nat) := do
  let s ← run "(use univalence)"
  let some (.defn k 1) := s.names.lookup "univalence"
    | throw "missing universe-polymorphic univalence theorem"
  return (s.theory.val.defs.toList.take (k+1), k)

private def again (src : World) (T : Theory) : Event → Higher.Result Theory
  | .data i => do
    let some s := src.shapes[i]? | throw "missing data declaration"
    T.declare s
  | .signature i => do
    let some d := src.signatures[i]? | throw "missing HIT declaration"
    T.signature d.numLevels d.params d.constructors
  | .decl i => do
    let some d := src.defs[i]? | throw "missing definition"
    T.define d.type d.value
  | .check a x => do
    let _ ← T.check a x
    return T
  | .same a x y | .witness a x y => do
    let _ ← T.compare a x y
    return T
  | .eval a x y => do
    let v ← T.evaluate a x
    unless v.term = y do throw "different evaluation result"
    return T

def Session.recheck (s : Session) : Higher.Result Theory := do
  let mut T := Theory.empty
  for e in s.events, i in [1:s.events.size+1] do
    T ← context s!"event {i}" (again s.theory.val T e)
  return T

end Jihoo.Driver.Cubical
