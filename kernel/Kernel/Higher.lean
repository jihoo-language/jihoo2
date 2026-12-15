import Kernel.Higher.Declaration
import Kernel.Higher.Descent

/-! A separate, proof-producing checker for fibrant types. Unlike an
unconstrained core line, a type path in this syntax supports transport. -/
namespace Jihoo.Higher
namespace Theory

/-- A successful query records both derivations in the same world.
The two terms include the inferred endpoints of path applications. -/
structure Equality (T : Theory) where
  goal : Formed T.val {}
  left : Term
  right : Term
  first : Checks T.val {} left goal.term
  second : Checks T.val {} right goal.term
  equal : Conv T.val left right

def compare (T : Theory) (goal x y : Term) (budget : Budget := {}) : Result (Equality T) := do
  let p := T.pass budget
  let a ← context "goal" (p.form budget.depth {} goal)
  let u ← context "left term" (p.check {} x a.term)
  let v ← context "right term" (p.check {} y a.term)
  let eq ← convert T.val budget.depth u.val v.val
  return ⟨a, u.val, v.val, u.property, v.property, eq.property⟩

structure Value (T : Theory) where
  input : Checked T
  term : Term
  reduces : Red T.val input.value term

def evaluate (T : Theory) (goal x : Term) (budget : Budget := {}) : Result (Value T) := do
  let u ← T.check goal x budget
  let v ← head T.val budget.depth u.value
  return ⟨u,v.val,v.property⟩

end Theory
end Jihoo.Higher
