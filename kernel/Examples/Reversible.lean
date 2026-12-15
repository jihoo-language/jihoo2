import Word.Circuit

/-! Raw program pairs. Verification checks the generated terms, including
    both directions of the cyclic permutation and the controlled flip. -/
namespace Jihoo.Examples
open Kan Word Tm

private def three (x y z : Tm) := pair x (pair y z bit) (sigma bit bit)
private def x (i : Nat) := fst (var i)
private def y (i : Nat) := fst (snd (var i))
private def z (i : Nat) := snd (snd (var i))

def rotate := lam tripleCode.ty (three (y 0) (z 0) (x 0))
def unrotate := lam tripleCode.ty (three (z 0) (x 0) (y 0))

-- (x,y,z) ↦ (x,y,z XOR (x AND y)). Under the three binders
-- of a Church Boolean the input triple is at index three.
def controlled :=
  let choose := fun b t f => app (app (app b (var 2)) t) f
  let keep := choose (z 3) (var 1) (var 0)
  let swap := choose (z 3) (var 0) (var 1)
  let body := choose (x 3) (choose (y 3) swap keep) keep
  let result := lam (univ 0) (lam (var 0) (lam (var 1) body))
  lam tripleCode.ty (three (x 0) (y 0) result)

def rotation : Except EquivError Loop := Route.verify triples triples rotate unrotate
def controlledFlip : Except EquivError Loop := Route.verify triples triples controlled controlled

def reversible : Except EquivError Loop := do
  let p ← rotation
  let q ← controlledFlip
  return p.trans q

end Jihoo.Examples
