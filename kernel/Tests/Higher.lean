import Examples.Higher

namespace Jihoo.Tests.Higher
open Jihoo.Higher Jihoo.Examples.Higher

#guard examples.isOk
#guard (Theory.empty.declare []).isOk
#guard !(Theory.empty.declare [edge]).isOk
#guard !(Theory.empty.declare [point,⟨[(⟨0,[Dim.zero]⟩,origin)]⟩]).isOk
#guard !(Theory.empty.declare [point,edge,⟨[(⟨1,[Dim.var 1]⟩,origin)]⟩]).isOk

-- Four individually well-typed faces disagree at a single corner.
private def other : Point := ⟨1,[]⟩
private def badSquare : Shape :=
  [point,point,⟨[(origin,other)]⟩,
    ⟨[(origin,⟨2,[Dim.var 0]⟩),(origin,origin)]⟩]
#guard !(Theory.empty.declare badSquare).isOk

-- Neither a diagonal through a square nor the middle of a reversed
-- dimension is determined by the values at the vertices.
#guard torus.reduce ⟨3,[Dim.zero,Dim.one]⟩ == origin
#guard torus.reduce ⟨3,[Dim.var 0,Dim.var 0]⟩ == ⟨3,[Dim.var 0,Dim.var 0]⟩
#guard sphere.reduce ⟨1,[Dim.var 0,Dim.zero]⟩ == origin
#guard circle.reduce ⟨1,[(Dim.var 0).meet (Dim.var 0).rev]⟩ ≠ origin

-- An endpoint cover need not include the open direction.
private def dir := Dim.var 0
#guard (dir.join dir.rev).throughout == Dim.zero
#guard ((Dim.var 1).join dir).throughout == dir
#guard ((Dim.var 1).meet (Dim.var 2).rev).throughout == dir.meet (Dim.var 1).rev

#guard !(Theory.empty.check (.univ 0) (.univ 0)).isOk
#guard !(Theory.empty.check (.pi (.univ 0) (.var 0)) (.lam (.var 0))).isOk
#guard !(Theory.empty.check (.univ 1) (.univ 0) {nesting := 0}).isOk
#guard (Theory.empty.check (.univ 1) (.univ 0) {nesting := 1}).isOk

-- Checking a synthesized term uses one level per syntax node.
private def nest : Nat → Term
  | 0 => .univ 0
  | n+1 => .ann (.univ 1) (nest n)
#guard (Theory.empty.check (.univ 1) (nest 24) {nesting := 25}).isOk
#guard !(Theory.empty.check (.univ 1) (nest 24) {nesting := 24}).isOk
#guard !(Theory.empty.compare (.univ 1) (.univ 0) (.univ 0) {depth := 0}).isOk

private def bits : Theory := ⟨_, .shape .empty (S := [point,point]) (by decide)⟩
private def ff := Term.cell 0 origin
private def tt := Term.cell 0 other

#guard !(bits.check (.eq (.hit 0) ff tt) (.line ff)).isOk
#guard !(bits.check (.hit 0) (.cell 0 ⟨2,[]⟩)).isOk
#guard !(bits.check (.hit 0) (.coe (.hit 0) (.var 0) ff)).isOk
#guard !(bits.check (.hit 0) (.app (.ann (.arrow (.hit 0) (.hit 0)) (.lam ff)) (.var 9))).isOk

-- Changing the spelling of an argument can be checked without
-- forcing a chain of definitions whose head exceeds this budget.
private def shared : Result Bool := do
  let b := Term.hit 0
  let ty := Term.arrow b b
  let seed ← bits.define b ff
  let mut T ← seed.define ty (.lam (.var 0))
  for i in [:12] do T ← T.define ty (.ref (i+1) [])
  let f := Term.ref 13 []
  let x := Term.app f (.ref 0 [])
  let budget : Budget := {depth := 4}
  let _ ← T.compare b x (.app f ff) budget
  unless !(T.evaluate b x budget).isOk do return false
  unless !(T.compare b x (.app f tt)).isOk do return false
  -- Different arguments can still give equal results. Let ordinary
  -- evaluation decide after the comparison of arguments fails.
  let U ← T.define ty (.lam tt)
  let g := Term.ref 14 []
  return (U.compare b (.app g ff) (.app g tt)).isOk

#guard shared.toOption == some true

-- No untrusted cached path endpoint is used.
private def fake := Term.atp (.ann (.eq (.hit 0) ff ff) (.line ff)) .one tt tt
#guard (bits.compare (.hit 0) fake ff).isOk
#guard !(bits.compare (.hit 0) fake tt).isOk
#guard !(bits.check (.hit 0) (.hfill (.hit 0) (.cons .one (.line tt) .nil) ff .one)).isOk

-- Specializing below both kinds of binder preserves the outer references.
private def mixed := Term.line (.lam (.var 1))
#guard mixed.inst (.atp (.var 0) (.var 0) ff tt) ==
  .line (.lam (.atp (.var 1) (.var 1) ff tt))
#guard (Term.line (.cell 0 ⟨1,[Dim.var 1]⟩)).dinst Dim.one == .line (loopAt .one)

private def l := Level.param 0
private def m := Level.param 1
#guard (l.join m).succ.Same (m.succ.join l.succ)
#guard (l.join l.succ).Same l.succ
#guard !(l.join 2000).Same (m.join 2000)
#guard !(l.plus 1).Same (l.join 1)
#guard ((l.join m).inst [1,3]).Same 3

private def identity := Term.pi (.univ l) (.pi (.var 0) (.var 1))
private def instantiation (u v : Level) : Result Theory := do
  let T ← Theory.empty.define identity (.lam (.lam (.var 0)))
  let goal := Term.pi (.univ u) (.pi (.var 0) (.var 1))
  T.define goal (.ref 0 [v])

#guard (instantiation 7 7).isOk
#guard (instantiation (l.join m) (m.join l)).isOk
#guard !(instantiation l m).isOk
#guard !(instantiation 1 0).isOk

-- Direct callers bypassing the reader still cannot forge a recursive
-- path or substitute a negative occurrence for an ordinary field.
private def noPoint : Constructor := ⟨[],0,[(0,0)],[],[]⟩
private def forged : Constructor :=
  ⟨[],1,[(0,0)],[],[(.link 1 0 1 .zero,.input 0)]⟩
private def hidden : Constructor := ⟨[.arrow (.family 0 [] .nil) (.univ 0)],0,[],[],[]⟩
#guard !(Theory.empty.signature 0 [] [noPoint]).isOk
#guard !(Theory.empty.signature 0 [] [forged]).isOk
#guard !(Theory.empty.signature 0 [] [hidden]).isOk

-- The index type of a recursive function must be formed before the
-- family enters the world. Checking the argument on a face is mandatory.
private def negative : Constructor := ⟨[],0,[],[.family 0 [] .nil],[]⟩
private def badApplication : Constructor :=
  ⟨[],0,[],[.univ 0],[(.branch 0 (.univ 0),.branch 0 (.univ 0))]⟩
#guard !(Theory.empty.signature 0 [] [negative]).isOk
#guard !(Theory.empty.signature 0 [] [badApplication]).isOk

-- A nested point may be used only after its own boundary has been
-- validated. The body gains a single additional input.
private def boundFace (e : Boundary) : Constructor := ⟨[],1,[],[],[(e,.input 0)]⟩
#guard (Theory.empty.signature 0 [] [boundFace (.letPoint (.input 0) (.input 1))]).isOk
#guard !(Theory.empty.signature 0 [] [boundFace (.letPoint (.input 1) (.input 0))]).isOk
#guard !(Theory.empty.signature 0 [] [boundFace (.letPoint (.input 0) (.input 2))]).isOk

end Jihoo.Tests.Higher
