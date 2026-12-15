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

#guard !(Theory.empty.check (.univ 0) (.univ 0)).isOk
#guard !(Theory.empty.check (.pi (.univ 0) (.var 0)) (.lam (.var 0))).isOk
#guard !(Theory.empty.check (.univ 1) (.univ 0) {nesting := 0}).isOk
#guard !(Theory.empty.compare (.univ 1) (.univ 0) (.univ 0) {depth := 0}).isOk

private def bits : Theory := ⟨_, .shape .empty (S := [point,point]) (by decide)⟩
private def ff := Term.cell 0 origin
private def tt := Term.cell 0 other

#guard !(bits.check (.eq (.hit 0) ff tt) (.line ff)).isOk
#guard !(bits.check (.hit 0) (.cell 0 ⟨2,[]⟩)).isOk
#guard !(bits.check (.hit 0) (.coe (.hit 0) (.var 0) ff)).isOk
#guard !(bits.check (.hit 0) (.app (.ann (.arrow (.hit 0) (.hit 0)) (.lam ff)) (.var 9))).isOk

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

end Jihoo.Tests.Higher
