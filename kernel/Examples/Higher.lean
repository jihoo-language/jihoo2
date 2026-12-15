import Kernel.Higher

/-! A circle, a two-sphere and a torus built by the same rules. -/
namespace Jihoo.Examples.Higher
open Jihoo.Higher

def origin : Point := ⟨0,[]⟩
def point : Cell := ⟨[]⟩
def edge : Cell := ⟨[(origin,origin)]⟩
def circle : Shape := [point,edge]
def sphere : Shape := [point,⟨[(origin,origin),(origin,origin)]⟩]

def torus : Shape :=
  let p : Point := ⟨1,[Dim.var 1]⟩
  let q : Point := ⟨2,[Dim.var 0]⟩
  [point,edge,edge,⟨[(q,q),(p,p)]⟩]

def base : Term := .cell 0 origin
def loopAt (r : Dim) : Term := .cell 0 ⟨1,[r]⟩
def loops : Term := .eq (.hit 0) base base

def circleMap (b : Term) := Term.lam
  (.elim 0 (.hit 0) (.cons .one base (.cons .one (.line b) .nil)) (.var 0))

def examples : Result Theory := do
  let T ← Theory.empty.declare circle
  let T ← T.define loops (.line (loopAt (.var 0)))
  let T ← T.define (.arrow (.hit 0) (.hit 0)) (circleMap (loopAt (.var 0)))
  let T ← T.define (.eq loops (.ref 0 []) (.ref 0 []))
    (.line (.line (.app (.ref 1 []) (loopAt (.var 0)))))
  let T ← T.declare sphere
  let p := Term.cell 1 origin
  let l := Term.line p
  let T ← T.define (.eq (.eq (.hit 1) p p) l l)
    (.line (.line (.cell 1 ⟨1,[Dim.var 1,Dim.var 0]⟩)))
  T.declare torus

end Jihoo.Examples.Higher
