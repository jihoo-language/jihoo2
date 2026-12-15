import Kernel.Kan.Space

/-! A set-valued family comes with a computational action along every
    edge. Its total space keeps track of the base and the element. -/
namespace Jihoo.Kan
universe u v w t

structure Family (G : Space.{u,v}) where
  fiber : G.Obj → Type w
  move : {x y : G.Obj} → G.Hom x y → fiber x → fiber y
  move_id : ∀ {x} (a : fiber x), move (G.id x) a = a
  move_comp : ∀ {x y z} (p : G.Hom x y) (q : G.Hom y z) (a : fiber x),
    move (G.comp p q) a = move q (move p a)

attribute [simp] Family.move_id

namespace Family
variable {G : Space.{u,v}} (A : Family.{u,v,w} G) {x y z : G.Obj}

@[simp] theorem left (p : G.Hom x y) (a : A.fiber x) :
    A.move (G.inv p) (A.move p a) = a := by rw [← A.move_comp, G.comp_inv, A.move_id]

@[simp] theorem right (p : G.Hom x y) (b : A.fiber y) :
    A.move p (A.move (G.inv p) b) = b := by rw [← A.move_comp, G.inv_comp, A.move_id]

def equiv (p : G.Hom x y) : Iso (A.fiber x) (A.fiber y) :=
  ⟨A.move p, A.move (G.inv p), A.left p, A.right p⟩

def constant (G : Space.{u,v}) (T : Type w) : Family G where
  fiber _ := T
  move _ a := a
  move_id _ := rfl
  move_comp _ _ _ := rfl

abbrev decode {C : Type u} (El : C → Type w) : Family (Space.codes El) where
  fiber := El
  move e a := e.toFun a
  move_id _ := rfl
  move_comp _ _ _ := rfl

abbrev elements : Family (Space.sets.{w}) := decode (C := Type w) id

def total : Space.{max u w,v} where
  Obj := Sigma A.fiber
  Hom x y := { p : G.Hom x.1 y.1 // A.move p x.2 = y.2 }
  id x := ⟨G.id x.1, A.move_id x.2⟩
  comp p q := ⟨G.comp p.val q.val, by rw [A.move_comp, p.property, q.property]⟩
  inv p := ⟨G.inv p.val, (congrArg (A.move (G.inv p.val)) p.property.symm).trans (A.left _ _)⟩
  id_comp _ := Subtype.ext (G.id_comp _)
  comp_id _ := Subtype.ext (G.comp_id _)
  comp_inv _ := Subtype.ext (G.comp_inv _)
  inv_comp _ := Subtype.ext (G.inv_comp _)
  assoc _ _ _ := Subtype.ext (G.assoc _ _ _)

abbrev point (x : G.Obj) (a : A.fiber x) : A.total.Obj := ⟨x,a⟩

def over (p : G.Hom x y) {a : A.fiber x} {b : A.fiber y} (h : A.move p a = b) :
    A.total.Hom (A.point x a) (A.point y b) := ⟨p,h⟩

def lift (p : G.Hom x y) (a : A.fiber x) :
    A.total.Hom (A.point x a) (A.point y (A.move p a)) := A.over p rfl

end Family

/-- A dependent element is stable under changes of base point. -/
structure Section {G : Space.{u,v}} (A : Family.{u,v,w} G) where
  val : (x : G.Obj) → A.fiber x
  natural : ∀ {x y} (p : G.Hom x y), A.move p (val x) = val y

namespace Space
variable (G : Space.{u,v}) (x : G.Obj)

def pathsFrom : Family G where
  fiber y := G.Hom x y
  move q p := G.comp p q
  move_id p := G.comp_id p
  move_comp p q r := (G.assoc r p q).symm

abbrev based := (G.pathsFrom x).total
abbrev origin : (G.based x).Obj := ⟨x, G.id x⟩

/-- Every based path is connected to reflexivity by a unique edge. -/
def contract (y : (G.based x).Obj) : (G.based x).Hom (G.origin x) y :=
  ⟨y.2, G.id_comp y.2⟩

theorem contract_unique {y : (G.based x).Obj} (p : (G.based x).Hom (G.origin x) y) :
    p = G.contract x y := Subtype.ext ((G.id_comp p.val).symm.trans p.property)

/-- Path induction for a family over the groupoid of based paths. -/
def J (P : Family.{max u v,v,w} (G.based x)) (d : P.fiber (G.origin x)) : Section P where
  val y := P.move (G.contract x y) d
  natural p := by
    rw [← P.move_comp]
    exact congrArg (fun e => P.move e d) (G.contract_unique x _)

@[simp] theorem J_refl (P : Family.{max u v,v,w} (G.based x)) (d : P.fiber (G.origin x)) :
    (G.J x P d).val (G.origin x) = d := P.move_id d

theorem J_unique {P : Family.{max u v,v,w} (G.based x)} (f : Section P) (y : (G.based x).Obj) :
    (G.J x P (f.val (G.origin x))).val y = f.val y := f.natural (G.contract x y)

end Space
end Jihoo.Kan
