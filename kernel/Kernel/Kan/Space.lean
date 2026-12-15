/-! A groupoid supplies the points and invertible edges of a space.
    The universe of sets uses explicit equivalences as edges. -/
namespace Jihoo.Kan

universe u v w t

/-- Both maps are computational. The inverse laws live in Prop. -/
structure Iso (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left : ∀ x, invFun (toFun x) = x
  right : ∀ y, toFun (invFun y) = y

namespace Iso
variable {A : Type u} {B : Type v} {C : Type w}

@[ext] theorem ext {e f : Iso A B} (h : ∀ x, e.toFun x = f.toFun x) : e = f := by
  have g : e.invFun = f.invFun := by
    funext y
    rw [← e.left (f.invFun y), h, f.right]
  cases e; cases f
  cases funext h
  cases g
  rfl

def refl (A : Type u) : Iso A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def symm (e : Iso A B) : Iso B A := ⟨e.invFun, e.toFun, e.right, e.left⟩

def trans (e : Iso A B) (f : Iso B C) : Iso A C where
  toFun := f.toFun ∘ e.toFun
  invFun := e.invFun ∘ f.invFun
  left x := by simp [f.left, e.left]
  right y := by simp [e.right, f.right]

end Iso

/-- Composition is written in traversal order. -/
structure Space where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  inv : {x y : Obj} → Hom x y → Hom y x
  id_comp : ∀ {x y} (p : Hom x y), comp (id x) p = p
  comp_id : ∀ {x y} (p : Hom x y), comp p (id y) = p
  comp_inv : ∀ {x y} (p : Hom x y), comp p (inv p) = id x
  inv_comp : ∀ {x y} (p : Hom x y), comp (inv p) p = id y
  assoc : ∀ {x y z a} (p : Hom x y) (q : Hom y z) (r : Hom z a),
    comp (comp p q) r = comp p (comp q r)

attribute [simp] Space.id_comp Space.comp_id Space.comp_inv Space.inv_comp

namespace Space
variable (G : Space.{u,v}) {x y z : G.Obj}

@[simp] theorem comp_cancel (p : G.Hom x y) (q : G.Hom x z) :
    G.comp p (G.comp (G.inv p) q) = q := by rw [← G.assoc, G.comp_inv, G.id_comp]

@[simp] theorem inv_cancel (p : G.Hom x y) (q : G.Hom y z) :
    G.comp (G.inv p) (G.comp p q) = q := by rw [← G.assoc, G.inv_comp, G.id_comp]

theorem inv_unique (p : G.Hom x y) (q : G.Hom y x) (e : G.comp p q = G.id x) :
    G.inv p = q := by rw [← G.inv_cancel p q, e, G.comp_id]

@[simp] theorem inv_id (x : G.Obj) : G.inv (G.id x) = G.id x :=
  G.inv_unique _ _ (G.comp_id _)

@[simp] theorem inv_inv (p : G.Hom x y) : G.inv (G.inv p) = p :=
  G.inv_unique _ _ (G.inv_comp _)

@[simp] theorem inv_mul (p : G.Hom x y) (q : G.Hom y z) :
    G.inv (G.comp p q) = G.comp (G.inv q) (G.inv p) := by
  apply G.inv_unique
  rw [G.assoc, G.comp_cancel, G.comp_inv]

def cast (e : x = y) : G.Hom x y := e ▸ G.id x

@[simp] theorem cast_refl (x : G.Obj) : G.cast (rfl : x = x) = G.id x := rfl

@[simp] theorem cast_symm (e : x = y) : G.cast e.symm = G.inv (G.cast e) := by
  cases e; simp

theorem cast_trans (e : x = y) (h : y = z) : G.cast (e.trans h) = G.comp (G.cast e) (G.cast h) := by
  cases e; simp

/-- A family of sets determines a universe on its codes. -/
abbrev codes {C : Type u} (El : C → Type v) : Space.{u,v} where
  Obj := C
  Hom a b := Iso (El a) (El b)
  id _ := .refl _
  comp p q := p.trans q
  inv p := p.symm
  id_comp _ := rfl
  comp_id _ := rfl
  comp_inv p := Iso.ext p.left
  inv_comp p := Iso.ext p.right
  assoc _ _ _ := rfl

abbrev sets : Space.{u+1,u} := codes (C := Type u) _root_.id

/-- A discrete space permits only equality edges. -/
def discrete (A : Type u) : Space.{u,0} where
  Obj := A
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp p q := ⟨p.down.trans q.down⟩
  inv p := ⟨p.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_inv _ := rfl
  inv_comp _ := rfl
  assoc _ _ _ := rfl

end Space
end Jihoo.Kan
