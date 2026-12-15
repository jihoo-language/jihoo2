import Kernel.Kan.Family
import Kernel.Face

/-! A cube labels each coordinate with a point and each directed
    segment with an edge. The two routes across a square must agree. -/
namespace Jihoo.Kan
universe u v w t s

structure Cube (G : Space.{u,v}) (X : Type w) where
  obj : X → G.Obj
  edge : (i j : X) → G.Hom (obj i) (obj j)
  refl : ∀ i, edge i i = G.id (obj i)
  seq : ∀ i j k, G.comp (edge i j) (edge j k) = edge i k

attribute [simp] Cube.refl Cube.seq

variable {G : Space.{u,v}} {X : Type w} {Y : Type t} {Z : Type s}

/-- A change of point, recording how to get there. -/
structure Leg (G : Space.{u,v}) (x : G.Obj) where
  tip : G.Obj
  edge : G.Hom x tip

namespace Leg
variable {x y z : G.Obj}

def stay (G : Space) (x : G.Obj) : Leg G x := ⟨x, G.id x⟩

def prepend (p : G.Hom x y) (l : Leg G y) : Leg G x := ⟨l.tip, G.comp p l.edge⟩

def change (h : x = y) (l : Leg G x) : Leg G y := h ▸ l

@[simp] theorem change_stay (h : x = y) : (stay G x).change h = stay G y := by cases h; rfl

theorem change_eq (h : x = y) (l : Leg G x) : l.change h = l.prepend (G.cast h.symm) := by
  cases h; simp [prepend, change]

end Leg

namespace Cube
variable (a : Cube G X)

def const (G : Space) (X : Type w) (x : G.Obj) : Cube G X where
  obj _ := x
  edge _ _ := G.id x
  refl _ := rfl
  seq _ _ _ := G.id_comp _

def reindex (f : Y → X) : Cube G Y where
  obj i := a.obj (f i)
  edge i j := a.edge (f i) (f j)
  refl _ := a.refl _
  seq _ _ _ := a.seq _ _ _

@[simp] theorem reindex_id : a.reindex id = a := rfl
theorem reindex_reindex (f : Y → X) (g : Z → Y) : (a.reindex f).reindex g = a.reindex (f ∘ g) := rfl

@[simp] theorem inv (i j : X) : G.inv (a.edge i j) = a.edge j i :=
  G.inv_unique _ _ (by simp)

theorem ext {a b : Cube G X} (h : ∀ i, a.obj i = b.obj i)
    (k : ∀ i j, G.comp (a.edge i j) (G.cast (h j)) = G.comp (G.cast (h i)) (b.edge i j)) :
    a = b := by
  cases a; cases b
  cases funext h
  simp only [Space.cast_refl, Space.comp_id, Space.id_comp] at k
  congr 1
  exact funext fun i => funext (k i)

/-- Use the given edge at each point to transport the whole diagram.
    The definition fixes every horizontal, vertical and diagonal edge. -/
def adjust (f : ∀ i, Leg G (a.obj i)) : Cube G X where
  obj i := (f i).tip
  edge i j := G.comp (G.inv (f i).edge) (G.comp (a.edge i j) (f j).edge)
  refl i := by simp
  seq i j k := by simp only [G.assoc, G.comp_cancel, ← G.assoc (a.edge i j) (a.edge j k), a.seq]

@[simp] theorem adjust_stay : a.adjust (fun i => Leg.stay G (a.obj i)) = a := by
  refine ext ?_ ?_
  · intro i; rfl
  simp [adjust, Leg.stay]

theorem adjust_reindex (f : ∀ i, Leg G (a.obj i)) (g : Y → X) :
    (a.adjust f).reindex g = (a.reindex g).adjust (fun i => f (g i)) := rfl

def leg (i j : X) : Leg G (a.obj i) := ⟨_, a.edge i j⟩

@[simp] theorem leg_self (i : X) : a.leg i i = Leg.stay G (a.obj i) := by
  simp [leg, Leg.stay]

/-- An anchored family of edges determines a cube. -/
def fan {x : G.Obj} (f : X → Leg G x) : Cube G X := (const G X x).adjust f

theorem fan_leg (i : X) : fan (a.leg i) = a := by
  refine ext ?_ ?_
  · intro i; rfl
  simp [fan, leg, const, adjust]

end Cube

namespace Cube
variable (a : Cube G X) {x y z : G.Obj}

def route (i j : X) (h : a.obj i = x) (k : a.obj j = y) : G.Hom x y :=
  G.comp (G.cast h.symm) (G.comp (a.edge i j) (G.cast k))

theorem route_seq (i j k : X) (hx : a.obj i = x) (hy : a.obj j = y) (hz : a.obj k = z) :
    G.comp (a.route i j hx hy) (a.route j k hy hz) = a.route i k hx hz := by
  subst x; subst y; subst z; simp [route]

theorem fan_const {x : G.Obj} (l : Leg G x) :
    fan (fun _ : X => l) = const G X l.tip := by
  refine ext ?_ ?_
  · intro _; rfl
  simp [fan, const, adjust]

end Cube

/-- A section of a family on a cube must respect all segments. -/
structure Element (A : Family.{u,v,s} G) (c : Cube G X) where
  val : (i : X) → A.fiber (c.obj i)
  natural : ∀ i j, A.move (c.edge i j) (val i) = val j

namespace Element
variable {A : Family.{u,v,s} G} {c : Cube G X}

@[ext] theorem ext {u v : Element A c} (h : ∀ i, u.val i = v.val i) : u = v := by
  cases u; cases v; cases funext h; rfl

def reindex (u : Element A c) (f : Y → X) : Element A (c.reindex f) :=
  ⟨fun i => u.val (f i), fun i j => u.natural (f i) (f j)⟩

def extend (A : Family G) (c : Cube G X) (i : X) (x : A.fiber (c.obj i)) : Element A c where
  val j := A.move (c.edge i j) x
  natural j k := by rw [← A.move_comp, c.seq]

@[simp] theorem extend_at (i : X) (x : A.fiber (c.obj i)) :
    (extend A c i x).val i = x := by simp [extend]

theorem unique (i : X) (u : Element A c) : extend A c i (u.val i) = u :=
  ext (u.natural i)

def adjust (u : Element A c) (f : ∀ i, Leg G (c.obj i)) : Element A (c.adjust f) where
  val i := A.move (f i).edge (u.val i)
  natural i j := by
    simp only [Cube.adjust, A.move_comp, A.left, u.natural]

end Element
end Jihoo.Kan
