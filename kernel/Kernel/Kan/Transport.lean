import Kernel.Kan.Path

/-! Generalized transport through a varying cube, relative to a face.
    Every vertical lift in a set-valued family is unique, so a wall
    starting at the cap must agree throughout the interval. -/
namespace Jihoo.Kan
universe u v w t s
variable {G : Space.{u,v}} {X : Type w} {Y : Type t}

namespace Cube
variable (c : Cube G (X × Dim))

def layer (r : Dim) := c.reindex (fun i => (i,r))
def column (i : X) := c.reindex (fun r => (i,r))

/-- The *whole* vertical diagram must be constant on the face.
    Identical endpoints alone would allow nontrivial loops. -/
def Stationary (φ : X → Bool) :=
  ∀ i, φ i → ∀ r, c.leg (i,Dim.zero) (i,r) = Leg.stay G _

theorem stationary_iff (φ : X → Bool) :
    c.Stationary φ ↔ ∀ i, φ i → c.column i = Cube.const G Dim (c.obj (i,Dim.zero)) := by
  constructor
  · intro h i hi
    have e : (c.column i).leg Dim.zero = fun _ => Leg.stay G (c.obj (i,Dim.zero)) :=
      funext (h i hi)
    rw [← (c.column i).fan_leg Dim.zero]
    exact (congrArg Cube.fan e).trans (Cube.fan_const _)
  · intro h i hi r
    have constant (l : Cube G Dim) (x : G.Obj) (e : l = Cube.const G Dim x) :
        l.leg Dim.zero r = Leg.stay G _ := by subst l; rfl
    exact constant _ _ (h i hi)

theorem Stationary.reindex {c : Cube G (X × Dim)} {φ : X → Bool}
    (h : c.Stationary φ) (f : Y → X) :
    (c.reindex (fun p : Y × Dim => (f p.1,p.2))).Stationary (φ ∘ f) :=
  fun i => h (f i)

end Cube

namespace Element
variable {c : Cube G (X × Dim)} {A : Family.{u,v,s} G} (a : Element A (c.layer Dim.zero))

/-- Transport each point of the cap to every height. -/
def fill (c : Cube G (X × Dim)) (a : Element A (c.layer Dim.zero)) : Element A c where
  val p := A.move (c.edge (p.1,Dim.zero) p) (a.val p.1)
  natural p q := by
    let a₀ : A.fiber (c.obj (p.1,Dim.zero)) := a.val p.1
    refine (A.move_comp _ _ a₀).symm.trans ?_
    rw [c.seq, ← c.seq (p.1,Dim.zero) (q.1,Dim.zero) q, A.move_comp]
    exact congrArg (A.move (c.edge (q.1,Dim.zero) q)) (a.natural p.1 q.1)

@[simp] theorem fill_bottom : (fill c a).reindex (fun i => (i,Dim.zero)) = a := by
  ext i; simp [fill, reindex]; exact A.move_id _

/-- The lift matches each supplied wall at all heights, including its
    interior. This applies on any face on which the wall is defined. -/
theorem fill_wall (i : X) (side : Element A (c.column i))
    (start : side.val Dim.zero = a.val i) :
    (fill c a).reindex (fun r => (i,r)) = side := by
  apply ext
  intro r
  change A.move (c.edge (i,Dim.zero) (i,r)) (a.val i) = side.val r
  rw [← start]
  exact side.natural _ _

def comp (c : Cube G (X × Dim)) (a : Element A (c.layer Dim.zero)) :
    Element A (c.layer Dim.one) := (fill c a).reindex (fun i => (i,Dim.one))

theorem comp_reindex (f : Y → X) :
    (comp c a).reindex f =
      comp (c.reindex (fun p : Y × Dim => (f p.1,p.2))) (a.reindex f) := rfl

theorem fill_fixed {φ : X → Bool} (fixed : c.Stationary φ) (i : X) (onFace : φ i) (r : Dim) :
    A.point (c.obj (i,r)) ((fill c a).val (i,r)) =
      A.point (c.obj (i,Dim.zero)) (a.val i) := by
  let send (l : Leg G (c.obj (i,Dim.zero))) := A.point l.tip (A.move l.edge (a.val i))
  apply (congrArg send (fixed i onFace r)).trans
  exact congrArg (A.point _) (A.move_id _)

def transp (c : Cube G (X × Dim)) (φ : X → Bool) (fixed : c.Stationary φ)
    (a : Element A (c.layer Dim.zero)) :
    { b : Element A (c.layer Dim.one) // ∀ i, φ i →
      A.point (c.obj (i,Dim.one)) (b.val i) = A.point (c.obj (i,Dim.zero)) (a.val i) } :=
  ⟨comp c a, fun i h => fill_fixed a fixed i h _⟩

end Element
namespace Guard

/-- Check that a coordinate collapses to zero on every substitution
    satisfying the guard. A proof uses only the finite face cover. -/
def fixed (φ r : Dim) := φ.faces.all fun c => decide (r.subst (Face.subst c) = Dim.zero)

theorem fixed_iff {φ r : Dim} :
    fixed φ r ↔ ∀ θ, face φ θ → r.subst θ = Dim.zero := by
  simp only [fixed, List.all_eq_true, decide_eq_true_eq, face]
  constructor
  · intro h θ hx
    obtain ⟨c,m,e⟩ := Dim.covers hx
    have a := congrArg (Dim.subst θ) (h c m)
    rwa [Dim.subst_subst, e, Dim.zero, Dim.subst_endpoint] at a
  · exact fun h _ m => h _ (Dim.restrict_face m)

def vary (l : Cube G Dim) (r : Dim) : Cube G (Stage × Dim) :=
  l.reindex fun p => (r.subst p.1).meet p.2

/-- The test is sufficient independently of how the type line acts. -/
theorem stationary (l : Cube G Dim) {φ r : Dim} (h : fixed φ r) :
    (vary l r).Stationary (face φ) := by
  intro θ e i
  have k : (r.subst θ).meet Dim.zero = (r.subst θ).meet i := by
    rw [fixed_iff.mp h θ e, Dim.zero_meet, Dim.zero_meet]
  change l.leg ((r.subst θ).meet Dim.zero) ((r.subst θ).meet i) = Leg.stay G _
  rw [← k, l.leg_self]

/-- A line that records the entire coordinate. All its fibers contain
    one element, but its labels distinguish even non-vertex values. -/
def coordinates : Cube (Space.codes (fun _ : Dim => Unit)) Dim where
  obj := id
  edge _ _ := Iso.refl Unit
  refl _ := rfl
  seq _ _ _ := rfl

theorem coordinates_iff (φ r : Dim) :
    (vary coordinates r).Stationary (face φ) ↔ fixed φ r := by
  refine ⟨fun h => fixed_iff.mpr ?_, stationary _⟩
  intro θ e
  have a := congrArg Leg.tip (h θ e Dim.one)
  change (r.subst θ).meet Dim.one = (r.subst θ).meet Dim.zero at a
  simpa using a

end Guard

end Jihoo.Kan
