import Kernel.Kan.Cube

/-! Fill a compatible collection of walls over a given cap. Each wall
    supplies the vertical edges on its face. The cap determines how to
    connect their sources, hence also their targets. -/
namespace Jihoo.Kan
universe u v w t s
variable {G : Space.{u,v}} {X : Type w} {Y : Type t}

/-- An interval with a specified initial point and a free end. -/
structure Ray (G : Space.{u,v}) (x : G.Obj) where
  leg : Dim → Leg G x
  start : leg Dim.zero = Leg.stay G x

attribute [simp] Ray.start

namespace Ray
variable {x y : G.Obj}

def stay (G : Space) (x : G.Obj) : Ray G x := ⟨fun _ => Leg.stay G x, rfl⟩
def ofCube (c : Cube G Dim) : Ray G (c.obj Dim.zero) := ⟨c.leg Dim.zero, c.leg_self _⟩
def line (p : Ray G x) := Cube.fan p.leg
def change (e : x = y) (p : Ray G x) : Ray G y := e ▸ p

@[simp] theorem line_ofCube (c : Cube G Dim) : (ofCube c).line = c := c.fan_leg _

@[simp] theorem line_change (e : x = y) (p : Ray G x) : (p.change e).line = p.line := by
  cases e; rfl

@[simp] theorem line_stay (G : Space) (x : G.Obj) : (stay G x).line = Cube.const G Dim x :=
  (Cube.const G Dim x).adjust_stay

end Ray

variable {cap : Cube G X}

structure Wall (cap : Cube G X) where
  face : X → Bool
  side : ∀ i, face i → Ray G (cap.obj i)

def Wall.reindex (wall : Wall cap) (f : Y → X) : Wall (cap.reindex f) :=
  ⟨wall.face ∘ f, fun i => wall.side (f i)⟩

def Compatible (walls : List (Wall cap)) :=
  ∀ i, ∀ a ∈ walls, ∀ b ∈ walls, ∀ ha hb, a.side i ha = b.side i hb

structure Box (cap : Cube G X) where
  walls : List (Wall cap)
  agree : Compatible walls

namespace Box
variable (box : Box cap)

private def choose (i : X) : List (Wall cap) → Ray G (cap.obj i)
  | [] => Ray.stay G _
  | wall :: rest => if h : wall.face i then wall.side i h else choose i rest

def ray (i : X) := choose i box.walls

theorem on_face {w : Wall cap} (hw : w ∈ box.walls) {i : X} (h : w.face i) :
    box.ray i = w.side i h := by
  obtain ⟨walls, ok⟩ := box
  change w ∈ walls at hw
  change choose i walls = _
  induction walls with
  | nil => cases hw
  | cons v rest ih =>
    rw [choose]
    split
    · exact ok i v (.head _) w hw _ h
    · rename_i off
      rcases List.mem_cons.mp hw with e | m
      · exact (off (e ▸ h)).elim
      · exact ih (fun j a ma b mb => ok j a (.tail _ ma) b (.tail _ mb)) m

theorem off_face {i : X} (h : ∀ w ∈ box.walls, ¬ w.face i) :
    box.ray i = Ray.stay G _ := by
  unfold ray
  generalize box.walls = walls at *
  induction walls with
  | nil => rfl
  | cons w ws ih =>
    rw [choose, dite_eq_right (h w (.head _))]
    exact ih (fun t m => h t (.tail _ m))

def single (w : Wall cap) : Box cap where
  walls := [w]
  agree := by
    intro i a ha b hb h k
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    rfl

theorem single_off (w : Wall cap) {i : X} (off : ¬ w.face i) :
    (single w).ray i = Ray.stay G _ := by
  rw [ray, single, choose, dite_eq_right off, choose]

def leg (x : X × Dim) := (box.ray x.1).leg x.2

def hfill : Cube G (X × Dim) := (cap.reindex Prod.fst).adjust box.leg

def slice (r : Dim) := box.hfill.reindex (fun i => (i,r))
def hcomp := box.slice Dim.one

@[simp] theorem bottom : box.slice Dim.zero = cap := by
  change cap.adjust (fun i => (box.ray i).leg Dim.zero) = _
  simp

theorem vertical (i : X) : box.hfill.reindex (fun r => (i,r)) = (box.ray i).line := by
  change (cap.reindex (fun _ : Dim => i)).adjust (box.ray i).leg = _
  -- The constant diagram and the cap restricted at i have the same points.
  refine Cube.ext ?_ ?_
  · intro _; rfl
  simp [Cube.adjust, Ray.line, Cube.fan, Cube.const, Cube.reindex]

theorem side {w : Wall cap} (hw : w ∈ box.walls) {i : X} (h : w.face i) :
    box.hfill.reindex (fun r => (i,r)) = (w.side i h).line := by
  rw [box.vertical i, box.on_face hw h]

theorem top_on_face {w : Wall cap} (hw : w ∈ box.walls) {i : X} (h : w.face i) :
    box.hcomp.obj i = (w.side i h).line.obj Dim.one :=
  congrArg (fun c => Cube.obj c Dim.one) (box.side hw h)

def reindex (f : Y → X) : Box (cap.reindex f) where
  walls := box.walls.map (fun w => w.reindex f)
  agree := by
    intro i a ma b mb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ma
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp mb
    exact box.agree (f i) a ha b hb

@[simp] theorem ray_reindex (f : Y → X) (i : Y) :
    (box.reindex f).ray i = box.ray (f i) := by
  change choose i (box.walls.map (fun w => w.reindex f)) = choose (f i) box.walls
  generalize box.walls = walls
  induction walls with
  | nil => rfl
  | cons w rest ih =>
    rw [List.map, choose, choose, ih]; rfl

theorem hfill_reindex (f : Y → X) :
    (box.reindex f).hfill = box.hfill.reindex (fun x => (f x.1,x.2)) := by
  have e : (box.reindex f).leg = (fun i : Y × Dim => box.leg (f i.1,i.2)) := by
    funext i; simp [leg]
  exact congrArg ((cap.reindex f).reindex Prod.fst).adjust e

theorem hcomp_reindex (f : Y → X) :
    (box.reindex f).hcomp = box.hcomp.reindex f := by
  unfold hcomp slice
  rw [hfill_reindex]; rfl

/-- Lift an element of the cap through all the walls simultaneously. -/
def fill {A : Family.{u,v,s} G} (u : Element A cap) : Element A box.hfill :=
  (u.reindex Prod.fst).adjust box.leg

def comp {A : Family.{u,v,s} G} (u : Element A cap) : Element A box.hcomp :=
  (box.fill u).reindex (fun i => (i,Dim.one))

theorem comp_at {A : Family.{u,v,s} G} (u : Element A cap) (i : X)
    {p : Ray G (cap.obj i)} (h : box.ray i = p) :
    (box.comp u).val i ≍ A.move (p.leg Dim.one).edge (u.val i) := by cases h; rfl

end Box

/-- All substitutions of the ambient dimensions. -/
abbrev Stage := Nat → Dim

def face (condition : Dim) (θ : Stage) : Bool := decide (condition.subst θ = Dim.one)

theorem face_iff {condition : Dim} {θ : Stage} :
    face condition θ ↔ ∃ c ∈ condition.faces, Face.Holds c θ := by simp [face, Dim.face_iff]

def restrict (θ η : Stage) : Stage := Dim.subst η ∘ θ

theorem face_subst (condition : Dim) (θ : Stage) :
    face (condition.subst θ) = face condition ∘ restrict θ := by
  funext η; unfold face; rw [Dim.subst_subst]; rfl

end Jihoo.Kan
