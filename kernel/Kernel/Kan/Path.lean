import Kernel.Kan.Box

/-! First-class paths have actual interval diagrams as well as specified
    endpoints. The edge from zero to one controls transport. -/
namespace Jihoo.Kan
universe u v w
variable {G : Space.{u,v}} {x y z : G.Obj}

structure Path (G : Space.{u,v}) (x y : G.Obj) where
  line : Cube G Dim
  zero : line.obj Dim.zero = x
  one : line.obj Dim.one = y

namespace Path

def arrow (p : Path G x y) : G.Hom x y :=
  G.comp (G.cast p.zero.symm) (G.comp (p.line.edge Dim.zero Dim.one) (G.cast p.one))

def refl (G : Space) (x : G.Obj) : Path G x x := ⟨Cube.const G Dim x, rfl, rfl⟩

@[simp] theorem arrow_refl (G : Space) (x : G.Obj) : (refl G x).arrow = G.id x := by
  simp [refl, arrow, Cube.const]

def reverse (p : Path G x y) : Path G y x :=
  ⟨p.line.reindex Dim.rev, p.one, p.zero⟩

@[simp] theorem reverse_reverse (p : Path G x y) : p.reverse.reverse = p := by
  cases p with
  | mk line _ _ =>
    have e : Dim.rev ∘ Dim.rev = id := funext fun _ => Dim.rev_rev _
    have h : (line.reindex Dim.rev).reindex Dim.rev = line := by
      rw [Cube.reindex_reindex, e]; rfl
    simp only [reverse]; congr 1

@[simp] theorem arrow_reverse (p : Path G x y) : p.reverse.arrow = G.inv p.arrow := by
  obtain ⟨c, rfl, rfl⟩ := p
  change G.comp (G.id _) (G.comp (c.edge Dim.one Dim.zero) (G.id _)) = _
  simp [arrow]

private def fromEdge (p : G.Hom x y) (r : Dim) : Leg G x :=
  if r = Dim.one then ⟨y,p⟩ else .stay G x

/-- Choose a path with a given action. Different diagrams can have the
    same action. Their relation by a square is proved separately. -/
def ofEdge (p : G.Hom x y) : Path G x y :=
  ⟨Cube.fan (fromEdge p), rfl, rfl⟩

@[simp] theorem arrow_ofEdge (p : G.Hom x y) : (ofEdge p).arrow = p := by
  change G.comp (G.id x) (G.comp (G.comp (G.inv (G.id x)) (G.comp (G.id x) p)) (G.id y)) = p
  simp

def ua {C : Type u} {El : C → Type v} {a b : C} (e : Iso (El a) (El b)) :
    Path (Space.codes El) a b := ofEdge e

def seg (p : Path G x y) (r s : Dim) : Path G (p.line.obj r) (p.line.obj s) :=
  ⟨p.line.reindex (fun i => ((i.rev).meet r).join (i.meet s)),
    by simp [Cube.reindex, Dim.zero],
    by simp [Cube.reindex, Dim.zero, Dim.one]⟩

end Path

namespace Family
variable (A : Family.{u,v,w} G) (p : Path G x y)

/-- Transport is defined for every path in the base of the family. -/
def transport (a : A.fiber x) : A.fiber y := A.move p.arrow a

@[simp] theorem transport_refl (a : A.fiber x) : A.transport (Path.refl G x) a = a := by
  simp [transport]

@[simp] theorem back (a : A.fiber x) : A.transport p.reverse (A.transport p a) = a := by
  simp [transport]

@[simp] theorem forth (b : A.fiber y) : A.transport p (A.transport p.reverse b) = b := by
  simp [transport]

def along (a : A.fiber x) : Element A p.line :=
  Element.extend A p.line Dim.zero (A.move (G.cast p.zero.symm) a)

@[simp] theorem along_zero (a : A.fiber x) :
    A.move (G.cast p.zero) ((A.along p a).val Dim.zero) = a := by
  rw [along, Element.extend_at, G.cast_symm p.zero, A.right]

theorem along_one (a : A.fiber x) :
    A.move (G.cast p.one) ((A.along p a).val Dim.one) = A.transport p a := by
  simp only [along, Element.extend, transport, Path.arrow, A.move_comp]

end Family

/-- A dependent path is a section with both endpoints fixed. -/
structure PathP (A : Family.{u,v,w} G) (p : Path G x y) (a : A.fiber x) (b : A.fiber y) where
  sectionAlong : Element A p.line
  zero : A.move (G.cast p.zero) (sectionAlong.val Dim.zero) = a
  one : A.move (G.cast p.one) (sectionAlong.val Dim.one) = b

namespace PathP
variable {A : Family.{u,v,w} G} {p : Path G x y} {a : A.fiber x} {b : A.fiber y}

def lift (A : Family G) (p : Path G x y) (a : A.fiber x) : PathP A p a (A.transport p a) :=
  ⟨A.along p a, A.along_zero p a, A.along_one p a⟩

theorem unique (s : PathP A p a b) : s.sectionAlong = A.along p a := by
  obtain ⟨v,rfl,_⟩ := s
  rw [Family.along, G.cast_symm p.zero, A.left]
  exact (v.unique _).symm

theorem result (s : PathP A p a b) : A.transport p a = b := by
  rw [← A.along_one, ← s.unique]
  exact s.one

theorem exists_iff : Nonempty (PathP A p a b) ↔ A.transport p a = b := by
  constructor
  · exact fun ⟨s⟩ => s.result
  · rintro rfl; exact ⟨lift _ _ _⟩

end PathP

end Jihoo.Kan
