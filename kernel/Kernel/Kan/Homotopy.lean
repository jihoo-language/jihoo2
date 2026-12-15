import Kernel.Kan.Composition

/-! Two paths are homotopic relative to the endpoints when they bound
    a square with constant vertical sides. In a groupoid this relation
    is exactly agreement of actions. -/
namespace Jihoo.Kan
universe u v w
variable {G : Space.{u,v}} {x y z t : G.Obj}

namespace Path

def Homotopic (p q : Path G x y) :=
  ∃ c, Square.Boundary c p (refl G y) (refl G x) q

private def spoke (p : Path G x y) (i : Dim) : Leg G x :=
  (p.line.leg Dim.zero i).change p.zero

private theorem base (p : Path G x y) : p.spoke Dim.zero = Leg.stay G x := by
  simp [spoke]

private theorem tip (p : Path G x y) : p.spoke Dim.one = ⟨y,p.arrow⟩ := by
  obtain ⟨c,rfl,rfl⟩ := p
  simp [spoke, Leg.change, arrow, Cube.leg]

private theorem rebuild (p : Path G x y) : Cube.fan p.spoke = p.line := by
  obtain ⟨c,rfl,_⟩ := p
  exact c.fan_leg _

private def bridge (p q : Path G x y) : Square G :=
  Cube.fan (fun ij : Dim × Dim => if ij.2 = Dim.one then q.spoke ij.1 else p.spoke ij.1)

theorem homotopic_iff {p q : Path G x y} : Homotopic p q ↔ p.arrow = q.arrow := by
  constructor
  · rintro ⟨c,h⟩
    simpa using h.commutes
  · intro e
    refine ⟨bridge p q, ?_, ?_, ?_, ?_⟩
    · exact rebuild p
    · change Cube.fan (fun j : Dim => if j = Dim.one then q.spoke Dim.one
        else p.spoke Dim.one) = Cube.const G Dim y
      simp only [tip, e, ite_self]
      exact Cube.fan_const _
    · change Cube.fan (fun j : Dim => if j = Dim.one then q.spoke Dim.zero
        else p.spoke Dim.zero) = Cube.const G Dim x
      simp only [base, ite_self]
      exact Cube.fan_const _
    · exact rebuild q

theorem assoc (p : Path G x y) (q : Path G y z) (r : Path G z t) :
    Homotopic ((p.trans q).trans r) (p.trans (q.trans r)) :=
  homotopic_iff.mpr (by simp [G.assoc])

theorem cancel (p : Path G x y) : Homotopic (p.trans p.reverse) (refl G x) :=
  homotopic_iff.mpr (by simp)

theorem right_unit (p : Path G x y) : Homotopic (p.trans (refl G y)) p :=
  homotopic_iff.mpr (by simp)

theorem left_unit (p : Path G x y) : Homotopic ((refl G x).trans p) p :=
  homotopic_iff.mpr (by simp)

theorem Homotopic.transport {p q : Path G x y} (h : Homotopic p q) (A : Family.{u,v,w} G)
    (a : A.fiber x) : A.transport p a = A.transport q a := by
  rw [Family.transport, homotopic_iff.mp h]; rfl

abbrev Class (G : Space) (x y : G.Obj) := Quot (@Homotopic G x y)

def classOf (p : Path G x y) : Class G x y := Quot.mk _ p

def action : Class G x y → G.Hom x y :=
  Quot.lift arrow (fun _ _ h => homotopic_iff.mp h)

def classify (G : Space) (x y : G.Obj) : Iso (Class G x y) (G.Hom x y) where
  toFun := action
  invFun p := classOf (ofEdge p)
  left c := Quot.inductionOn c fun p => Quot.sound (homotopic_iff.mpr (arrow_ofEdge p.arrow))
  right e := arrow_ofEdge e

/-- In this universe of sets the map from paths modulo endpoint-fixed
    squares to equivalences has a computational two-sided inverse. -/
def univalence {C : Type u} (El : C → Type v) (a b : C) :
    Iso (Class (Space.codes El) a b) (Iso (El a) (El b)) := classify (Space.codes El) a b

section
variable {C : Type u} {El : C → Type v} {a b : C}

@[simp] theorem ua_beta (e : Iso (El a) (El b)) (x : El a) :
    (Family.decode El).transport (ua (El := El) (a := a) (b := b) e) x = e.toFun x := rfl

theorem ua_eta (p : Path (Space.codes El) a b) :
    Homotopic (ua p.arrow) p := homotopic_iff.mpr (arrow_ofEdge _)

end
end Path
end Jihoo.Kan
