import Kernel.Kan

/-! Transport around a nontrivial loop, between different types,
    and through an open box whose side depends on a face. -/
namespace Jihoo.Examples
open Kan

def negation : Iso Bool Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

def notPath : Path Space.sets Bool Bool := Path.ua negation

theorem not_action (b : Bool) : Family.elements.transport notPath b = !b := rfl

theorem not_nontrivial : ¬ Path.Homotopic notPath (Path.refl Space.sets Bool) := by
  intro h
  have e := h.transport Family.elements true
  cases e

theorem not_twice : Path.Homotopic (notPath.trans notPath) (Path.refl Space.sets Bool) := by
  apply Path.homotopic_iff.mpr
  apply (Path.arrow_trans notPath notPath).trans
  exact (Iso.ext (A := Bool) (B := Bool) Bool.not_not).trans
    (Path.arrow_refl Space.sets Bool).symm

def optional : Iso Bool (Option Unit) where
  toFun b := if b then some () else none
  invFun x := x.isSome
  left b := by cases b <;> rfl
  right x := by cases x <;> rfl

def optionPath : Path Space.sets Bool (Option Unit) := Path.ua optional
def changeType := notPath.trans optionPath

theorem change_action (b : Bool) :
    Family.elements.transport changeType b = if b then none else some () := by
  unfold changeType
  apply (Family.transport_trans Family.elements notPath optionPath b).trans
  cases b <;> rfl

def liftedTrue : PathP Family.elements notPath true false := PathP.lift Family.elements notPath true

theorem wrong_true : ¬ Nonempty (PathP Family.elements notPath true true) := by
  intro h
  cases PathP.exists_iff.mp h

-- A two-sided box in the universe. Its bottom consists of Booleans.
-- Put the negation loop on i = 0 and change type on i = 1.
def base := Cube.const Space.sets Stage Bool
def wall (φ : Dim) {T : Type} (p : Path Space.sets Bool T) : Wall base where
  face := face φ
  side _ _ := (Ray.ofCube p.line).change p.zero

def west := wall (Dim.var 0).rev notPath
def east := wall (Dim.var 0) optionPath

private theorem disjoint {θ : Stage} (h : west.face θ) (k : east.face θ) : False := by
  have a : (θ 0).rev = Dim.one := by simpa [west, wall, face] using h
  have b : θ 0 = Dim.one := by simpa [east, wall, face] using k
  rw [b] at a
  cases a

def twoWalls : Box base where
  walls := [west,east]
  agree := by
    intro θ a ma b mb h k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb
    rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
    · rfl
    · exact (disjoint h k).elim
    · exact (disjoint k h).elim
    · rfl

def initial (b : Bool) : Element Family.elements base := ⟨fun _ => b, fun _ _ => rfl⟩

theorem west_test : west.face (Dim.single Dim.zero) = true := by cbv
theorem east_test : east.face (Dim.single Dim.one) = true := by cbv

theorem west_value (b : Bool) :
    (twoWalls.comp (initial b)).val (Dim.single Dim.zero) ≍ (!b : Bool) :=
  twoWalls.comp_at (initial b) _ (twoWalls.on_face (w := west) (.head _) west_test)

theorem east_value (b : Bool) :
    (twoWalls.comp (initial b)).val (Dim.single Dim.one) ≍ optional.toFun b :=
  twoWalls.comp_at (initial b) _ (twoWalls.on_face (w := east) (.tail _ (.head _)) east_test)

theorem generic_value (b : Bool) :
    (twoWalls.comp (initial b)).val Dim.var ≍ b := by
  have h : twoWalls.ray Dim.var = Ray.stay _ _ := by
    apply twoWalls.off_face
    intro w m
    simp only [twoWalls, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> cbv
  exact twoWalls.comp_at (initial b) _ h

end Jihoo.Examples
