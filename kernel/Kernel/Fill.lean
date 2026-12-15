import Kernel.Cube
import Kernel.Extension

namespace Jihoo
open Tm

def Dim.Wall.map (f : Dim → Tm) (w : Dim.Wall) : Side := ⟨w.condition, f w.value⟩

variable {Γ : Ctx} {a p : Tm} {walls : List Dim.Wall} {r : Dim}

theorem Dim.Extends.fills (ok : r.Extends walls) (f : Dim → Tm) (h : HasType Γ (f r) a)
    (respects : ∀ θ v, r.subst θ = v.subst θ → (f r).dsub θ = (f v).dsub θ) :
    Fills Γ a (f r) (walls.map (Dim.Wall.map f)) := by
  refine ⟨h, ?_⟩
  intro s mem θ e
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
  have eq := respects θ w.value (ok w hw θ e)
  simp only [Dim.Wall.map, ← eq]
  exact ⟨h.dsub θ, .refl _⟩

/-- Evaluating a line at an extending coordinate fills the corresponding
    boundary. The family may vary with the coordinate. -/
theorem HasType.fillLine (hp : HasType Γ p (.line a)) (ok : r.Extends walls) :
    Fills Γ (a.dinst r) (.dapp p r) (walls.map (Dim.Wall.map (Tm.dapp p))) :=
  ok.fills (Tm.dapp p) (.dapp hp) fun θ _ e => by simp only [Tm.dsub, e]

inductive FillError where
  | line (error : Failure)
  | incompatible
  deriving DecidableEq, Repr

def fillLineIn (wf : WellFormed Γ) (a p : Tm) (walls : List Dim.Wall) :
    Except FillError { r : Dim // r.Extends walls ∧
      Fills Γ (a.dinst r) (.dapp p r) (walls.map (Dim.Wall.map (Tm.dapp p))) } :=
  match checkIn wf (.line a) p with
  | .error e => .error (.line e)
  | .ok h =>
    match Dim.solve walls with
    | none => .error .incompatible
    | some sol => .ok ⟨sol.val, sol.property, h.property.2.fillLine sol.property⟩

def fillLine := fillLineIn .nil

theorem fillLineIn_iff (wf : WellFormed Γ) (a p : Tm) (walls : List Dim.Wall) :
    (fillLineIn wf a p walls).isOk ↔ HasType Γ p (.line a) ∧ Dim.Compatible walls := by
  rw [← checkIn_iff wf, ← Dim.solve_iff]
  unfold fillLineIn
  cases checkIn wf (line a) p <;> cases Dim.solve walls <;> simp <;> rfl

theorem fillLine_iff (a p : Tm) (walls : List Dim.Wall) :
    (fillLine a p walls).isOk ↔ HasType [] p (.line a) ∧ Dim.Compatible walls :=
  fillLineIn_iff .nil a p walls

end Jihoo
