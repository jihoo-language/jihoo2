import Kernel.Model
import Kernel.Contract

namespace Jihoo
open Tm

variable {t u v : Tm}

private def passes (n : Nat) (t : Tm) : Tm :=
  match n with
  | 0 => t
  | k+1 => passes k t.dev

private theorem parallel_passes (p : Par t u) (n : Nat) : Par (passes n t) (passes n u) := by
  induction n generalizing t u with
  | zero => exact p
  | succ _ ih => exact ih p.triangle.triangle

/-- A parallel path to a normal form gives an upper bound on the
    number of complete developments needed to reach that same form. -/
private theorem reaches (p : Steps t v) (d : v.normal) : ∃ n, passes n t = v := by
  induction p with
  | refl => exact ⟨0, rfl⟩
  | step q _ ih =>
    obtain ⟨n, rfl⟩ := ih d
    exact ⟨n+1, ((parallel_passes q.triangle n).normal d).symm⟩

def Tm.Develops (u t : Tm) := ¬ t.normal ∧ u = t.dev

theorem Normalizes.terminates (h : Normalizes t) : Acc Tm.Develops t := by
  obtain ⟨v, p, d⟩ := h
  obtain ⟨n, rfl⟩ := reaches p d
  clear p
  induction n generalizing t with
  | zero => exact .intro t fun _ h => (h.1 d).elim
  | succ n ih =>
    refine .intro t ?_
    rintro _ ⟨_, rfl⟩
    exact ih d

abbrev NormalForm (t : Tm) := { u // Steps t u ∧ u.normal }

private local instance : WellFoundedRelation { t // Normalizes t } where
  rel := InvImage Tm.Develops Subtype.val
  wf := ⟨fun t => InvImage.accessible Subtype.val t.property.terminates⟩

private def finish (t : Tm) (h : Normalizes t) : NormalForm t :=
  if d : t.normal then ⟨t, .refl _, d⟩
  else
    have p := (Par.refl t).triangle
    let v := finish t.dev (h.conv p.steps.conv)
    ⟨v.val, .step p v.property.1, v.property.2⟩
termination_by (⟨t, h⟩ : { u // Normalizes u })
decreasing_by exact ⟨d, rfl⟩

/-- Try substitution with immediate contraction before the complete
    development loop. Both reductions preserve the same normal form. -/
def normalize (t : Tm) (h : Normalizes t) : NormalForm t :=
  if done : t.normal then ⟨t, .refl _, done⟩
  else
    let v := finish t.fuse (h.conv t.fuse_steps.conv)
    ⟨v.val, t.fuse_steps.trans v.property.1, v.property.2⟩

theorem normalForm_unique (a : NormalForm t) (b : NormalForm u) (eq : Conv t u) :
    a.val = b.val :=
  (a.property.1.conv.symm.trans (eq.trans b.property.1.conv)).normal a.property.2 b.property.2

end Jihoo
