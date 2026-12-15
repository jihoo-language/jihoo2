import Kernel.Higher.Term

/-! A system has two uses of its guards. Checking values needs only
inhabited faces. Conversion also observes the entire interval extent. -/
namespace Jihoo

/-- An empty side cannot become active after specializing a cube. -/
theorem Dim.noFaces_subst {r : Dim} (h : r.faces = []) (θ : Nat → Dim) :
    (r.subst θ).faces = [] := by
  cases eq : (r.subst θ).faces with
  | nil => rfl
  | cons f fs =>
    have hf : f ∈ (r.subst θ).faces := by simp [eq]
    have e := restrict_face hf
    rw [subst_subst] at e
    obtain ⟨_,mem,_⟩ := covers e
    simp [h] at mem

namespace Higher.Term

def guardOf (f : Face) := f.foldr (fun k s => (Dim.atom k).meet s) Dim.one

def extent : Term → Dim
  | .cons r _ w => r.join w.extent
  | _ => .zero

/-- Keep even inconsistent clauses when decomposing a box. -/
def expand : Term → Term
  | .cons r x w => r.clauses.foldr (fun f t => .cons (guardOf f) x t) w.expand
  | _ => .nil

/-- The values of a box range only over inhabited faces. Dimension
substitution can split one patch into several or make it empty. -/
def refine : Term → Term
  | .cons r x w => r.faces.foldr (fun f t => .cons (guardOf f) x t) w.refine
  | _ => .nil

private theorem guard_eval (ρ : Dim.Env) (f : Face) :
    (guardOf f).eval ρ ↔ ∀ k ∈ f, ρ k = true := by
  induction f with
  | nil => simp [guardOf,Dim.one]
  | cons k f ih =>
    change ((Dim.atom k).meet (guardOf f)).eval ρ ↔ _
    simp [ih]

private theorem expanded (ρ : Dim.Env) (fs : List Face) (x w : Term) :
    (fs.foldr (fun f t => cons (guardOf f) x t) w).extent.eval ρ ↔
      (∃ f ∈ fs, ∀ k ∈ f, ρ k = true) ∨ w.extent.eval ρ := by
  induction fs with
  | nil => simp
  | cons k fs ih => simp [extent,guard_eval,ih,or_assoc]

theorem extent_expand (w : Term) : w.expand.extent = w.extent := by
  induction w using expand.induct with
  | case1 r x w ih =>
    ext ρ
    rw [expand,extent.eq_1,Dim.eval_join,Bool.eq_iff_iff,expanded,ih,
      Bool.or_eq_true,Dim.eval_iff ρ r]
  | case2 t ne => rw [expand.eq_2 t ne,extent.eq_2 t ne]; rfl

/-- Read the body of each wall in its own face context. -/
def sections : Term → List (Dim × Term)
  | .cons r (.line t) w =>
    (r.clauses.map fun f =>
      (guardOf f, t.dsub (Dim.up (Face.subst f)))) ++ w.sections
  | _ => []

def sides (w : Term) := (w.sections.filter (fun p => !p.1.faces.isEmpty)).map Prod.snd

end Higher.Term
end Jihoo
