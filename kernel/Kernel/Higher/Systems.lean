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

/-- The arms are ordered only for evaluation. The checker compares
every pair of overlapping arms before using a system. -/
def active? : Term → Option Term
  | .cons r t w => if r = Dim.one then some t else w.active?
  | _ => none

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

/-- Refining a system preserves its domain of definition after
every substitution, even though the interval extent may change. -/
theorem refine_defined (w : Term) (θ : Nat → Dim) :
    w.refine.extent.subst θ = Dim.one ↔ w.extent.subst θ = Dim.one := by
  induction w using refine.induct with
  | case1 r x w ih =>
    have step (s : Dim) : (r.join s).subst θ = Dim.one ↔
        r.subst θ = Dim.one ∨ s.subst θ = Dim.one := by
      simp only [Dim.eq_one_iff,Dim.eval_subst,Dim.eval_join,Bool.or_eq_true]
    rw [refine,extent.eq_1,step,← ih,Dim.face_iff (d := r),Dim.eq_one_iff,Dim.eval_subst,expanded]
    simp only [Dim.literal_iff,Face.Holds,Dim.eq_one_iff (d := w.refine.extent.subst θ),
      Dim.eval_subst]
  | case2 t ne => rw [refine.eq_2 t ne,extent.eq_2 t ne]; rfl

theorem active_iff (w : Term) : w.active?.isSome ↔ w.extent = Dim.one := by
  induction w using extent.induct with
  | case1 r x w ih =>
    rw [active?,extent.eq_1]
    by_cases h : r = Dim.one
    · simp [h]
    · have e := mt (Dim.eq_one_iff (d := r)).mpr h
      rw [ite_eq_right h,ih,Dim.eq_one_iff,Dim.eq_one_iff (d := r.join w.extent),Dim.eval_join,
        Bool.or_eq_true,or_iff_right e]
  | case2 t ne =>
    rw [active?.eq_2 t ne,extent.eq_2 t ne]
    simp [Dim.eq_one_iff,Dim.zero]

theorem extent_dsub (w : Term) (θ : Nat → Dim) :
    (w.dsub θ).extent = w.extent.subst θ := by
  induction w using extent.induct with
  | case1 r x w ih =>
    have e : (cons r x w).dsub θ = cons (r.subst θ) (x.dsub θ) (w.dsub θ) := rfl
    rw [e,extent.eq_1,extent.eq_1,ih,Dim.subst_join]
  | case2 t ne =>
    rw [extent.eq_2 t ne]
    cases t <;> first
      | exact False.elim (ne _ _ _ rfl)
      | exact (Dim.subst_endpoint θ false).symm

/-- On any specialization of a checked Glue, a value is selected
exactly when its underlying type is a patch. -/
theorem parts_coverage {w u : Term} (h : w.refine.extent = u.extent) (θ : Nat → Dim) :
    (u.dsub θ).active?.isSome ↔ (w.dsub θ).active?.isSome := by
  rw [active_iff,active_iff,extent_dsub,extent_dsub,← h,refine_defined]

/-- Read the body of each wall in its own face context. -/
def sections : Term → List (Dim × Term)
  | .cons r (.line t) w =>
    (r.clauses.map fun f =>
      (guardOf f, t.dsub (Dim.up (Face.subst f)))) ++ w.sections
  | _ => []

def sides (w : Term) := (w.sections.filter (fun p => !p.1.faces.isEmpty)).map Prod.snd

end Higher.Term
end Jihoo
