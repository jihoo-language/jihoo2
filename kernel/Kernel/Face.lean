import Kernel.Interval

/-! A face condition is an interval expression required to equal one.
    A cover lists coordinate restrictions through which every solution
    factors, leaving all unspecified dimensions free. -/
namespace Jihoo

abbrev Face := List Dim.Literal

namespace Face
open Dim

def subst : Face → Nat → Dim
  | [], i => var i
  | k :: c, i => if i = k.index then endpoint (!k.negative) else subst c i

def Holds (c : Face) (θ : Nat → Dim) :=
  ∀ k ∈ c, θ k.index = endpoint (!k.negative)

def consistent (c : Face) : Bool :=
  c.all fun k => decide (subst c k.index = endpoint (!k.negative))

variable {c : Face} {θ : Nat → Dim}

theorem consistent_iff : consistent c ↔ Holds c (subst c) := by simp [consistent, Holds]

private theorem choose (h : Holds c θ) (i : Nat) :
    (∀ k ∈ c, k.index ≠ i) ∧ subst c i = var i ∨
      subst c i = θ i ∧ ∃ b, θ i = endpoint b := by
  induction c with
  | nil => exact .inl ⟨by simp, rfl⟩
  | cons k c ih =>
    by_cases e : i = k.index
    · subst i
      exact .inr ⟨by rw [subst, ite_eq_left rfl, h k (by simp)], _, h k (by simp)⟩
    · rw [subst, ite_eq_right e]
      rcases ih (fun j p => h j (List.mem_cons_of_mem _ p)) with ⟨ne, eq⟩ | eq
      · exact .inl ⟨by simpa using And.intro (Ne.symm e) ne, eq⟩
      · exact .inr eq

theorem Holds.consistent (h : Holds c θ) : Face.consistent c := by
  apply consistent_iff.mpr
  intro k mem
  rcases choose h k.index with ⟨ne, _⟩ | e
  · exact (ne k mem rfl).elim
  · exact e.1.trans (h k mem)

theorem Holds.factor (h : Holds c θ) : Dim.subst θ ∘ subst c = θ := by
  funext i
  rcases choose h i with ⟨_, e⟩ | e
  · simp [e]
  · obtain ⟨e, _, b⟩ := e
    simp [e, b]

end Face

namespace Dim

/-- A condition can have no faces even when the expression itself is
    distinct from zero. For example, i ∧ ~i cannot equal one. -/
def faces (d : Dim) : List Face := d.clauses.filter Face.consistent

variable {d : Dim} {θ : Nat → Dim}

private theorem literal_iff (θ : Nat → Dim) (k : Literal) :
    mapEnv θ (fun _ => false) k ↔ θ k.index = endpoint (!k.negative) := by
  rcases k with ⟨i, neg⟩
  cases neg
  · exact (eq_one_iff (θ i)).symm
  · rw [show endpoint (!true) = zero from rfl, eq_zero_iff]
    simp [mapEnv]; rfl

theorem face_iff :
    d.subst θ = one ↔ ∃ c ∈ d.faces, Face.Holds c θ := by
  rw [eq_one_iff, eval_subst, eval_iff]
  simp only [literal_iff]
  constructor
  · rintro ⟨c, mem, h⟩
    exact ⟨c, List.mem_filter.mpr ⟨mem, Face.Holds.consistent h⟩, h⟩
  · rintro ⟨c, mem, h⟩
    exact ⟨c, (List.mem_filter.mp mem).1, h⟩

theorem restrict_face {c : Face} (h : c ∈ d.faces) : d.subst (Face.subst c) = one :=
  face_iff.mpr ⟨c, h, Face.consistent_iff.mp (List.mem_filter.mp h).2⟩

theorem covers (h : d.subst θ = one) :
    ∃ c ∈ d.faces, Dim.subst θ ∘ Face.subst c = θ := by
  obtain ⟨c, hc, h⟩ := face_iff.mp h
  exact ⟨c, hc, h.factor⟩

end Dim
end Jihoo
