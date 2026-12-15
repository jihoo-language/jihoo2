import Kernel.Face

/-! Fill a finite system of interval expressions. Each wall specifies
    a value only on the faces where its condition equals one. -/
namespace Jihoo
namespace Face
open Dim

def condition : Face → Dim
  | [] => one
  | k :: c => (atom k).meet (condition c)

theorem eval_condition (c : Face) (ρ : Env) :
    (condition c).eval ρ ↔ ∀ k ∈ c, ρ k = true := by
  induction c <;> simp [condition, one, *]

variable {c : Face} {ρ : Env} {θ : Nat → Dim}

theorem Holds.satisfied (h : Holds c θ) (ρ : Env) : ∀ k ∈ c, mapEnv θ ρ k = true := by
  rintro ⟨i,b⟩ mem
  have e := h _ mem
  cases b <;> simp [mapEnv, e]

-- Setting an already true literal can only turn off its opposite.
private theorem restrict_true (h : ∀ k ∈ c, ρ k = true) (k : Literal) :
    mapEnv (subst c) ρ k → ρ k := by
  induction c with
  | nil => exact (show mapEnv var ρ k → ρ k by rw [map_var]; exact id)
  | cons j c ih =>
    by_cases e : k.index = j.index
    · obtain ⟨i,n⟩ := k
      obtain ⟨l,m⟩ := j
      change i = l at e
      subst l
      have hj := h _ List.mem_cons_self
      cases n <;> cases m <;> simp [mapEnv, subst, hj]
    · simpa only [mapEnv, subst, ite_eq_right e] using
        ih (fun x m => h x (List.mem_cons_of_mem _ m))

theorem restrict (h : ∀ k ∈ c, ρ k = true) (r : Dim) :
    (r.subst (subst c)).eval ρ → r.eval ρ := by
  rw [eval_subst, eval_iff, eval_iff]
  rintro ⟨b, m, hb⟩
  exact ⟨b, m, fun k hk => restrict_true h k (hb k hk)⟩

-- A satisfied face never changes an already fixed endpoint.
private theorem fixed {i : Nat} {b : Bool} (eq : θ i = endpoint b)
    (h : ∀ k ∈ c, mapEnv θ ρ k = true) :
    (subst c i).subst θ = endpoint b := by
  induction c with
  | nil => simpa [subst] using eq
  | cons k c ih =>
    by_cases e : i = k.index
    · subst i
      have hk := h _ List.mem_cons_self
      rcases k with ⟨i,neg⟩
      cases neg <;> cases b <;> simp [mapEnv, eq, subst] at hk ⊢
    · rw [subst, ite_eq_right e]
      exact ih (fun x m => h x (List.mem_cons_of_mem _ m))

theorem preserves {d : Dim} (e : d.subst θ = one)
    (h : ∀ k ∈ c, mapEnv θ ρ k = true) :
    d.subst (Dim.subst θ ∘ subst c) = one := by
  obtain ⟨b, mem, hb⟩ := face_iff.mp e
  exact face_iff.mpr ⟨b, mem, fun k hk => fixed (hb k hk) h⟩

end Face

namespace Dim

structure Wall where
  condition : Dim
  value : Dim
  deriving DecidableEq, Repr

def Extends (r : Dim) (walls : List Wall) :=
  ∀ w ∈ walls, ∀ θ, w.condition.subst θ = one → r.subst θ = w.value.subst θ

def Compatible (walls : List Wall) :=
  ∀ s ∈ walls, ∀ t ∈ walls, ∀ θ, s.condition.subst θ = one → t.condition.subst θ = one →
    s.value.subst θ = t.value.subst θ

private def union {α : Type} (f : α → Dim) : List α → Dim
  | [] => zero
  | a :: as => (f a).join (union f as)

private theorem eval_union {α : Type} (f : α → Dim) (as : List α) (ρ : Env) :
    (union f as).eval ρ ↔ ∃ a ∈ as, (f a).eval ρ := by
  induction as <;> simp [union, zero, *]

/-- On a coordinate face restrict the value first, then conjoin its
    defining literals. Take the join over all consistent faces. -/
def extend (walls : List Wall) : Dim :=
  union (fun w => union (fun c => (Face.condition c).meet (w.value.subst (Face.subst c)))
    w.condition.faces) walls

private theorem eval_extend (walls : List Wall) (ρ : Env) :
    (extend walls).eval ρ ↔ ∃ w ∈ walls, ∃ c ∈ w.condition.faces,
      (∀ k ∈ c, ρ k = true) ∧ (w.value.subst (Face.subst c)).eval ρ := by
  simp only [extend, eval_union, eval_meet, Bool.and_eq_true, Face.eval_condition]

variable {walls : List Wall} {r : Dim}

theorem Extends.compatible (h : r.Extends walls) : Compatible walls :=
  fun s hs t ht θ es et => (h s hs θ es).symm.trans (h t ht θ et)

theorem Compatible.extend (h : Compatible walls) : (Dim.extend walls).Extends walls := by
  intro t ht θ et
  apply ext
  intro ρ
  rw [Bool.eq_iff_iff, eval_subst, eval_extend, eval_subst]
  constructor
  · rintro ⟨s, hs, c, hc, sat, v⟩
    have es := congrArg (subst θ) (restrict_face hc)
    rw [subst_subst, one, subst_endpoint] at es
    have eq := h s hs t ht _ es (Face.preserves et sat)
    rw [← eval_subst, subst_subst, eq, ← subst_subst, eval_subst] at v
    exact Face.restrict sat _ v
  · intro v
    obtain ⟨c, hc, holds⟩ := face_iff.mp et
    refine ⟨t, ht, c, hc, holds.satisfied ρ, ?_⟩
    rwa [← eval_subst, subst_subst, holds.factor, eval_subst]

theorem extend_iff (walls : List Wall) : (extend walls).Extends walls ↔ Compatible walls :=
  ⟨Extends.compatible, Compatible.extend⟩

theorem Extends.least (h : r.Extends walls) (ρ : Env) :
    (extend walls).eval ρ → r.eval ρ := by
  rw [eval_extend]
  rintro ⟨w, mem, c, hc, sat, v⟩
  rw [← h w mem _ (restrict_face hc)] at v
  exact Face.restrict sat _ v

private def agrees (r : Dim) (walls : List Wall) : Bool :=
  walls.all fun w => w.condition.faces.all fun c =>
    decide (r.subst (Face.subst c) = w.value.subst (Face.subst c))

private theorem agrees_iff : agrees r walls ↔ r.Extends walls := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro ok w mem θ e
    obtain ⟨c, hc, factor⟩ := covers e
    have eq := congrArg (subst θ) (ok w mem c hc)
    rwa [subst_subst, subst_subst, factor] at eq
  · exact fun h w mem c hc => h w mem _ (restrict_face hc)

/-- One comparison per coordinate face suffices to decide whether
    the values agree on every intersection. -/
def solve (walls : List Wall) : Option { r : Dim // r.Extends walls } :=
  let r := extend walls
  if h : agrees r walls then some ⟨r, agrees_iff.mp h⟩ else none

theorem solve_iff (walls : List Wall) : (solve walls).isSome ↔ Compatible walls := by
  rw [← extend_iff, ← agrees_iff]
  simp only [solve]
  split <;> simp_all

def Wall.dsub (θ : Nat → Dim) (w : Wall) : Wall :=
  ⟨w.condition.subst θ, w.value.subst θ⟩

theorem Extends.dsub (h : r.Extends walls) (θ : Nat → Dim) :
    (r.subst θ).Extends (walls.map (Wall.dsub θ)) := by
  intro w hw η e
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
  simp only [Wall.dsub, subst_subst] at e ⊢
  exact h s hs _ e

end Dim
end Jihoo
