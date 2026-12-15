import Kernel.Path
import Kernel.Face

namespace Jihoo
open Tm

/-- The supplied term is an open expression in the same dimension
    context as the interior. It is required only where condition = 1. -/
structure Side where
  condition : Dim
  value : Tm
  deriving Repr, DecidableEq

def Side.Agrees (s : Side) (Γ : Ctx) (a t : Tm) :=
  ∀ θ, s.condition.subst θ = Dim.one →
    Matches (Γ.map (dsub θ)) (a.dsub θ) (t.dsub θ) (s.value.dsub θ)

def Fills (Γ : Ctx) (a t : Tm) (boundary : List Side) :=
  HasType Γ t a ∧ ∀ s ∈ boundary, s.Agrees Γ a t

variable {Γ : Ctx} {a t : Tm} {s : Side} {boundary : List Side}

private theorem on_cover :
    (∀ c ∈ s.condition.faces, Matches (Γ.map (dsub (Face.subst c))) (a.dsub (Face.subst c))
      (t.dsub (Face.subst c)) (s.value.dsub (Face.subst c))) ↔ s.Agrees Γ a t := by
  constructor
  · intro h θ eq
    obtain ⟨c, mem, factor⟩ := Dim.covers eq
    have composition : dsub θ ∘ dsub (Face.subst c) = dsub θ := by
      funext x; simp only [Function.comp_apply, dsub_dsub, factor]
    have m := (h c mem).dsub θ
    rwa [List.map_map, composition, dsub_dsub, dsub_dsub, dsub_dsub, factor] at m
  · exact fun h c mem => h _ (Dim.restrict_face mem)

/-- List the four sides in left, right, bottom, top order. Dimension
    zero runs horizontally and dimension one vertically. -/
def square (left right bottom top : Tm) : List Side :=
  let i := Dim.var 0
  let j := Dim.var 1
  [⟨i.rev, left⟩, ⟨i, right⟩, ⟨j.rev, bottom⟩, ⟨j, top⟩]

def Side.dsub (θ : Nat → Dim) (s : Side) : Side := ⟨s.condition.subst θ, s.value.dsub θ⟩

theorem Side.Agrees.dsub (h : s.Agrees Γ a t) (θ : Nat → Dim) :
    (s.dsub θ).Agrees (Γ.map (Tm.dsub θ)) (a.dsub θ) (t.dsub θ) := by
  intro η e
  have comp : Tm.dsub η ∘ Tm.dsub θ = Tm.dsub (Dim.subst η ∘ θ) := by
    funext x; exact dsub_dsub _ _ _
  simp only [Side.dsub, Dim.subst_subst] at e
  simp only [List.map_map, comp, Side.dsub, dsub_dsub]
  exact h _ e

theorem Fills.dsub (h : Fills Γ a t boundary) (θ : Nat → Dim) :
    Fills (Γ.map (Tm.dsub θ)) (a.dsub θ) (t.dsub θ) (boundary.map (Side.dsub θ)) := by
  refine ⟨h.1.dsub θ, ?_⟩
  intro side mem
  obtain ⟨r, m, rfl⟩ := List.mem_map.mp mem
  exact (h.2 r m).dsub θ

inductive CubeError where
  | interior (why : Failure)
  | side (index : Nat) (face : Face) (why : Mismatch)
  deriving Repr, DecidableEq

def checkSide (wf : WellFormed Γ) (a : Tm) (v : NormalForm t) (ht : HasType Γ t a) (s : Side) :
    Verdict (Face × Mismatch) (s.Agrees Γ a t) :=
  let test := fun c : Face =>
    let θ := Face.subst c
    (matchesIn (wf.dsub θ) (a.dsub θ) (v.dsub θ) (s.value.dsub θ) (ht.dsub θ)).mapError (c, ·)
  (Verdict.all test s.condition.faces).adapt on_cover

/-- Check the whole interior before inspecting the specified faces.
    Every face reuses the same normal form of the interior. -/
def checkCubeIn (wf : WellFormed Γ) (a t : Tm) (sides : List Side) :
    Verdict CubeError (Fills Γ a t sides) :=
  ((verifyIn wf a t).mapError CubeError.interior).andThen fun ht =>
    let v := normalize t (ht.normalizes wf)
    (Verdict.each (checkSide wf a v ht) sides).mapError fun (i, c, e) => .side i c e

def checkCube := checkCubeIn .nil

theorem checkCube_iff (a t : Tm) (sides : List Side) :
    (checkCube a t sides).isOk ↔ Fills [] a t sides := Verdict.correct _

/-- An accepted filling forces neighboring sides to agree on their
    entire intersection, including any dimensions left free. -/
theorem Fills.compatible {r : Side} (h : Fills Γ a t boundary)
    (hs : s ∈ boundary) (hr : r ∈ boundary) {θ : Nat → Dim}
    (sh : s.condition.subst θ = Dim.one) (rh : r.condition.subst θ = Dim.one) :
    Conv (s.value.dsub θ) (r.value.dsub θ) :=
  (h.2 s hs θ sh).2.symm.trans (h.2 r hr θ rh).2

private theorem app_agrees {p x : Tm} {r d e : Dim}
    (hx : Matches Γ (a.dinst e) (.dapp p e) x)
    (h : ∀ θ, r.subst θ = Dim.one → d.subst θ = e.subst θ) :
    Side.Agrees ⟨r, x⟩ Γ (a.dinst d) (.dapp p d) := by
  intro θ eq
  have m := hx.dsub θ
  simp only [dsub_dinst, Tm.dsub, h θ eq] at m ⊢
  exact m

private theorem rev_forced {d : Dim} (h : d = Dim.one) : d.rev = Dim.zero := by
  rw [h]; rfl

/-- The meet connection fills a square for every dependent path.
    At i = 0 or j = 0 the value is the left endpoint. At i = 1
    or j = 1 the opposite edge traverses the original path. -/
theorem HasPath.connection {x y p : Tm} (h : HasPath Γ a x y p) :
    let i := Dim.var 0
    let j := Dim.var 1
    Fills Γ (a.dinst (i.meet j)) (.dapp p (i.meet j))
      (square x (.dapp p j) x (.dapp p i)) := by
  dsimp only [square]
  refine ⟨h.atDim _, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨app_agrees h.left ?_, app_agrees ⟨h.atDim _, .refl _⟩ ?_,
    app_agrees h.left ?_, app_agrees ⟨h.atDim _, .refl _⟩ ?_⟩
  all_goals
    intro θ eq
    first
      | rw [Dim.subst_meet, eq]; simp
      | have zero := rev_forced eq
        rw [Dim.subst_rev, Dim.rev_rev] at zero
        rw [Dim.subst_meet, zero]; simp [Dim.zero]

end Jihoo
