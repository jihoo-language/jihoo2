import Kernel.Cube

/-! A partial element only has to be typed on its stated faces. On
    intersections, compare the entire restrictions in the remaining
    dimensions. No interior term is needed. -/
namespace Jihoo
open Tm

structure Coherent (Γ : Ctx) (a : Tm) (sides : List Side) : Prop where
  typed : ∀ s ∈ sides, ∀ θ, s.condition.subst θ = Dim.one →
    HasType (Γ.map (dsub θ)) (s.value.dsub θ) (a.dsub θ)
  overlap : ∀ s ∈ sides, ∀ r ∈ sides, ∀ θ,
    s.condition.subst θ = Dim.one → r.condition.subst θ = Dim.one →
    Conv (s.value.dsub θ) (r.value.dsub θ)

def IsBoundary (Γ : Ctx) (a : Tm) (sides : List Side) :=
  (∃ i, HasType Γ a (.univ i)) ∧ Coherent Γ a sides

variable {Γ : Ctx} {a t : Tm} {s r : Side} {sides : List Side} {θ : Nat → Dim}

theorem Fills.boundary (h : Fills Γ a t sides) (wf : WellFormed Γ) :
    IsBoundary Γ a sides :=
  ⟨h.1.valid wf, fun x mem σ hx => (h.2 x mem σ hx).1,
    fun _ m _ n _ => h.compatible m n⟩

theorem Fills.reduce {u : Tm} (h : Fills Γ a t sides) (wf : WellFormed Γ)
    (steps : Steps t u) : Fills Γ a u sides := by
  refine ⟨h.1.preserveSteps wf steps, ?_⟩
  intro x m θ eq
  have e := h.2 x m θ eq
  exact ⟨e.1, (steps.conv.dsub θ).symm.trans e.2⟩

private theorem comp (θ η : Nat → Dim) :
    dsub η ∘ dsub θ = dsub (Dim.subst η ∘ θ) := funext fun _ => dsub_dsub _ _ _

theorem IsBoundary.dsub (h : IsBoundary Γ a sides) (θ : Nat → Dim) :
    IsBoundary (Γ.map (Tm.dsub θ)) (a.dsub θ) (sides.map (Side.dsub θ)) := by
  obtain ⟨⟨i, ha⟩, typed, overlap⟩ := h
  refine ⟨⟨i, ha.dsub θ⟩, ?_, ?_⟩
  · intro s mem η e
    obtain ⟨x, m, rfl⟩ := List.mem_map.mp mem
    simp only [Side.dsub, Dim.subst_subst, List.map_map, comp, dsub_dsub] at e ⊢
    exact typed x m _ e
  · intro s hs r hr η es er
    obtain ⟨x, m, rfl⟩ := List.mem_map.mp hs
    obtain ⟨y, n, rfl⟩ := List.mem_map.mp hr
    simp only [Side.dsub, Dim.subst_subst, dsub_dsub] at es er ⊢
    exact overlap x m y n _ es er

private def Against (Γ : Ctx) (a : Tm) (s : Side) (rest : List Side) :=
  ∀ θ, s.condition.subst θ = Dim.one →
    Fills (Γ.map (dsub θ)) (a.dsub θ) (s.value.dsub θ) (rest.map (Side.dsub θ))

private theorem Against.overlap (h : Against Γ a s sides) (m : r ∈ sides)
    (hs : s.condition.subst θ = Dim.one) (hr : r.condition.subst θ = Dim.one) :
    Conv (s.value.dsub θ) (r.value.dsub θ) := by
  have b := (h θ hs).2 (r.dsub θ) (List.mem_map_of_mem m) Dim.var
    (by simp [Side.dsub, hr])
  simpa only [Side.dsub, dsub_id] using b.2

-- Check the first side against the tail, then recurse on the tail.
-- Each unordered pair occurs just once.
private theorem coherent_cons :
    Coherent Γ a (s :: sides) ↔ Against Γ a s sides ∧ Coherent Γ a sides := by
  constructor
  · intro h
    refine ⟨?_, fun r m => h.typed r (List.mem_cons_of_mem _ m),
      fun r m t n => h.overlap r (List.mem_cons_of_mem _ m) t (List.mem_cons_of_mem _ n)⟩
    intro θ e
    refine ⟨h.typed s List.mem_cons_self θ e, ?_⟩
    intro r mem η eq
    obtain ⟨v, m, rfl⟩ := List.mem_map.mp mem
    have es : s.condition.subst (Dim.subst η ∘ θ) = Dim.one := by
      rw [← Dim.subst_subst, e, Dim.one, Dim.subst_endpoint]
    simp only [Side.dsub, Dim.subst_subst] at eq
    simp only [List.map_map, comp, dsub_dsub, Side.dsub]
    exact ⟨h.typed v (List.mem_cons_of_mem _ m) _ eq,
      h.overlap s List.mem_cons_self v (List.mem_cons_of_mem _ m) _ es eq⟩
  · rintro ⟨head, tail⟩
    constructor
    · intro t m θ e
      rcases List.mem_cons.mp m with rfl | m
      · exact (head θ e).1
      · exact tail.typed _ m _ e
    · intro t m u n θ ht hu
      rcases List.mem_cons.mp m with rfl | mt <;> rcases List.mem_cons.mp n with rfl | nt
      · exact .refl _
      · exact head.overlap nt ht hu
      · exact (head.overlap mt hu ht).symm
      · exact tail.overlap _ mt _ nt _ ht hu

private theorem against_cover :
    (∀ c ∈ s.condition.faces,
      Fills (Γ.map (dsub (Face.subst c))) (a.dsub (Face.subst c))
        (s.value.dsub (Face.subst c)) (sides.map (Side.dsub (Face.subst c)))) ↔
      Against Γ a s sides := by
  constructor
  · intro h θ e
    obtain ⟨c, mem, factor⟩ := Dim.covers e
    have side : Side.dsub θ ∘ Side.dsub (Face.subst c) = Side.dsub θ := by
      funext v; simp only [Function.comp_apply, Side.dsub, Dim.subst_subst, dsub_dsub, factor]
    have fill := (h c mem).dsub θ
    rwa [List.map_map, List.map_map, comp, side, dsub_dsub, dsub_dsub, factor] at fill
  · exact fun h c mem => h _ (Dim.restrict_face mem)

inductive BoundaryError where
  | goal (why : Failure)
  | side (index : Nat) (face : Face) (why : Failure)
  | overlap (first second : Nat) (face : Face) (why : Mismatch)
  deriving DecidableEq, Repr

private def checkType (wf : WellFormed Γ) (a : Tm) :
    Verdict BoundaryError (∃ i, HasType Γ a (.univ i)) :=
  match e : inferLevel wf a with
  | .ok h => .ok ⟨_, h.property⟩
  | .error why => .error (.goal why) (by
    rintro ⟨_, ty⟩
    have h := inferLevel_complete wf ty
    rw [e] at h; contradiction)

private def checkRest (wf : WellFormed Γ) (a : Tm) (i : Nat) (s : Side) (rest : List Side) :
    Verdict BoundaryError (Against Γ a s rest) :=
  let verify := fun c : Face =>
    let θ := Face.subst c
    (checkCubeIn (wf.dsub θ) (a.dsub θ) (s.value.dsub θ) (rest.map (Side.dsub θ))).mapError
      fun e => match e with
        | .interior why => BoundaryError.side i c why
        | .side j face why => BoundaryError.overlap i (i+1+j) (c ++ face) why
  (Verdict.all verify s.condition.faces).adapt against_cover

private def checkSides (wf : WellFormed Γ) (a : Tm) (i : Nat) :
    (sides : List Side) → Verdict BoundaryError (Coherent Γ a sides)
  | [] => .ok ⟨by simp, by simp⟩
  | s :: rest =>
    ((checkRest wf a i s rest).andThen fun _ => checkSides wf a (i+1) rest).adapt coherent_cons.symm

def checkBoundaryIn (wf : WellFormed Γ) (a : Tm) (sides : List Side) :
    Verdict BoundaryError (IsBoundary Γ a sides) :=
  (checkType wf a).andThen fun _ => checkSides wf a 0 sides

def checkBoundary := checkBoundaryIn .nil

theorem checkBoundary_iff (a : Tm) (sides : List Side) :
    (checkBoundary a sides).isOk ↔ IsBoundary [] a sides := Verdict.correct _

theorem no_filling (h : (checkBoundary a sides).isOk = false) (t : Tm) :
    ¬ Fills [] a t sides := by
  intro f
  exact Bool.eq_false_iff.mp h ((checkBoundary_iff _ _).mpr (f.boundary .nil))

end Jihoo
