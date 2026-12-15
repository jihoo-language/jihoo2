import Kernel.Kan.Symbolic

/-! A wall over a constant cap is specified by a face and a checked
    route. Use the canonical ray for its action, so homotopic routes
    with the same target specify exactly the same wall. -/
namespace Jihoo.Kan

def cap (a : Code) := Cube.const Code.space Stage a

structure Panel (a : Code) where
  guard : Dim
  target : Code
  route : Route a target

inductive Disagreement where
  | target (first second : Tm)
  | action (diff : Route.Difference)
  | inconclusive
  deriving Repr, DecidableEq

structure Conflict where
  first : Nat
  second : Nat
  witness : Face
  reason : Disagreement
  deriving Repr, DecidableEq

namespace Panel
variable {a b : Code}

def onFace (φ : Dim) (p : Route a b) : Panel a := ⟨φ,b,p⟩

variable (s t : Panel a)

def leg : Leg Code.space a := ⟨s.target,s.route.code.iso⟩

def ray : Ray Code.space a :=
  ⟨fun r => if r = Dim.one then s.leg else Leg.stay _ _, rfl⟩

def wall : Wall (cap a) where
  face := face s.guard
  side _ _ := s.ray

def canonical : Path Code.space a s.target := ⟨s.ray.line,rfl,rfl⟩

theorem represents : s.canonical.Homotopic s.route.path := by
  apply Path.homotopic_iff.mpr
  rw [s.route.correct]
  exact Path.arrow_ofEdge (G := Code.space) (x := a) (y := s.target) s.route.code.iso

def restrictTo (θ : Stage) : Panel a := { s with guard := s.guard.subst θ }

theorem wall_restrict (θ : Stage) :
    (s.restrictTo θ).wall = s.wall.reindex (restrict θ) := by
  exact congrArg (fun f => Wall.mk (cap := cap a) f (fun _ _ => s.ray)) (face_subst _ _)

theorem ray_eq : s.ray = t.ray ↔ s.leg = t.leg := by
  constructor
  · exact fun h => congrArg (fun r => Ray.leg r Dim.one) h
  · intro e
    unfold ray
    rw [e]

private theorem same_tip (p q : Route a b) :
    (Leg.mk (G := Code.space) (x := a) b p.code.iso) = ⟨b,q.code.iso⟩ ↔
      p.path.Homotopic q.path := by
  rw [Path.homotopic_iff,p.correct,q.correct]
  exact ⟨fun e => eq_of_heq (Leg.mk.inj e).2, fun e => congrArg (Leg.mk (G := Code.space) (x := a) b) e⟩

def compare (xs : Enumeration a) : Verdict Disagreement (s.leg = t.leg) :=
  if h : s.target = t.target then by
    obtain ⟨φ,b,p⟩ := s
    obtain ⟨ψ,c,q⟩ := t
    change b = c at h
    cases h
    exact ((p.compare q xs).mapError Disagreement.action).adapt (same_tip p q).symm
  else
    .error (.target s.target.ty t.target.ty) (fun e => h (congrArg Leg.tip e))

def Agrees := ∀ θ, face s.guard θ → face t.guard θ → s.leg = t.leg

private theorem both {φ ψ : Dim} {θ : Stage} :
    (φ.meet ψ).subst θ = Dim.one ↔ face φ θ ∧ face ψ θ := by
  simp only [Dim.subst_meet,face,decide_eq_true_eq,Dim.eq_one_iff,Dim.eval_meet,Bool.and_eq_true]

theorem agrees_iff : s.Agrees t ↔ (s.guard.meet t.guard).faces = [] ∨ s.leg = t.leg := by
  constructor
  · intro h
    cases e : (s.guard.meet t.guard).faces with
    | nil => exact .inl rfl
    | cons c rest =>
      have m : c ∈ (s.guard.meet t.guard).faces := by rw [e]; exact .head _
      have k := both.mp (Dim.restrict_face m)
      exact .inr (h _ k.1 k.2)
  · rintro (e | same) θ hs ht
    · obtain ⟨c,m,_⟩ := Dim.covers (both.mpr ⟨hs,ht⟩)
      rw [e] at m; cases m
    · exact same

/-- A single nonempty intersection suffices. Neither route depends
    on the ambient stage, so only the guards vary with substitution. -/
def checkPair (xs : Enumeration a) : Verdict (Face × Disagreement) (s.Agrees t) :=
  match h : (s.guard.meet t.guard).faces with
  | [] => .ok ((s.agrees_iff t).mpr (.inl h))
  | c :: _ =>
    ((s.compare t xs).mapError (c, ·)).adapt (by rw [s.agrees_iff t,h]; simp)

/-- Open conversion is a sufficient condition for agreeing on a
    nonempty intersection. It also works for infinite source types. -/
def Converts (u : Probe a) :=
  (s.guard.meet t.guard).faces = [] ∨
    (s.target = t.target ∧ u.Same s.route.lower.term t.route.lower.term)

theorem agrees_of_converts (u : Probe a) (h : s.Converts t u) : s.Agrees t := by
  rw [agrees_iff]
  rcases h with free | ⟨eq,same⟩
  · exact .inl free
  right
  obtain ⟨φ,b,p⟩ := s
  obtain ⟨ψ,c,q⟩ := t
  change b = c at eq
  cases eq
  exact (same_tip p q).mpr (Route.same_sound u p q same)

private def compareOpen (u : Probe a) :
    Verdict Disagreement (s.target = t.target ∧ u.Same s.route.lower.term t.route.lower.term) :=
  if h : s.target = t.target then by
    obtain ⟨φ,b,p⟩ := s
    obtain ⟨ψ,c,q⟩ := t
    change b = c at h
    cases h
    exact match Route.same u p q with
    | .isTrue v => .ok ⟨rfl,v⟩
    | .isFalse n => .error .inconclusive (fun h => n h.2)
  else .error (.target s.target.ty t.target.ty) (fun v => h v.1)

def checkOpen (u : Probe a) : Verdict (Face × Disagreement) (s.Converts t u) :=
  match h : (s.guard.meet t.guard).faces with
  | [] => .ok (.inl h)
  | c :: _ => ((s.compareOpen t u).mapError (c, ·)).adapt (by rw [Converts,h]; simp)

end Panel
end Jihoo.Kan
