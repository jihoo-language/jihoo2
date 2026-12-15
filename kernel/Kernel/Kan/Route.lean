import Kernel.Kan.Equivalence
import Kernel.Boundary

/-! A route links a path in the universe of normal forms to a pair
    of ordinary core programs. Its action can be evaluated without
    traversing the path or replaying the inverse checks. -/
namespace Jihoo.Kan
open Tm

structure Route (a b : Code) where
  path : Path Code.space a b
  code : Equivalence a b
  correct : path.arrow = code.iso

namespace Route
variable {a b c : Code}

def ua (e : Equivalence a b) : Route a b :=
  ⟨Path.ua e.iso, e, Path.arrow_ofEdge (G := Code.space) (x := a) (y := b) _⟩

def refl (a : Code) : Route a a where
  path := Path.refl _ _
  code := .identity a
  correct := (Path.arrow_refl _ _).trans (Iso.ext fun x => (Program.run_id x).symm)

def verify (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Except EquivError (Route a b) := ua <$> Equivalence.verify xs ys f g

theorem verify_eq (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) (p : Route a b) :
    verify xs ys f g = .ok p ↔
      ∃ h : IsEquiv a b f g, p = ua (.ofProof h) := by
  unfold verify
  constructor
  · intro e
    cases k : Equivalence.verify xs ys f g with
    | error => rw [k] at e; cases e
    | ok r =>
      rw [k] at e
      obtain ⟨h,rfl⟩ := (Equivalence.verify_eq _ _ _ _ _).mp k
      exact ⟨h,(Except.ok.inj e).symm⟩
  · rintro ⟨h,rfl⟩
    rw [(Equivalence.verify_eq xs ys f g _).mpr ⟨h,rfl⟩]
    rfl

theorem verify_iff (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    (verify xs ys f g).isOk ↔ IsEquiv a b f g := by
  constructor
  · intro ok
    cases e : verify xs ys f g with
    | error => rw [e] at ok; contradiction
    | ok p => obtain ⟨h,_⟩ := (verify_eq _ _ _ _ _).mp e; exact h
  · intro h
    rw [(verify_eq xs ys f g _).mpr ⟨h,rfl⟩]
    rfl

variable (p : Route a b)

def reverse : Route b a where
  path := p.path.reverse
  code := p.code.symm
  correct := by
    apply p.path.arrow_reverse.trans
    exact congrArg (Code.space.inv (x := a) (y := b)) p.correct

def trans (q : Route b c) : Route a c where
  path := p.path.trans q.path
  code := (p.code.compose q.code).val
  correct := by
    apply (p.path.arrow_trans q.path).trans
    rw [p.correct,q.correct]
    apply Iso.ext
    intro x
    exact ((p.code.compose q.code).property x).symm

/-- Only this ordinary core function is needed to run the path. -/
def lower := p.code.forward

@[simp] theorem run_trans (q : Route b c) (x : a.Elem) :
    (p.trans q).lower.run x = q.lower.run (p.lower.run x) :=
  (p.code.compose q.code).property x

theorem transport (x : a.Elem) :
    Code.family.transport p.path x = p.lower.run x :=
  congrArg (fun f : Code.space.Hom a b => f.toFun x) p.correct

theorem lower_correct {t : Tm} {x : a.Elem} (h : a.read t = .ok x) :
    b.read (app p.lower.term t) = .ok (Code.family.transport p.path x) :=
  (p.lower.correct h).trans (congrArg Except.ok (p.transport _).symm)

/-- Reuse the checked action after normalizing the supplied input. -/
def run (t : Tm) : Result b.Elem := p.lower.run <$> a.read t

theorem run_eq {t : Tm} {y : b.Elem} :
    p.run t = .ok y ↔ b.read (app p.lower.term t) = .ok y := by
  unfold run
  cases e : a.read t with
  | ok x =>
    rw [p.lower_correct e,p.transport]
    rfl
  | error =>
    constructor
    · intro h; cases h
    · intro ok
      have h := (p.lower.apply_iff t).mp ((b.read_eq y).mp ok).1
      have u := (a.read_eq (a.reduce t h)).mpr ⟨h,(a.reduces h).conv⟩
      rw [e] at u; contradiction

theorem homotopic_iff (q : Route a b) :
    p.path.Homotopic q.path ↔ ∀ x, p.lower.run x = q.lower.run x := by
  rw [Path.homotopic_iff, p.correct, q.correct]
  exact ⟨fun h x => congrArg (fun f : Iso a.Elem b.Elem => f.toFun x) h, fun k => Iso.ext k⟩

/-- A core path between the two programs gives a square in this
    universe whenever the result type has a decoder. -/
theorem homotopic_of_path (q : Route a b) (d : Decoder b) {t : Tm}
    (h : HasPath [] (a.arr b).dwk p.lower.term q.lower.term t) :
    p.path.Homotopic q.path :=
  (p.homotopic_iff q).mpr (d.congruent h.erase)

structure Difference where
  input : Tm
  first : Tm
  second : Tm
  deriving Repr, DecidableEq

private def compareActions (q : Route a b) (xs : Enumeration a) :
    Verdict Difference (p.path.Homotopic q.path) :=
  let same := fun x : a.Elem =>
    let y := p.lower.run x
    let z := q.lower.run x
    if e : y.val = z.val then Verdict.ok (Subtype.ext e : y = z)
    else .error (Difference.mk x.val y.val z.val) (fun h => e (congrArg Subtype.val h))
  (xs.check same (p.lower.compact q.lower) fun _ =>
    match xs.probe.compare p.lower q.lower with
    | .isTrue h => some ⟨xs.probe.same_action _ _ h⟩
    | .isFalse _ => none).adapt (p.homotopic_iff q).symm

/-- Identical programs agree on all inputs. Otherwise compare on a
    symbolic input or on all concrete rows. Only a distinguishing
    input can refute the square. -/
def compare (q : Route a b) (xs : Enumeration a) :
    Verdict Difference (p.path.Homotopic q.path) :=
  match p.lower.sameTerm q.lower with
  | .isTrue h => .ok ((p.homotopic_iff q).mpr fun x => by rw [Program.ext h])
  | .isFalse _ => p.compareActions q xs

theorem compare_iff (q : Route a b) (xs : Enumeration a) :
    (p.compare q xs).isOk ↔ p.path.Homotopic q.path := Verdict.correct _

/-- Both endpoints may still contain redexes. -/
def Connects (t u : Tm) :=
  ∃ x y, a.read t = .ok x ∧ b.read u = .ok y ∧ Nonempty (PathP Code.family p.path x y)

theorem connects_iff (t u : Tm) :
    p.Connects t u ↔ HasType [] t a.ty ∧ Matches [] b.ty (app p.lower.term t) u := by
  constructor
  · rintro ⟨x,y,ht,hu,h⟩
    obtain ⟨hx,_⟩ := (a.read_eq _).mp ht
    obtain ⟨hy,cy⟩ := (b.read_eq _).mp hu
    have e := p.lower_correct ht
    rw [PathP.exists_iff.mp h] at e
    exact ⟨hx,hy,((b.read_eq _).mp e).2.trans cy.symm⟩
  · rintro ⟨ht,hu,c⟩
    let x := a.reduce t ht
    have e : a.read t = .ok x := (a.read_eq _).mpr ⟨ht,(a.reduces ht).conv⟩
    have v := (b.read_eq _).mp (p.lower_correct e)
    exact ⟨x,_,e,(b.read_eq _).mpr ⟨hu,c.symm.trans v.2⟩,⟨PathP.lift _ _ _⟩⟩

theorem run_connects {t : Tm} {y : b.Elem} :
    p.run t = .ok y ↔ p.Connects t y.val := by
  rw [p.run_eq, b.read_eq, p.connects_iff, p.lower.apply_iff]
  exact ⟨fun h => ⟨h.1,y.property.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

inductive Error where
  | input (why : Failure)
  | output (why : Mismatch)
  deriving Repr, DecidableEq

def check (t u : Tm) : Verdict Error (p.Connects t u) :=
  let v := ((verifyIn .nil a.ty t).mapError Error.input).andThen fun ht =>
    let x := a.reduce t ht
    let y := p.lower.run x
    let n : NormalForm (app p.lower.term t) :=
      ⟨y.val, ((a.reduces ht).map (app p.lower.term) (fun s => .app (.refl _) s)).trans
        (p.lower.runs x), y.property.2⟩
    (matchesIn .nil b.ty n u (p.lower.apply_typed ht)).mapError Error.output
  v.adapt (p.connects_iff t u).symm

theorem check_iff (t u : Tm) : (p.check t u).isOk ↔ p.Connects t u := Verdict.correct _

end Route
end Jihoo.Kan
