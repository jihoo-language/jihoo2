import Kernel.Kan.Route

/-! An explicit proof by conversion for domains without an enumeration.
    Failure to convert an open term rejects this proof strategy only. -/
namespace Jihoo.Kan
variable {a b : Code} {f g : Tm}

structure ByConversion (s : Probe a) (t : Probe b) (f g : Tm) : Prop where
  forward : HasType [] f (a.arr b)
  backward : HasType [] g (b.arr a)
  left : s.RoundTrip f g
  right : t.RoundTrip g f

inductive SymbolicError where
  | forward (why : Failure)
  | backward (why : Failure)
  | left
  | right
  deriving Repr, DecidableEq

namespace ByConversion
variable {s : Probe a} {t : Probe b}

def equiv (h : ByConversion s t f g) : Equivalence a b where
  forward := .ofTyped h.forward
  backward := .ofTyped h.backward
  left := s.restores _ _ h.left
  right := t.restores _ _ h.right

theorem sound (h : ByConversion s t f g) : IsEquiv a b f g := h.equiv.certified

private def inverse (s : Probe a) (p : Program a b) (q : Program b a) (err : SymbolicError) :
    Verdict SymbolicError (s.RoundTrip p.term q.term) :=
  match s.test p q with
  | .isTrue h => .ok h
  | .isFalse n => .error err n

def check (s : Probe a) (t : Probe b) (f g : Tm) : Verdict SymbolicError (ByConversion s t f g) :=
  let v : Verdict SymbolicError (HasType [] f (a.arr b) ∧ HasType [] g (b.arr a) ∧
      s.RoundTrip f g ∧ t.RoundTrip g f) :=
    ((verifyIn .nil (a.arr b) f).mapError SymbolicError.forward).andThen fun hf =>
      ((verifyIn .nil (b.arr a) g).mapError SymbolicError.backward).andThen fun hg =>
        let p := Program.ofTyped hf
        let q := Program.ofTyped hg
        (inverse s p q .left).andThen fun _ => inverse t q p .right
  v.adapt ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.forward,h.backward,h.left,h.right⟩⟩

end ByConversion

namespace Route

def symbolic (s : Probe a) (t : Probe b) (f g : Tm) : Except SymbolicError (Route a b) :=
  match ByConversion.check s t f g with
  | .ok h => .ok (.ua h.equiv)
  | .error err _ => .error err

theorem symbolic_eq (s : Probe a) (t : Probe b) (f g : Tm) (p : Route a b) :
    symbolic s t f g = .ok p ↔ ∃ h : ByConversion s t f g, p = .ua h.equiv := by
  unfold symbolic
  cases ByConversion.check s t f g with
  | ok h => exact ⟨fun e => ⟨h,(Except.ok.inj e).symm⟩,fun ⟨_,e⟩ => congrArg Except.ok e.symm⟩
  | error err n => exact ⟨fun h => (by cases h),fun ⟨h,_⟩ => (n h).elim⟩

def same (s : Probe a) (p q : Route a b) : Decidable (s.Same p.lower.term q.lower.term) :=
  s.compare p.lower q.lower

theorem same_sound (s : Probe a) (p q : Route a b) (h : s.Same p.lower.term q.lower.term) :
    p.path.Homotopic q.path :=
  (p.homotopic_iff q).mpr (s.same_action _ _ h)

end Route
end Jihoo.Kan
