import Kernel.Kan.Decoder

/-! Check inverse programs by conversion on a complete list of normal
    elements. The list is supplied with a proof of coverage, so a
    passing test is a certificate for all well-typed inputs. -/
namespace Jihoo.Kan
open Tm

structure Enumeration (a : Code) where
  values : List a.Elem
  covers : ∀ x, x ∈ values
  decoder : Option (Decoder a) := none

inductive EquivError where
  | forward (why : Failure)
  | backward (why : Failure)
  | left (input actual : Tm)
  | right (input actual : Tm)
  deriving Repr, DecidableEq

variable {a b c : Code} {f g : Tm}

namespace Enumeration

def run (ys : Enumeration b) (p : Program a b) : a.Elem → b.Elem :=
  match ys.decoder with
  | some d => d.run p
  | none => p.run

theorem run_eq (ys : Enumeration b) (p : Program a b) (x : a.Elem) :
    ys.run p x = p.run x := by
  unfold run
  cases ys.decoder with
  | none => rfl
  | some d => exact d.run_eq p x

end Enumeration

/-- Specify the round trip on every term, including reducible ones. -/
def Restores (a : Code) (f g : Tm) :=
  ∀ t, HasType [] t a.ty → Conv (app g (app f t)) t

structure IsEquiv (a b : Code) (f g : Tm) : Prop where
  forward : HasType [] f (a.arr b)
  backward : HasType [] g (b.arr a)
  left : Restores a f g
  right : Restores b g f

namespace Program
variable (p : Program a b) (q : Program b a)

theorem round_trip : Restores a p.term q.term ↔ ∀ x, q.run (p.run x) = x := by
  have steps (x : a.Elem) : Steps (app q.term (app p.term x.val)) (q.run (p.run x)).val :=
    ((p.runs x).map (app q.term) (fun h => .app (.refl _) h)).trans (q.runs _)
  constructor
  · intro h x
    have e := (steps x).conv.symm.trans (h x.val x.property.1)
    exact Subtype.ext (e.normal (q.run _).property.2 x.property.2)
  · intro h t ht
    let x := a.reduce t ht
    have first := (a.reduces ht).map (app p.term) (fun z => .app (.refl _) z)
    have second := first.map (app q.term) (fun z => .app (.refl _) z)
    have ok := steps x
    rw [h x] at ok
    exact (second.trans ok).conv.trans (a.reduces ht).conv.symm

theorem restores_id (d : Decoder a) (f : p.ErasedId) (g : q.ErasedId) :
    Restores a p.term q.term :=
  (p.round_trip q).mpr fun x => d.injective
    ((q.run_erased_id g _).trans (p.run_erased_id f x))

private def enumerate (xs : Enumeration a) (ys : Enumeration b) (err : Tm → Tm → EquivError) :
    Verdict EquivError (Restores a p.term q.term) :=
  let f := ys.run p
  let g := xs.run q
  let verify := fun x : a.Elem =>
    let y := g (f x)
    if e : y.val = x.val then Verdict.ok (Subtype.ext e : y = x)
    else .error (err x.val y.val) (fun h => e (congrArg Subtype.val h))
  (Verdict.all verify xs.values).adapt (by
    rw [p.round_trip]
    simp only [g, f, Enumeration.run_eq]
    exact ⟨fun h x => h x (xs.covers x), fun h x _ => h x⟩)

/-- Changes of representation that erase to identity need no test
    vectors when erasure distinguishes values of the input type. -/
def checkRoundTrip (xs : Enumeration a) (ys : Enumeration b) (err : Tm → Tm → EquivError) :
    Verdict EquivError (Restores a p.term q.term) :=
  if h : p.term.erase = .lam (.var 0) ∧ q.term.erase = .lam (.var 0) then
    match xs.decoder with
    | some d => .ok (p.restores_id q d (by rw [ErasedId,h.1]) (by rw [ErasedId,h.2]))
    | none => p.enumerate q xs ys err
  else p.enumerate q xs ys err

end Program

def checkEquiv (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Verdict EquivError (IsEquiv a b f g) :=
  let v : Verdict EquivError (HasType [] f (a.arr b) ∧ HasType [] g (b.arr a) ∧
      Restores a f g ∧ Restores b g f) :=
    ((verifyIn .nil (a.arr b) f).mapError EquivError.forward).andThen fun hf =>
      ((verifyIn .nil (b.arr a) g).mapError EquivError.backward).andThen fun hg =>
        let p : Program a b := ⟨f,hf⟩
        let q : Program b a := ⟨g,hg⟩
        (p.checkRoundTrip q xs ys .left).andThen fun _ => q.checkRoundTrip p ys xs .right
  v.adapt ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.forward,h.backward,h.left,h.right⟩⟩

theorem checkEquiv_iff (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    (checkEquiv xs ys f g).isOk ↔ IsEquiv a b f g := Verdict.correct _

structure Equivalence (a b : Code) where
  forward : Program a b
  backward : Program b a
  left : ∀ x, backward.run (forward.run x) = x
  right : ∀ y, forward.run (backward.run y) = y

namespace Equivalence

def ofProof (h : IsEquiv a b f g) : Equivalence a b where
  forward := ⟨f,h.forward⟩
  backward := ⟨g,h.backward⟩
  left := (Program.round_trip _ _).mp h.left
  right := (Program.round_trip _ _).mp h.right

def verify (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Except EquivError (Equivalence a b) :=
  match checkEquiv xs ys f g with
  | .ok h => .ok (ofProof h)
  | .error e _ => .error e

def ofErasedId (d : Decoder a) (e : Decoder b) (p : Program a b) (q : Program b a)
    (f : p.ErasedId) (g : q.ErasedId) : Equivalence a b where
  forward := p
  backward := q
  left := (p.round_trip q).mp (p.restores_id q d f g)
  right := (q.round_trip p).mp (q.restores_id p e g f)

def identity (a : Code) : Equivalence a a where
  forward := Program.identity a
  backward := Program.identity a
  left x := by simp
  right y := by simp

variable (e : Equivalence a b)

def iso : Iso a.Elem b.Elem := ⟨e.forward.run, e.backward.run, e.left, e.right⟩

def symm : Equivalence b a := ⟨e.backward, e.forward, e.right, e.left⟩

def trans (k : Equivalence b c) : Equivalence a c where
  forward := e.forward.trans k.forward
  backward := k.backward.trans e.backward
  left _ := by simp only [Program.run_trans, k.left, e.left]
  right _ := by simp only [Program.run_trans, e.right, k.right]

theorem certified : IsEquiv a b e.forward.term e.backward.term :=
  ⟨e.forward.typed, e.backward.typed, (e.forward.round_trip _).mpr e.left,
   (e.backward.round_trip _).mpr e.right⟩

end Equivalence
end Jihoo.Kan
