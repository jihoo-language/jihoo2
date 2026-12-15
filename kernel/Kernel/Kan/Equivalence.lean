import Kernel.Kan.Decoder
import Kernel.Kan.Cases
import Kernel.Kan.Table

/-! Decide inverse laws by conversion on normal elements. A successful
    visit proves the property on every element, even when the visitor
    works one component at a time without constructing the list. -/
namespace Jihoo.Kan
open Tm

structure Enumeration (a : Code) where
  rows : Unit → List a.Elem
  covers : ∀ x, x ∈ rows ()
  all : {ε : Type} → {P : a.Elem → Prop} →
      ((x : a.Elem) → Verdict ε (P x)) → Verdict ε (∀ x, P x) := fun verify =>
    (Verdict.all verify (rows ())).adapt ⟨fun h x => h x (covers x), fun h x _ => h x⟩
  decoder : Option (Decoder a) := none
  table : Table a.Elem := .direct
  probe : Probe a := .input a
  splitter : Option (Splitter a) := none
  rowHint : Nat := 0

inductive EquivError where
  | forward (why : Failure)
  | backward (why : Failure)
  | left (input actual : Tm)
  | right (input actual : Tm)
  deriving Repr, DecidableEq

variable {a b c : Code} {f g : Tm}

namespace Enumeration

/-- Materialize the rows only for clients that explicitly ask for them. -/
def values (xs : Enumeration a) := xs.rows ()

/-- Ask the visitor for its first input without materializing a list.
    An empty domain has no such input. -/
private def first (xs : Enumeration a) : Option a.Elem :=
  (xs.all (P := fun _ => False) fun x => Verdict.error x id).problem

/-- The table is usually cheaper on small domains. For a wide domain,
    test a concrete input before trying to prove agreement symbolically.
    Failure of the symbolic test never refutes the desired property. -/
def check {ε : Type} {P : a.Elem → Prop} (xs : Enumeration a)
    (visit : (x : a.Elem) → Verdict ε (P x))
    (compact : Bool) (prove : Unit → Attempt (∀ x, P x)) : Verdict ε (∀ x, P x) :=
  if xs.rowHint ≤ 256 || !compact then xs.all visit
  else
    match xs.first with
    | none => xs.all visit
    | some x =>
      match visit x with
      | .error err n => .error err (fun h => n (h x))
      | .ok _ =>
        match prove () with
        | .proved h => .ok h
        | .pending ks =>
          -- The branch suggests a possible counterexample. Only a
          -- concrete run on that input can establish a failure.
          match xs.splitter, ks with
          | some s, _ :: _ =>
            let z := s.sample fun k => (ks.lookup k).getD false
            match visit z with
            | .error err n => .error err (fun h => n (h z))
            | .ok _ => xs.all visit
          | _, _ => xs.all visit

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

/-- A program prepared for repeated calls. The table and the decoder
    are independently optional optimizations. -/
def prepare (xs : Enumeration a) (ys : Enumeration b) (p : Program a b) : Program a b :=
  let data := xs.table.build (ys.run p)
  p.withRun (xs.table.read data) fun x => by rw [Table.correct,ys.run_eq]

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

def checkRoundTrip (xs : Enumeration a) (err : Tm → Tm → EquivError) :
    Verdict EquivError (Restores a p.term q.term) :=
  let verify := fun x : a.Elem =>
    let y := q.run (p.run x)
    if e : y.val = x.val then Verdict.ok (Subtype.ext e : y = x)
    else .error (err x.val y.val) (fun h => e (congrArg Subtype.val h))
  (xs.check verify (p.compact q) fun _ =>
    xs.probe.testFinite xs.splitter p q).adapt (p.round_trip q).symm

end Program

structure Equivalence (a b : Code) where
  forward : Program a b
  backward : Program b a
  left : ∀ x, backward.run (forward.run x) = x
  right : ∀ y, forward.run (backward.run y) = y

namespace Equivalence

def ofProof (h : IsEquiv a b f g) : Equivalence a b where
  forward := .ofTyped h.forward
  backward := .ofTyped h.backward
  left := (Program.round_trip _ _).mp h.left
  right := (Program.round_trip _ _).mp h.right

@[ext] theorem ext {e k : Equivalence a b}
    (fwd : e.forward.term = k.forward.term) (back : e.backward.term = k.backward.term) : e = k := by
  have x := Program.ext fwd
  have y := Program.ext back
  cases e; cases k
  cases x; cases y
  rfl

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

private def omitUnits (k : Equivalence b c) :
    { r : Equivalence a c // ∀ x, r.forward.run x = k.forward.run (e.forward.run x) } :=
  match e.forward.sameTerm (.identity a) with
  | .isTrue h =>
    have eq := e.forward.target_eq (.identity a) h
    ⟨eq ▸ k, by subst b; intro x; rw [Program.ext h]; rfl⟩
  | .isFalse _ =>
    match k.forward.sameTerm (.identity b) with
    | .isTrue h =>
      have eq := k.forward.target_eq (.identity b) h
      ⟨eq.symm ▸ e, by subst c; intro x; rw [Program.ext h]; rfl⟩
    | .isFalse _ => ⟨e.trans k, fun _ => rfl⟩

/-- Reuse a checked inverse when composing programs. It suffices to
    recognize one direction. Uniqueness of typing supplies the other
    endpoint and the existing inverse law covers every input. -/
def compose (k : Equivalence b c) :
    { r : Equivalence a c // ∀ x, r.forward.run x = k.forward.run (e.forward.run x) } :=
  match e.backward.sameTerm k.forward with
  | .isTrue h =>
    have eq := e.backward.target_eq k.forward h
    ⟨eq ▸ identity a, by
      subst c
      intro x
      rw [← Program.ext h,e.left]
      rfl⟩
  | .isFalse _ =>
    match e.forward.sameTerm k.backward with
    | .isTrue h =>
      have eq := e.forward.source_eq k.backward h
      ⟨eq ▸ identity a, by
        subst c
        intro x
        rw [Program.ext h,k.right]
        rfl⟩
    | .isFalse _ => e.omitUnits k

theorem certified : IsEquiv a b e.forward.term e.backward.term :=
  ⟨e.forward.typed, e.backward.typed, (e.forward.round_trip _).mpr e.left,
   (e.backward.round_trip _).mpr e.right⟩

end Equivalence

/-- Keep the verified programs on success. Both interfaces below use
    this check so the tables need only be computed once. -/
private inductive Inspection (a b : Code) (f g : Tm) where
  | ok (e : Equivalence a b) (front : e.forward.term = f) (back : e.backward.term = g)
  | error (why : EquivError) (refuted : ¬ IsEquiv a b f g)

private def testPair (xs : Enumeration a) (ys : Enumeration b)
    (p : Program a b) (q : Program b a) : Inspection a b p.term q.term :=
  match p.checkRoundTrip q xs .left with
  | .error why n => .error why (fun h => n h.left)
  | .ok left =>
    match q.checkRoundTrip p ys .right with
    | .error why n => .error why (fun h => n h.right)
    | .ok right => .ok
        ⟨p,q,(p.round_trip q).mp left,(q.round_trip p).mp right⟩ rfl rfl

private def testInvolution (xs : Enumeration a) (p : Program a a) :
    Inspection a a p.term p.term :=
  match p.checkRoundTrip p xs .left with
  | .error why n => .error why (fun h => n h.left)
  | .ok left =>
    let ok := (p.round_trip p).mp left
    .ok ⟨p,p,ok,ok⟩ rfl rfl

/-- A representation change that erases to identity is already
    reversible when the source and target both have decoders. Delay
    building any tables until this shortcut has been ruled out. -/
private def inspectPair (xs : Enumeration a) (ys : Enumeration b)
    (p : Program a b) (q : Program b a) (test : Unit → Inspection a b p.term q.term) :
    Inspection a b p.term q.term :=
  if h : p.term.erase = .lam (.var 0) ∧ q.term.erase = .lam (.var 0) then
    match xs.decoder, ys.decoder with
    | some d, some e =>
      .ok (.ofErasedId d e p q (by rw [Program.ErasedId,h.1])
        (by rw [Program.ErasedId,h.2])) rfl rfl
    | _, _ => test ()
  else test ()

private def inspect (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Inspection a b f g :=
  match verifyIn .nil (a.arr b) f with
  | .error why n => .error (.forward why) (fun h => n h.forward)
  | .ok hf =>
    if same : f = g ∧ a = b then by
      obtain ⟨rfl,rfl⟩ := same
      let p := Program.ofTyped hf
      exact inspectPair xs xs p p fun _ => testInvolution xs (xs.prepare xs p)
    else
      match verifyIn .nil (b.arr a) g with
      | .error why n => .error (.backward why) (fun h => n h.backward)
      | .ok hg =>
        let p := Program.ofTyped hf
        let q := Program.ofTyped hg
        inspectPair xs ys p q fun _ => testPair xs ys (xs.prepare ys p) (ys.prepare xs q)

def checkEquiv (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Verdict EquivError (IsEquiv a b f g) :=
  match inspect xs ys f g with
  | .ok e ef eg => .ok (ef ▸ eg ▸ e.certified)
  | .error why n => .error why n

theorem checkEquiv_iff (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    (checkEquiv xs ys f g).isOk ↔ IsEquiv a b f g := Verdict.correct _

namespace Equivalence

def verify (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) :
    Except EquivError (Equivalence a b) :=
  match inspect xs ys f g with
  | .ok e _ _ => .ok e
  | .error why _ => .error why

theorem verify_eq (xs : Enumeration a) (ys : Enumeration b) (f g : Tm) (e : Equivalence a b) :
    verify xs ys f g = .ok e ↔ ∃ h : IsEquiv a b f g, e = ofProof h := by
  unfold verify
  cases inspect xs ys f g with
  | ok k ef eg =>
    constructor
    · intro eq
      cases eq
      exact ⟨ef ▸ eg ▸ e.certified,ext ef eg⟩
    · rintro ⟨_,rfl⟩
      exact congrArg Except.ok (ext ef eg)
  | error _ n =>
    constructor
    · intro eq; cases eq
    · rintro ⟨h,_⟩
      exact (n h).elim

end Equivalence
end Jihoo.Kan
