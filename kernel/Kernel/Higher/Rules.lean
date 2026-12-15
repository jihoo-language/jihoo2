import Kernel.Higher.Reduction

/-! Bidirectional typing judgments for the higher fragment. Constructors
of these predicates specify the obligations independently of the search
order, the reduction strategy and the checker's depth bound. -/
namespace Jihoo.Higher

/-- The family is constant along its innermost coordinate wherever
the transport extent holds. Comparing just its endpoints would be
insufficient. -/
def ConstantOn (W : World) (a : Term) (r : Dim) :=
  ∀ f ∈ r.faces, Conv W (a.dsub (Dim.up (Face.subst f)))
    ((a.dinst Dim.zero).dsub (Face.subst f)).dwk

/-- Compare sections on the whole of each intersection, including
any dimension bound by a wall. -/
inductive Agrees (W : World) (r : Dim) (u : Term) : Term → Prop where
  | nil : Agrees W r u .nil
  | cons {s v t} : (∀ f ∈ (r.meet s).faces,
      Conv W (u.dsub (Face.subst f)) (v.dsub (Face.subst f))) →
      Agrees W r u t → Agrees W r u (.cons s v t)

/-- An eliminator's method must compute to the previously checked
method on each face of its cell. Outer dimensions stay in scope. -/
def Respects (W : World) (c : Cell) (prior : Term) (b : Term) :=
  ∀ w ∈ c.walls, ∀ f ∈ w.1.faces, ∃ t,
    (prior.raise 0 c.arity).method? (w.2.subst (Face.subst f)) = some t ∧
    Conv W (b.dsub (Face.subst f)) t

def Term.snoc : Term → Term → Term
  | .cons r u w, t => .cons r u (w.snoc t)
  | _, t => .cons Dim.one t .nil

/-- Substitution may split a previously atomic guard into several
faces, or make it impossible. Refine the expected walls before
matching the values of a box against them. -/
def Term.refine : Term → Term
  | .cons r x w => r.faces.foldr (fun f t =>
      .cons (f.foldr (fun k s => (Dim.atom k).meet s) Dim.one) x t) w.refine
  | _ => .nil

mutual
/-- Synthesis exposes types only through forward computation. -/
inductive Synth (W : World) : Ctx → Term → Term → Prop where
  | var {Γ : Ctx} {i a} : Γ.lookup i = some a → Synth W Γ (.var i) a
  | ref {Γ i d us} : W.defs[i]? = some d → Synth W Γ (.ref i us) (d.type.levels us)
  | univ {Γ l} : Synth W Γ (.univ l) (.univ l.succ)
  | hit {Γ i S} : W.shapes[i]? = some S → Synth W Γ (.hit i) (.univ 0)
  | cell {Γ : Ctx} {i S p} : W.shapes[i]? = some S → Shape.Fits S Γ.dims p →
      Synth W Γ (.cell i p) (.hit i)
  | pi {Γ a b l m} : Forms W Γ a l → Forms W (Γ.bind a) b m →
      Synth W Γ (.pi a b) (.univ (l.join m))
  | sigma {Γ a b l m} : Forms W Γ a l → Forms W (Γ.bind a) b m →
      Synth W Γ (.sigma a b) (.univ (l.join m))
  | app {Γ f t a b x} : Synth W Γ f t → Red W t (.pi a b) → Checks W Γ x a →
      Synth W Γ (.app f x) (b.inst x)
  | fst {Γ p t a b} : Synth W Γ p t → Red W t (.sigma a b) → Synth W Γ (.fst p) a
  | snd {Γ p t a b} : Synth W Γ p t → Red W t (.sigma a b) →
      Synth W Γ (.snd p) (b.inst (.fst p))
  | path {Γ : Ctx} {a l x y} : Forms W Γ.dim a l → Checks W Γ x (a.dinst Dim.zero) →
      Checks W Γ y (a.dinst Dim.one) → Synth W Γ (.path a x y) (.univ l)
  | atp {Γ p t a x y} {r : Dim} : Synth W Γ p t → Red W t (.path a x y) →
      r.width ≤ Γ.dims → Synth W Γ (.atp p r x y) (a.dinst r)
  | coe {Γ : Ctx} {a l x} {r : Dim} : Forms W Γ.dim a l → r.width ≤ Γ.dims →
      ConstantOn W a r → Checks W Γ x (a.dinst Dim.zero) →
      Synth W Γ (.coe a r x) (a.dinst Dim.one)
  | hfill {Γ a l x w} {r : Dim} : Forms W Γ a l → Checks W Γ x a →
      Tube W Γ a.dwk x w → r.width ≤ Γ.dims → Synth W Γ (.hfill a w x r) a
  | fill {Γ : Ctx} {a l x w} {r : Dim} : Forms W Γ.dim a l → Checks W Γ x (a.dinst Dim.zero) →
      Tube W Γ a x w → r.width ≤ Γ.dims → Synth W Γ (.fill a w x r) (a.dinst r)
  | glue {Γ a l w} : Forms W Γ a l → Patches W Γ l a w →
      Synth W Γ (.glue a w) (.univ l)
  | unglue {Γ a l w x} : Forms W Γ (.glue a w) l → Checks W Γ x (.glue a w) →
      Synth W Γ (.unglue (.glue a w) x) a
  | unglueU {Γ a l m w x} : Forms W Γ (.hfill (.univ l) w a Dim.one) m →
      Checks W Γ x (.hfill (.univ l) w a Dim.one) →
      Synth W Γ (.unglue (.hfill (.univ l) w a Dim.one) x) a
  | elim {Γ : Ctx} {i S a l w x} : W.shapes[i]? = some S →
      Forms W (Γ.bind (.hit i)) a l → Methods W Γ i a S .nil 0 w → Checks W Γ x (.hit i) →
      Synth W Γ (.elim i a w x) (a.inst x)
  | ann {Γ a l x} : Forms W Γ a l → Checks W Γ x a → Synth W Γ (.ann a x) a

inductive Forms (W : World) : Ctx → Term → Level → Prop where
  | intro {Γ a t l} : Synth W Γ a t → Red W t (.univ l) → Forms W Γ a l

/-- Checking is used with an already formed goal. In particular the
goal of a top-level definition must itself pass formation first. -/
inductive Checks (W : World) : Ctx → Term → Term → Prop where
  | synth {Γ x a b} : Synth W Γ x a → Conv W a b → Checks W Γ x b
  | lam {Γ : Ctx} {a b t u} : Red W t (.pi a b) → Checks W (Γ.bind a) u b →
      Checks W Γ (.lam u) t
  | pair {Γ a b t x y} : Red W t (.sigma a b) → Checks W Γ x a →
      Checks W Γ y (b.inst x) → Checks W Γ (.pair x y) t
  | line {Γ : Ctx} {a x y t b} : Red W t (.path a x y) → Checks W Γ.dim b a →
      Conv W (b.dinst Dim.zero) x → Conv W (b.dinst Dim.one) y → Checks W Γ (.line b) t
  | pack {Γ a w t u x} : Red W t (.glue a w) → Checks W Γ x a → Parts W Γ x w.refine u →
      Checks W Γ (.pack (.glue a w) u x) t
  | packU {Γ a w l t u x} : Red W t (.hfill (.univ l) w a Dim.one) → Checks W Γ x a →
      Parts W Γ x w.refine u → Checks W Γ (.pack (.hfill (.univ l) w a Dim.one) u x) t

/-- Each stored guard has a single face. The reader can expand a
disjunction into several clauses. Each body is local to its face. -/
inductive Tube (W : World) : Ctx → Term → Term → Term → Prop where
  | nil {Γ a x} : Tube W Γ a x .nil
  | cons {Γ : Ctx} {a x : Term} {r : Dim} {f b w} : r.width ≤ Γ.dims → r.faces = [f] →
      Checks W (Γ.restrict f).dim b (a.dsub (Dim.up (Face.subst f))) →
      Conv W (b.dinst Dim.zero) (x.dsub (Face.subst f)) →
      Agrees W r (.line b) w → Tube W Γ a x w → Tube W Γ a x (.cons r (.line b) w)

inductive Patches (W : World) : Ctx → Level → Term → Term → Prop where
  | nil {Γ l a} : Patches W Γ l a .nil
  | cons {Γ : Ctx} {l} {a : Term} {r : Dim} {f b e w} : r.width ≤ Γ.dims → r.faces = [f] →
      Checks W (Γ.restrict f) (.pair b e) (Term.patch l (a.dsub (Face.subst f))) →
      Agrees W r (.pair b e) w → Patches W Γ l a w →
      Patches W Γ l a (.cons r (.pair b e) w)

inductive Parts (W : World) : Ctx → Term → Term → Term → Prop where
  | nil {Γ x} : Parts W Γ x .nil .nil
  | cons {Γ : Ctx} {x : Term} {r : Dim} {f} {p y w t : Term} : r.faces = [f] →
      Checks W (Γ.restrict f) y (p.dsub (Face.subst f)).sideType →
      Conv W ((p.dsub (Face.subst f)).toBase y) (x.dsub (Face.subst f)) →
      Agrees W r y t → Parts W Γ x w t → Parts W Γ x (.cons r p w) (.cons r y t)

inductive Methods (W : World) : Ctx → Nat → Term → Shape → Term → Nat → Term → Prop where
  | nil {Γ i a prior k} : Methods W Γ i a [] prior k prior
  | cons {Γ : Ctx} {i} {a : Term} {c : Cell} {cs} {prior : Term} {k b w} : Checks W (Γ.extend c.arity) b
      ((a.raise 0 c.arity).inst (.cell i (c.generic k))) → Respects W c prior b →
      Methods W Γ i a cs (prior.snoc (Term.bindDims c.arity b)) (k+1) w →
      Methods W Γ i a (c :: cs) prior k w
end

inductive World.Valid : World → Prop where
  | empty : World.Valid {}
  | shape {W : World} {S : Shape} : W.Valid → S.Valid →
      World.Valid { W with shapes := W.shapes.push S }
  | define {W : World} {a l t} : W.Valid → Forms W {} a l → Checks W {} t a →
      World.Valid { W with defs := W.defs.push ⟨a,t⟩ }

end Jihoo.Higher
