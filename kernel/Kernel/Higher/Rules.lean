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

/-- An eliminator's method must compute to the previously checked
method on each face of its cell. Outer dimensions stay in scope. -/
def Respects (W : World) (c : Cell) (prior : Term) (b : Term) :=
  ∀ w ∈ c.walls, ∀ f ∈ w.1.faces, ∃ t,
    (prior.raise 0 c.arity).method? (w.2.subst (Face.subst f)) = some t ∧
    Conv W (b.dsub (Face.subst f)) t

def Term.snoc : Term → Term → Term
  | .cons r u w, t => .cons r u (w.snoc t)
  | _, t => .cons Dim.one t .nil

mutual
/-- Synthesis exposes types only through forward computation. -/
inductive Synth (W : World) : Ctx → Term → Term → Prop where
  | var {Γ : Ctx} {i a} : Γ.lookup i = some a → Synth W Γ (.var i) a
  | ref {Γ i d us} : W.defs[i]? = some d → Synth W Γ (.ref i us) (d.type.levels us)
  | univ {Γ l} : Synth W Γ (.univ l) (.univ l.succ)
  | hit {Γ i S} : W.shapes[i]? = some S → Synth W Γ (.hit i) (.univ 0)
  | cell {Γ : Ctx} {i S p} : W.shapes[i]? = some S → Shape.Fits S Γ.dims p →
      Synth W Γ (.cell i p) (.hit i)
  | family {Γ i s us ps} : W.signatures[i]? = some s → us.length = s.numLevels →
      Arguments W Γ [] (s.params.map (Term.levels us)) ps →
      Synth W Γ (.family i us ps) (.univ (s.level.inst us))
  | intro {Γ : Ctx} {d l i s us ps k c xs} {ds : List Dim} : Forms W Γ d l →
      Red W d (.family i us ps) → W.signatures[i]? = some s → s.constructors[k]? = some c →
      Arguments W Γ [] (c.domains (.family i us ps)) xs → ds.length = c.arity →
      (∀ r ∈ ds, r.width ≤ Γ.dims) →
      Synth W Γ (.intro (.family i us ps) k xs ds) (.family i us ps)
  | ind {Γ : Ctx} {d l i s us ps m u x w} : Forms W Γ d l → Red W d (.family i us ps) →
      W.signatures[i]? = some s → Forms W (Γ.bind (.family i us ps)) m u →
      Checks W Γ x (.family i us ps) →
      Branches W Γ (.family i us ps) m s.constructors .nil 0 w →
      Synth W Γ (.ind (.family i us ps) m w x) (m.inst x)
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
  | pack {Γ a w t u x} : Red W t (.glue a w) → Checks W Γ x a →
      w.refine.extent = u.extent → Parts W Γ x w u →
      Checks W Γ (.pack (.glue a w) u x) t
  | packU {Γ a w l t u x} : Red W t (.hfill (.univ l) w a Dim.one) → Checks W Γ x a →
      w.refine.extent = u.extent → Parts W Γ x w u → Checks W Γ (.pack (.hfill (.univ l) w a Dim.one) u x) t

/-- Each inhabited guard has a single face. An inconsistent clause
still contributes to the interval extent. Its body is inaccessible
under every substitution and carries no term data. -/
inductive Tube (W : World) : Ctx → Term → Term → Term → Prop where
  | nil {Γ a x} : Tube W Γ a x .nil
  | empty {Γ : Ctx} {a x w} {r : Dim} : r.width ≤ Γ.dims → r.faces = [] →
      Tube W Γ a x w → Tube W Γ a x (.cons r (.line .nil) w)
  | cons {Γ : Ctx} {a x : Term} {r : Dim} {f b w} : r.width ≤ Γ.dims → r.faces = [f] →
      Checks W (Γ.restrict f).dim b (a.dsub (Dim.up (Face.subst f))) →
      Conv W (b.dinst Dim.zero) (x.dsub (Face.subst f)) →
      Agrees W r (.line b) w → Tube W Γ a x w → Tube W Γ a x (.cons r (.line b) w)

inductive Patches (W : World) : Ctx → Level → Term → Term → Prop where
  | nil {Γ l a} : Patches W Γ l a .nil
  | empty {Γ : Ctx} {l a w} {r : Dim} : r.width ≤ Γ.dims → r.faces = [] →
      Patches W Γ l a w → Patches W Γ l a (.cons r (.pair .nil .nil) w)
  | cons {Γ : Ctx} {l} {a : Term} {r : Dim} {f b e w} : r.width ≤ Γ.dims → r.faces = [f] →
      Checks W (Γ.restrict f) (.pair b e) (Term.patch l (a.dsub (Face.subst f))) →
      Agrees W r (.pair b e) w → Patches W Γ l a w →
      Patches W Γ l a (.cons r (.pair b e) w)

/-- Check each partial element in the patch selected by its own
face. The pack rules separately enforce exact coverage of the type. -/
inductive Parts (W : World) : Ctx → Term → Term → Term → Prop where
  | nil {Γ x w} : Parts W Γ x w .nil
  | cons {Γ : Ctx} {x : Term} {r : Dim} {f} {p y w t : Term} : r.width ≤ Γ.dims →
      r.faces = [f] → (w.dsub (Face.subst f)).active? = some p →
      Checks W (Γ.restrict f) y p.sideType → Conv W (p.toBase y) (x.dsub (Face.subst f)) →
      Agrees W r y t → Parts W Γ x w t → Parts W Γ x w (.cons r y t)

/-- Check the actual values of a dependent telescope from left to right. -/
inductive Arguments (W : World) : Ctx → List Term → List Term → Term → Prop where
  | nil {Γ vs} : Arguments W Γ vs [] .nil
  | cons {Γ vs} {a : Term} {as x xs} : Checks W Γ x (a.openSlots vs []) →
      Arguments W Γ (vs ++ [x]) as xs → Arguments W Γ vs (a :: as) (.cons .one x xs)

inductive Branches (W : World) : Ctx → Term → Term →
    List Constructor → Term → Nat → Term → Prop where
  | nil {Γ d m prior k} : Branches W Γ d m [] prior k prior
  | cons {c : Constructor} {Γ d m cs prior k w a b u} : c.methodType? d m prior k = some a →
      Checks W Γ b a → c.branchBody? b = some u →
      Branches W Γ d m cs (prior.snoc b) (k+1) w →
      Branches W Γ d m (c :: cs) prior k w

inductive Methods (W : World) : Ctx → Nat → Term → Shape → Term → Nat → Term → Prop where
  | nil {Γ i a prior k} : Methods W Γ i a [] prior k prior
  | cons {Γ : Ctx} {i} {a : Term} {c : Cell} {cs} {prior : Term} {k b w} : Checks W (Γ.extend c.arity) b
      ((a.raise 0 c.arity).inst (.cell i (c.generic k))) → Respects W c prior b →
      Methods W Γ i a cs (prior.snoc (Term.bindDims c.arity b)) (k+1) w →
      Methods W Γ i a (c :: cs) prior k w
end

/-- Check every field before the inductive type enters the world.
Only the designated recursive slots can refer to the current type. -/
inductive Telescope (W : World) : Ctx → List Term → Level → Prop where
  | nil {Γ} : Telescope W Γ [] 0
  | cons {Γ a as} {l m : Level} : Forms W Γ a l → Telescope W (Γ.bind a) as m →
      Telescope W Γ (a :: as) (l.join m)

/-- Check the domains of recursive functions without introducing
any recursive variables into the context. Include their universes in
the level of the inductive type. -/
inductive Domains (W : World) (Γ : Ctx) : List Term → Level → Prop where
  | nil : Domains W Γ [] 0
  | cons {a as l m} : Forms W Γ a l → Domains W Γ as m → Domains W Γ (a :: as) (l.join m)

/-- A boundary can pass a branch to an earlier constructor only if
its domain agrees after substituting the ordinary arguments. -/
def BranchesFit (W : World) (c : Constructor) (vs : List Term) (offset : Nat)
    (domains : List Term) (js : List Nat) :=
  ∀ a ∈ c.branches.zipIdx, ∃ k b,
    js[c.branchStart+a.2]? = some (offset+k) ∧ domains[k]? = some b ∧
    Conv W (a.1.openSlots vs []) b

inductive End (W : World) (Γ : Ctx) (params domains : List Term) (prior : List Constructor) :
    Nat → List (Nat × Nat) → Boundary → Prop where
  | input {n links j} : j < n → End W Γ params domains prior n links (.input j)
  | link {n links k a b} {r : Dim} : links[k]? = some (a,b) → r.width ≤ Γ.dims →
      End W Γ params domains prior n links (.link (n+k) a b r)
  | branch {n links k a x} : domains[k]? = some a → Checks W Γ x a →
      End W Γ params domains prior n links (.branch (n+links.length+k) x)
  | node {n links k c xs} {js : List Nat} {ds : List Dim} : prior[k]? = some c →
      Arguments W Γ params c.fields xs → c.Fits n links js →
      BranchesFit W c (params ++ xs.items) (n+links.length) domains js →
      ds.length = c.arity → (∀ r ∈ ds, r.width ≤ Γ.dims) →
      End W Γ params domains prior n links (.node k xs js ds)
  | letPoint {n links a b} : End W Γ params domains prior n links a →
      End W Γ params domains prior (n+1) (Boundary.shiftLinks links) b →
      End W Γ params domains prior n links (.letPoint a b)

inductive Constructors (W : World) (Γ : Ctx) : List Constructor → List Constructor → Level → Prop where
  | nil {prior} : Constructors W Γ prior [] 0
  | cons {c : Constructor} {prior cs} {l u m : Level} : Telescope W Γ c.fields l → c.ValidLinks →
      Domains W (Γ.bindAll c.fields) c.branches u →
      (∀ pair ∈ c.faces,
        let valid := End W ((Γ.bindAll c.fields).extend c.arity)
          (Term.vars Γ.vars.length c.fields.length) c.branches prior c.points c.links
        valid pair.1 ∧ valid pair.2) →
      Constructors W Γ (prior ++ [c]) cs m → Constructors W Γ prior (c :: cs) (l.join (u.join m))

/-- Compatibility is tested in a generic cube with the recursive
inputs left free. All boundary tags refer strictly backwards. -/
def Signature.Coherent (W : World) (s : Signature) :=
  ∀ c ∈ s.constructors, ∀ a ∈ c.walls, ∀ b ∈ c.walls, ∀ f ∈ (a.1.meet b.1).faces,
    let read := fun e => (c.value (s.generic W.signatures.size c.count)
      (.args (Term.vars c.count)) (Term.coords c.arity) e).dsub (Face.subst f)
    Conv (W.extend s) (read a.2) (read b.2)

inductive World.Valid : World → Prop where
  | empty : World.Valid {}
  | shape {W : World} {S : Shape} : W.Valid → S.Valid →
      World.Valid { W with shapes := W.shapes.push S }
  | signature {W : World} {s : Signature} {l} : W.Valid → Telescope W {} s.params l →
      Constructors W (({} : Ctx).bindAll s.params) [] s.constructors s.level →
      s.Coherent W → World.Valid (W.extend s)
  | define {W : World} {a l t} : W.Valid → Forms W {} a l → Checks W {} t a →
      World.Valid { W with defs := W.defs.push ⟨a,t⟩ }

end Jihoo.Higher
