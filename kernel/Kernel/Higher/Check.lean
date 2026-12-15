import Kernel.Higher.Sides

/-! Elaboration fills in path endpoints from the synthesized type.
User-supplied terms, including the goal, are always checked before
they can be used in a new declaration. -/
namespace Jihoo.Higher

structure Inferred (W : World) (Γ : Ctx) where
  term : Term
  type : Term
  proof : Synth W Γ term type

structure Formed (W : World) (Γ : Ctx) where
  term : Term
  level : Level
  proof : Forms W Γ term level

structure Pass (W : World) where
  infer : (Γ : Ctx) → Term → Result (Inferred W Γ)
  check : Check W

structure Budget where
  nesting : Nat := 256
  depth : Nat := 512

namespace Pass
variable {W : World} (p : Pass W) (depth : Nat)

def form (Γ : Ctx) (u : Term) : Result (Formed W Γ) := do
  let a ← p.infer Γ u
  match ← head W depth a.type with
  | ⟨.univ _,h⟩ => return ⟨_,_,.intro a.proof h⟩
  | ⟨t,_⟩ => throw s!"expected a type, found a term of {t.kind}"

private def synthesize (Γ : Ctx) : Term → Result (Inferred W Γ)
  | .var i =>
    match h : Γ.lookup i with
    | some _ => .ok ⟨_,_,.var h⟩
    | none => throw s!"unbound variable {i}"
  | .ref i us =>
    match h : W.defs[i]? with
    | some _ => .ok ⟨_,_,.ref (us := us) h⟩
    | none => throw s!"unknown definition {i}"
  | .univ l => .ok ⟨_,_,.univ (l := l)⟩
  | .hit i =>
    match h : W.shapes[i]? with
    | some _ => .ok ⟨_,_,.hit h⟩
    | none => throw s!"unknown higher inductive type {i}"
  | .cell i v =>
    match h : W.shapes[i]? with
    | some S =>
      if e : S.Fits Γ.dims v then .ok ⟨_,_,.cell h e⟩
      else throw "bad constructor, arity or dimension scope"
    | none => throw s!"unknown higher inductive type {i}"
  | .family i us ps => do
    match h : W.signatures[i]? with
    | some s =>
      if e : us.length = s.numLevels then
        let v ← context "parameters" <| checkArguments p.check Γ [] (s.params.map (Term.levels us)) ps
        return ⟨_,_,.family h e v.property⟩
      throw "wrong number of universe arguments"
    | none => throw "unknown inductive family"
  | .intro d k xs ds => do
    let a ← p.form depth Γ d
    let ⟨.family i us ps,hd⟩ ← head W depth a.term | throw "expected an inductive family"
    match h : W.signatures[i]? with
    | none => throw "unknown inductive family"
    | some s =>
      match e : s.constructors[k]? with
      | none => throw "unknown constructor"
      | some c =>
        let fields ← checkArguments p.check Γ [] (c.domains (.family i us ps)) xs
        let ok ← checkCoords Γ c.arity ds
        return ⟨_,_,.intro a.proof hd h e fields.property ok.property.1 ok.property.2⟩
  | .ind d m w x => do
    let a ← p.form depth Γ d
    let ⟨.family i us ps,hd⟩ ← head W depth a.term | throw "expected an inductive family"
    match h : W.signatures[i]? with
    | none => throw "unknown inductive family"
    | some s =>
      let b ← context "motive" (p.form depth (Γ.bind (.family i us ps)) m)
      let t ← context "eliminand" (p.check Γ x (.family i us ps))
      let cases ← checkBranches p.check Γ (.family i us ps) b.term s.constructors .nil 0 w
      return ⟨_,_,.ind a.proof hd h b.proof t.property cases.property⟩
  | .pi a b => do
    let x ← p.form depth Γ a
    let y ← p.form depth (Γ.bind x.term) b
    return ⟨_,_,.pi x.proof y.proof⟩
  | .sigma a b => do
    let x ← p.form depth Γ a
    let y ← p.form depth (Γ.bind x.term) b
    return ⟨_,_,.sigma x.proof y.proof⟩
  | .app f x => do
    let g ← p.infer Γ f
    match ← head W depth g.type with
    | ⟨.pi a _,h⟩ =>
      let v ← context "argument" (p.check Γ x a)
      return ⟨_,_,.app g.proof h v.property⟩
    | ⟨t,_⟩ => throw s!"expected a function type, found {t.kind}"
  | .fst x => do
    let v ← p.infer Γ x
    match ← head W depth v.type with
    | ⟨.sigma ..,h⟩ => return ⟨_,_,.fst v.proof h⟩
    | ⟨t,_⟩ => throw s!"first projection needs Sigma, found {t.kind}"
  | .snd x => do
    let v ← p.infer Γ x
    match ← head W depth v.type with
    | ⟨.sigma ..,h⟩ => return ⟨_,_,.snd v.proof h⟩
    | ⟨t,_⟩ => throw s!"second projection needs Sigma, found {t.kind}"
  | .path a x y => do
    let b ← p.form depth Γ.dim a
    let u ← context "left endpoint" (p.check Γ x (b.term.dinst Dim.zero))
    let v ← context "right endpoint" (p.check Γ y (b.term.dinst Dim.one))
    return ⟨_,_,.path b.proof u.property v.property⟩
  | .atp q r _ _ => do
    let hr ← coordinate Γ r
    let v ← p.infer Γ q
    match ← head W depth v.type with
    | ⟨.path ..,h⟩ => return ⟨_,_,.atp v.proof h hr.property⟩
    | ⟨t,_⟩ => throw s!"expected a path type, found {t.kind}"
  | .coe a r x => do
    let hr ← coordinate Γ r
    let b ← context "transport family" (p.form depth Γ.dim a)
    let const ← constant (convert W depth) b.term r
    let v ← context "transport input" (p.check Γ x (b.term.dinst Dim.zero))
    return ⟨_,_,.coe b.proof hr.property const.property v.property⟩
  | .hfill a walls x r => do
    let hr ← coordinate Γ r
    let b ← p.form depth Γ a
    let v ← context "cap" (p.check Γ x b.term)
    let t ← checkTube p.check (convert W depth) Γ b.term.dwk v.val (← splitWalls Γ walls)
    return ⟨_,_,.hfill b.proof v.property t.property hr.property⟩
  | .fill a walls x r => do
    let hr ← coordinate Γ r
    let b ← p.form depth Γ.dim a
    let v ← context "cap" (p.check Γ x (b.term.dinst Dim.zero))
    let t ← checkTube p.check (convert W depth) Γ b.term v.val (← splitWalls Γ walls)
    return ⟨_,_,.fill b.proof v.property t.property hr.property⟩
  | .glue a walls => do
    let b ← p.form depth Γ a
    let w ← checkPatches p.check (convert W depth) Γ b.level b.term (← splitWalls Γ walls)
    return ⟨_,_,.glue b.proof w.property⟩
  | .unglue a x => do
    match ← p.form depth Γ a with
    | ⟨.glue b w, _, h⟩ =>
      let v ← p.check Γ x (.glue b w)
      return ⟨_,_,.unglue h v.property⟩
    | ⟨.hfill (.univ l) w b r, _, h⟩ =>
      if e : r = Dim.one then
        let v ← p.check Γ x (.hfill (.univ l) w b Dim.one)
        return ⟨_,_,.unglueU (e ▸ h) v.property⟩
      throw "unglue requires a full universe composition"
    | _ => throw "unglue needs an explicit Glue or universe composition"
  | .elim i a methods x => do
    match h : W.shapes[i]? with
    | none => throw s!"unknown higher inductive type {i}"
    | some S =>
      let b ← context "motive" (p.form depth (Γ.bind (.hit i)) a)
      let v ← context "eliminand" (p.check Γ x (.hit i))
      let w ← checkMethods p.check (convert W depth) Γ i b.term S .nil 0 methods
      return ⟨_,_,.elim h b.proof w.property v.property⟩
  | .ann a x => do
    let b ← p.form depth Γ a
    let v ← p.check Γ x b.term
    return ⟨_,_,.ann b.proof v.property⟩
  | t => throw s!"cannot infer {t.kind}, supply a type annotation"

private def against (Γ : Ctx) (u : Term) (t : Term) : Result { v // Checks W Γ v t } := do
  match u with
  | .lam b =>
    match ← head W depth t with
    | ⟨.pi a c,h⟩ =>
      let v ← p.check (Γ.bind a) b c
      return ⟨_,.lam h v.property⟩
    | ⟨a,_⟩ => throw s!"lambda expects Pi, found {a.kind}"
  | .pair x y =>
    match ← head W depth t with
    | ⟨.sigma a b,h⟩ =>
      let v ← context "first field" (p.check Γ x a)
      let w ← context "second field" (p.check Γ y (b.inst v.val))
      return ⟨_,.pair h v.property w.property⟩
    | ⟨a,_⟩ => throw s!"pair expects Sigma, found {a.kind}"
  | .line b =>
    match ← head W depth t with
    | ⟨.path a x y,h⟩ =>
      let v ← context "path body" (p.check Γ.dim b a)
      let left ← context "path at zero" (convert W depth (v.val.dinst Dim.zero) x)
      let right ← context "path at one" (convert W depth (v.val.dinst Dim.one) y)
      return ⟨_,.line h v.property left.property right.property⟩
    | ⟨a,_⟩ => throw s!"interval abstraction expects PathP, found {a.kind}"
  | .pack _ u x =>
    match ← head W depth t with
    | ⟨.glue a w,h⟩ =>
      let v ← context "glue base" (p.check Γ x a)
      let parts ← checkParts p.check (convert W depth) Γ v.val w u
      return ⟨_,.pack h v.property parts.property.1 parts.property.2⟩
    | ⟨.hfill (.univ _) w a r,h⟩ =>
      if e : r = Dim.one then
        let v ← context "glue base" (p.check Γ x a)
        let parts ← checkParts p.check (convert W depth) Γ v.val w u
        return ⟨_,.packU (e ▸ h) v.property parts.property.1 parts.property.2⟩
      throw "glue requires a full universe composition"
    | ⟨a,_⟩ => throw s!"glue expects Glue or a universe composition, found {a.kind}"
  | x =>
    -- Synthesis examines the same node. Spend a level of nesting
    -- only when descending to one of its children.
    let v ← p.synthesize depth Γ x
    let eq ← convert W depth v.type t
    return ⟨_,.synth v.proof eq.property⟩

def build (W : World) (depth : Nat) : Nat → Pass W
  | 0 => ⟨fun _ _ => throw "term depth exceeded", fun _ _ _ => throw "term depth exceeded"⟩
  | n+1 =>
    -- Descend only as far as the term requires. Building the next
    -- pass at the call site lets the environment stay exclusive.
    ⟨fun Γ t => (build W depth n).synthesize depth Γ t,
      fun Γ t a => (build W depth n).against depth Γ t a⟩

end Pass

abbrev Theory := { W : World // W.Valid }

namespace Theory
def empty : Theory := ⟨{},.empty⟩

def declare (T : Theory) (S : Shape) : Result Theory :=
  if h : S.Valid then .ok ⟨_,.shape T.property h⟩
  else throw "invalid cell boundary, scope or intersection"

def pass (T : Theory) (budget : Budget := {}) := Pass.build T.val budget.depth budget.nesting

structure Checked (T : Theory) where
  goal : Formed T.val {}
  value : Term
  proof : Checks T.val {} value goal.term

def check (T : Theory) (goal candidate : Term) (budget : Budget := {}) : Result (Checked T) := do
  let p := T.pass budget
  let a ← context "goal" (p.form budget.depth {} goal)
  let t ← p.check {} candidate a.term
  return ⟨a, t.val, t.property⟩

def add (T : Theory) (t : Checked T) : Theory :=
  ⟨_,.define T.property t.goal.proof t.proof⟩

def define (T : Theory) (goal candidate : Term) (budget : Budget := {}) : Result Theory := do
  return T.add (← T.check goal candidate budget)

end Theory
end Jihoo.Higher
