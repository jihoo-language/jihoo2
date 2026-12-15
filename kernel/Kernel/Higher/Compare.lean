import Kernel.Higher.Head

/-! Equality testing follows heads on demand. Positive answers carry
a conversion derivation. Failure can also mean that the implemented
reductions did not suffice. -/
namespace Jihoo.Higher

private def proved {P : Prop} (h : P) : Result (Evidence P) := .ok ⟨(),h⟩

def Term.kind : Term → String
  | .var i => s!"variable {i}"
  | .ref i _ => s!"definition {i}"
  | .univ l => s!"U {repr l}"
  | .hit i => s!"type {i}"
  | .cell i p =>
    let coords := if p.args.isEmpty then "" else " at " ++ reprStr p.args
    s!"constructor {i}.{p.tag}{coords}"
  | .family i _ _ => s!"inductive family {i}"
  | .intro _ k _ _ => s!"constructor {k}"
  | .ind .. => "induction"
  | .pi .. => "Pi"
  | .lam .. => "lambda"
  | .app .. => "application"
  | .sigma .. => "Sigma"
  | .pair .. => "pair"
  | .fst .. => "first projection"
  | .snd .. => "second projection"
  | .path .. => "PathP"
  | .line .. => "path abstraction"
  | .atp .. => "path application"
  | .coe .. => "transport"
  | .hfill .. => "homogeneous filling"
  | .fill .. => "dependent filling"
  | .glue .. => "Glue"
  | .pack .. => "glue"
  | .unglue .. => "unglue"
  | .elim .. => "elimination"
  | .nil => "empty system"
  | .cons .. => "system"
  | .ann .. => "annotation"

abbrev Compare (W : World) := (x y : Term) → Result (Evidence (Conv W x y))

def context {α : Type} (label : String) (x : Result α) : Result α :=
  x.mapError fun s => label ++ " / " ++ s

def agree {W : World} (go : Compare W) (r : Dim) (x : Term) :
    (w : Term) → Result (Evidence (Agrees W r x w))
  | .nil => .ok ⟨(),.nil⟩
  | .cons s y w => do
    let a ← context "incompatible walls" <| allOf (P := fun f =>
        Conv W (x.dsub (Face.subst f)) (y.dsub (Face.subst f)))
      (fun f => go (x.dsub (Face.subst f)) (y.dsub (Face.subst f))) (r.meet s).faces
    return ⟨(), .cons a.property (← agree go r x w).property⟩
  | _ => throw "expected a system"

private def overlaps {W : World} (go : Compare W) :
    (w t : Term) → Result (Evidence (Overlaps W w t))
  | .nil, _ => .ok ⟨(),.nil⟩
  | .cons r x w, t => do
    let h ← agree go r x t
    return ⟨(),.cons h.property (← overlaps go w t).property⟩
  | _, _ => throw "expected a system"

private def sameSystem {W : World} (go : Compare W) (w t : Term) :
    Result (Evidence (SameSystem W w t)) := do
  if h : w = t then return ⟨(), h ▸ SameSystem.refl⟩
  if e : w.extent = t.extent then return ⟨(), .faces e (← overlaps go w t).property⟩
  throw "different system extents"

/-- Follow the first projection through a pair and verify its sibling
independently. To go under a lambda or a path, check that the application
uses the fresh variable and that its head is independent of it. -/
private def contract {W : World} (go : Compare W) :
    Nat → (b : Term) → Result { t // Contract W b t }
  | 0,_ => throw "eta contraction depth exceeded"
  | n+1,b => do
    match ← head W (n+1) b with
    | ⟨.pair a c,h⟩ =>
      let ⟨.fst t,e⟩ ← contract go n a | throw "expected a first projection for eta"
      return ⟨t,.pair h e (← go c (.snd t)).property⟩
    | ⟨.lam a,h⟩ =>
      let ⟨.app f (.var 0),e⟩ ← contract go n a | throw "expected the bound argument for eta"
      let t := f.inst .nil
      if eq : f = t.wk then return ⟨t,.lam h (eq ▸ e)⟩
      throw "function eta would capture a variable"
    | ⟨.line a,h⟩ =>
      let ⟨.atp p r _ _,e⟩ ← contract go n a | throw "expected a path application for eta"
      let t := p.dinst Dim.zero
      if dim : r = Dim.var 0 then
        if eq : p = t.dwk then return ⟨t,.line h (eq ▸ dim ▸ e)⟩
        throw "path eta would capture a dimension"
      throw "path eta needs the bound dimension"
    | ⟨_,h⟩ => return ⟨_,.head h⟩

private def compareHeads {W : World} (go : Compare W) (depth : Nat) : Compare W
  | .univ l, .univ m =>
    if h : l.Same m then proved (.level h) else throw "universe levels differ"
  | .family i us ps, .family j vs qs => do
    if h : i = j then
      if e : Level.Agree us vs then
        return ⟨(), h ▸ Conv.family e (← go ps qs).property⟩
    throw "different inductive families"
  | .intro d k xs rs, .intro t j ys ss => do
    if h : k = j then
      if e : rs = ss then
        return ⟨(), h ▸ e ▸ Conv.intro (← go d t).property (← go xs ys).property⟩
    throw "different constructors or coordinates"
  | .ind d a w x, .ind t b v y => do
    proved (.ind (← go d t).property (← go a b).property (← go w v).property (← go x y).property)
  | .pi a b, .pi c d => do
    proved (.pi (← go a c).property (← go b d).property)
  | .lam b, .lam d => do proved (.lam (← go b d).property)
  | .app f x, .app g y => do proved (.app (← go f g).property (← go x y).property)
  | .sigma a b, .sigma c d => do
    proved (.sigma (← go a c).property (← go b d).property)
  | .pair a b, .pair c d => do
    proved (.pair (← go a c).property (← go b d).property)
  | .fst x, .fst y => do proved (.fst (← go x y).property)
  | .snd x, .snd y => do proved (.snd (← go x y).property)
  | .path a x y, .path b u v => do
    proved (.path (← go a b).property (← go x u).property (← go y v).property)
  | .line x, .line y => do proved (.line (← go x y).property)
  | .atp p r x y, .atp q s u v => do
    if h : r = s then
      proved (h ▸ Conv.atp (← go p q).property (← go x u).property (← go y v).property)
    else throw "different path coordinates"
  | .coe a r x, .coe b s y => do
    if h : r = s then proved (h ▸ Conv.coe (← go a b).property (← go x y).property)
    else throw "different transport extents"
  | .hfill a w x r, .hfill b t y s => do
    if h : r = s then
      proved (h ▸ Conv.hfill (← go a b).property
        (← sameSystem go w t).property (← go x y).property)
    else throw "different filling coordinates"
  | .glue a w, .glue b t => do proved (.glue (← go a b).property (← sameSystem go w t).property)
  | .pack a w x, .pack b t y => do
    proved (.pack (← go a b).property (← sameSystem go w.refine t.refine).property
      (← go x y).property)
  | .unglue a x, .unglue b y => do proved (.unglue (← go a b).property (← go x y).property)
  | .elim i a w x, .elim j b t y => do
    if h : i = j then
      proved (h ▸ Conv.elim (← go a b).property (← go w t).property (← go x y).property)
    else throw "different elimination types"
  | .cons r x w, .cons s y t => do
    if h : r = s then proved (h ▸ Conv.cons (← go x y).property (← go w t).property)
    else throw "different argument guards"
  | .pair a b, t => do
    proved (.pairEtaL (← go a (.fst t)).property (← go b (.snd t)).property)
  | t, .pair a b => do
    proved (.pairEtaR (← go (.fst t) a).property (← go (.snd t) b).property)
  | .lam b, t => do proved (.funEtaL (← go b (.app t.wk (.var 0))).property)
  | t, .lam b => do proved (.funEtaR (← go (.app t.wk (.var 0)) b).property)
  | .line b, t => do
    let ⟨.atp p r _ _,e⟩ ← contract go depth b | throw "expected a path application for eta"
    if h : r = Dim.var 0 then proved (.pathEtaL (h ▸ e) (← go p t.dwk).property)
    else throw "path eta needs the bound dimension"
  | t, .line b => do
    let ⟨.atp p r _ _,e⟩ ← contract go depth b | throw "expected a path application for eta"
    if h : r = Dim.var 0 then proved (.pathEtaR (h ▸ e) (← go t.dwk p).property)
    else throw "path eta needs the bound dimension"
  | x, y => throw s!"cannot convert {x.kind} to {y.kind}"

/-- A single direct contraction. Stop before entering the result so
a shared inner computation can be compared by congruence. -/
private def immediate {W : World} : (u : Term) → Option (Reduced W u)
  | .ann .. => some ⟨_,.ann⟩
  | .app (.lam _) _ => some ⟨_,.beta⟩
  | .fst (.pair ..) => some ⟨_,.first⟩
  | .snd (.pair ..) => some ⟨_,.second⟩
  | .atp p r _ _ =>
    if h : r = Dim.zero then some ⟨_,h ▸ Red.left⟩
    else if h : r = Dim.one then some ⟨_,h ▸ Red.right⟩
    else match p with
      | .line _ => some ⟨_,.dbeta⟩
      | _ => none
  | .coe _ r _ => if h : r = Dim.one then some ⟨_,h ▸ Red.full⟩ else none
  | _ => none

/-- Open one named definition at the head of an application and
instantiate its explicit binders, leaving all other names folded. -/
private def openName (W : World) : Nat → (u : Term) → Option (Reduced W u)
  | 0, _ => none
  | _+1, .ref i _ =>
    match h : W.defs[i]? with
    | some _ => some ⟨_,.delta h⟩
    | none => none
  | n+1, .app f _ => do
    let ⟨.lam _,h⟩ ← openName W n f | none
    return ⟨_,(Red.app h).trans .beta⟩
  | n+1, .fst p => do
    let ⟨.pair ..,h⟩ ← openName W n p | none
    return ⟨_,(Red.fst h).trans .first⟩
  | n+1, .snd p => do
    let ⟨.pair ..,h⟩ ← openName W n p | none
    return ⟨_,(Red.snd h).trans .second⟩
  | _, _ => none

private abbrev Probe (W : World) := (x y : Term) → Option (Evidence (Conv W x y))

private def matchSpine {W : World} (go : Probe W) (n : Nat) : Probe W
  | .fst p, .fst q => do return ⟨(),.fst (← go p q).property⟩
  | .snd p, .snd q => do return ⟨(),.snd (← go p q).property⟩
  | .app f a, .app g b => do
    return ⟨(),.app (← go f g).property (← go a b).property⟩
  | .atp p r a b, .atp q s u v => do
    if e : r = s then
      return ⟨(),e ▸ Conv.atp (← go p q).property (← go a u).property
        (← go b v).property⟩
    none
  | .pair a b, .pair u v => do
    return ⟨(),.pair (← go a u).property (← go b v).property⟩
  | x, y => do
    if let some ⟨v,h⟩ := openName W n x then
      return ⟨(),.heads h .refl (← go v y).property⟩
    let ⟨v,h⟩ ← openName W n y
    return ⟨(),.heads .refl h (← go x v).property⟩

/-- Compare eliminations before unfolding their common argument.
There is no recursive fallback inside the probe. Failure hands the
original pair of terms back to the ordinary head comparison. -/
private def spine (W : World) : Nat → Probe W
  | 0, _, _ => none
  | n+1, x, y => do
    if e : x = y then return ⟨(),e ▸ Conv.refl⟩
    if let some ⟨v,h⟩ := immediate (W := W) x then
      return ⟨(),.heads h .refl (← spine W n v y).property⟩
    if let some ⟨v,h⟩ := immediate (W := W) y then
      return ⟨(),.heads .refl h (← spine W n x v).property⟩
    matchSpine (spine W n) n x y

def convert (W : World) : Nat → Compare W
  | 0, _, _ => throw "conversion depth exceeded"
  | n+1, x, y => do
    if h : x = y then return ⟨(), h ▸ Conv.refl⟩
    match x,y with
    | .fst _,.fst _ | .snd _,.snd _ | .app ..,.app .. | .atp ..,.atp .. =>
      if let some h := spine W (n+1) x y then return h
    | _,_ => pure ()
    let ⟨a, hx⟩ ← head W (n+1) x
    let ⟨b, hy⟩ ← head W (n+1) y
    if h : a = b then return ⟨(), .heads hx hy (h ▸ Conv.refl)⟩
    let c ← compareHeads (convert W n) (n+1) a b
    return ⟨(), .heads hx hy c.property⟩

end Jihoo.Higher
