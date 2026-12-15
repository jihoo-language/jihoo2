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
  | .cell i p => s!"constructor {i}.{p.tag}"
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
    let ⟨.atp p r _ _,e⟩ ← head W depth b | throw "expected a path application for eta"
    if h : r = Dim.var 0 then proved (.pathEtaL (h ▸ e) (← go p t.dwk).property)
    else throw "path eta needs the bound dimension"
  | t, .line b => do
    let ⟨.atp p r _ _,e⟩ ← head W depth b | throw "expected a path application for eta"
    if h : r = Dim.var 0 then proved (.pathEtaR (h ▸ e) (← go t.dwk p).property)
    else throw "path eta needs the bound dimension"
  | x, y => throw s!"cannot convert {x.kind} to {y.kind}"

def convert (W : World) : Nat → Compare W
  | 0, _, _ => throw "conversion depth exceeded"
  | n+1, x, y => do
    if h : x = y then return ⟨(), h ▸ Conv.refl⟩
    let ⟨a, hx⟩ ← head W (n+1) x
    let ⟨b, hy⟩ ← head W (n+1) y
    if h : a = b then return ⟨(), .heads hx hy (h ▸ Conv.refl)⟩
    let c ← compareHeads (convert W n) (n+1) a b
    return ⟨(), .heads hx hy c.property⟩

end Jihoo.Higher
