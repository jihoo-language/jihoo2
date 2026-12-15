import Kernel.Higher.GlueOps
import Kernel.Higher.Signature

/-! Oriented computation rules. Both conversion and evaluation must
produce evidence of forward computation on their original inputs. -/
namespace Jihoo.Higher
namespace Term

def applyLine? : Term → Dim → Option Term
  | .line t, r => some (t.dinst r)
  | _, _ => none

/-- A Glue with exactly the two disjoint endpoint faces has no
wall extending through the transport dimension. Map to the base at
zero, transport in the base, then take the center of the destination
fiber. Even a nonconstant base and a reversed path work this way. -/
def cross (base e f x : Term) : Term :=
  .fst (.fst (.app (.snd (f.dinst Dim.one))
    (.coe base Dim.zero (.app (.fst (e.dinst Dim.zero)) x))))

def across? (a x : Term) : Option Term :=
  match a with
  | .glue b (.cons r (.pair _ e) (.cons s (.pair _ f) .nil)) =>
    if r = (Dim.var 0).rev ∧ s = Dim.var 0 then some (cross b e f x)
    else if r = Dim.var 0 ∧ s = (Dim.var 0).rev then some (cross b f e x)
    else none
  | _ => none

end Term

mutual
/-- Directed weak head reductions. In particular there is no general
rule deleting transport in a syntactically constant family. -/
inductive Red (W : World) : Term → Term → Prop where
  | refl {t : Term} : Red W t t
  | trans {u v w : Term} : Red W u v → Red W v w → Red W u w
  | delta {i d us} : W.defs[i]? = some d → Red W (.ref i us) (d.value.levels us)
  | ann {a x} : Red W (.ann a x) x
  | app {u v x} : Red W u v → Red W (.app u x) (.app v x)
  | beta {b x} : Red W (.app (.lam b) x) (b.inst x)
  | fst {u v} : Red W u v → Red W (.fst u) (.fst v)
  | snd {u v} : Red W u v → Red W (.snd u) (.snd v)
  | first {x y} : Red W (.fst (.pair x y)) x
  | second {x y} : Red W (.snd (.pair x y)) y
  | atp {u v r x y} : Red W u v → Red W (.atp u r x y) (.atp v r x y)
  | dbeta {b r x y} : Red W (.atp (.line b) r x y) (b.dinst r)
  | left {p x y} : Red W (.atp p Dim.zero x y) x
  | right {p x y} : Red W (.atp p Dim.one x y) y
  | full {a x} : Red W (.coe a Dim.one x) x
  | coe {a b r x} : Red W a b → Red W (.coe a r x) (.coe b r x)
  | constant {h r x} : Red W (.coe (.hit h) r x) x
  | universe {l r x} : Red W (.coe (.univ l) r x) x
  | closed {i r x} : Red W (.coe (.family i [] .nil) r x) x
  | moveData {d φ x y z} : Red W x y → Term.moveData? W d φ y = some z →
      Red W (.coe d φ x) z
  | coePi {a b r x} : Red W (.coe (.pi a b) r x) (Term.coePi a b r x)
  | coeSigma {a b r x} : Red W (.coe (.sigma a b) r x) (Term.coeSigma a b r x)
  | coePath {a x y r p} : Red W (.coe (.path a x y) r p) (Term.coePath a x y r p)
  | cross {a x y} : a.across? x = some y → Red W (.coe a Dim.zero x) y
  | liftFace {a ψ x y} : Term.liftFace? a ψ x = some y → Red W (.coe a ψ x) y
  | fill {a w x r} : Red W (.fill a w x r) (Term.fillAt a w x r)
  | shorten {a w x r} : Red W (.hfill a w x r) (.hfill a (Term.cut w x r) x .one)
  | cap {a w x} : Red W (.hfill a w x Dim.zero) x
  | wall {a w x r t y} : w.active? = some t → t.applyLine? r = some y →
      Red W (.hfill a w x r) y
  | discrete {i} {S : Shape} {p} {w : Term} {x r} : W.shapes[i]? = some S → (∀ c ∈ S, c.arity = 0) →
      Red W x (.cell i p) → (∀ t ∈ w.sides, Red W t (.cell i p)) →
      Red W (.hfill (.hit i) w x r) (.cell i p)
  | ordinary {i s us ps k c a x xs} {w : Term} {v r} : W.signatures[i]? = some s →
      (∀ u ∈ s.constructors, u.arity = 0) → s.constructors[k]? = some c →
      Red W x (.intro a k xs []) → FieldsOn W k w.sections v →
      Red W (.hfill (.family i us ps) w x r) (Term.fillFields c (.family i us ps) k v xs r)
  | hfill {a b w x r} : Red W a b → Red W (.hfill a w x r) (.hfill b w x r)
  | fillPi {a b w x r} : Red W (.hfill (.pi a b) w x r) (Term.fillPi b w x r)
  | fillSigma {a b w x r} : Red W (.hfill (.sigma a b) w x r) (Term.fillSigma a b w x r)
  | fillPath {a x y w p r} : Red W (.hfill (.path a x y) w p r) (Term.fillPath a x y w p r)
  | glue {a w t e} : w.active? = some (.pair t e) → Red W (.glue a w) t
  | pack {a w x t} : w.active? = some t → Red W (.pack a w x) t
  | unpack {a x y} : Red W x y → Red W (.unglue a x) (.unglue a y)
  | unglue {a b w x} : Red W (.unglue a (.pack b w x)) x
  | onFace {a x y} : Term.faceMap? a x = some y → Red W (.unglue a x) y
  | project {a x y} : Term.project? x = some y → Red W (.unglue a x) y
  | boundary {d k xs ds y} : Term.boundary? W d k xs ds = some y →
      Red W (.intro d k xs ds) y
  | ind {d m w x y} : Red W x y → Red W (.ind d m w x) (.ind d m w y)
  | recurse {d m w t k xs ds y} : Term.induction? W d m w k xs ds = some y →
      Red W (.ind d m w (.intro t k xs ds)) y
  | indFill {i s us ps m cases a w x} : W.signatures[i]? = some s →
      s.constructors.any (fun c => c.arity > 0) →
      Red W (.ind (.family i us ps) m cases (.hfill a w x Dim.one))
        (Term.indFill (.family i us ps) m cases w x)
  | cell {i S p q} : W.shapes[i]? = some S → Shape.Steps S p q → Red W (.cell i p) (.cell i q)
  | elim {i a w x y} : Red W x y → Red W (.elim i a w x) (.elim i a w y)
  | elimFill {i S a methods w x r} : W.shapes[i]? = some S → S.any (fun c => c.arity > 0) →
      Red W (.elim i a methods (.hfill (.hit i) w x r)) (Term.elimFill i a methods w x r)
  | method {i a w p b} : w.method? p = some b → Red W (.elim i a w (.cell i p)) b

/-- Project the fields only on the faces where a side is defined.
Using a constructor from just the cap would miss varying walls. -/
inductive FieldsOn (W : World) : Nat → List (Dim × Term) → Term → Prop where
  | nil {k} : FieldsOn W k [] .nil
  | empty {k t rest w} {r : Dim} : r.faces = [] → FieldsOn W k rest w →
      FieldsOn W k ((r,t) :: rest) (.cons r (.line .nil) w)
  | cons {k t d fs rest w r} : Red W t (.intro d k fs []) → FieldsOn W k rest w →
      FieldsOn W k ((r,t) :: rest) (.cons r (.line fs) w)
end

mutual
/-- Compare head reducts by the same constructor. A discarded
annotation or endpoint can never stand in for a proof of typing. -/
inductive Conv (W : World) : Term → Term → Prop where
  | refl {x : Term} : Conv W x x
  | level {l m : Level} : l.Same m → Conv W (.univ l) (.univ m)
  | heads {u v x y} : Red W u x → Red W v y → Conv W x y → Conv W u v
  | family {i us vs ps qs} : Level.Agree us vs → Conv W ps qs →
      Conv W (.family i us ps) (.family i vs qs)
  | intro {d t k xs ys rs} : Conv W d t → Conv W xs ys →
      Conv W (.intro d k xs rs) (.intro t k ys rs)
  | ind {d t a b w v x y} : Conv W d t → Conv W a b → Conv W w v → Conv W x y →
      Conv W (.ind d a w x) (.ind t b v y)
  | pi {a b c d} : Conv W a c → Conv W b d → Conv W (.pi a b) (.pi c d)
  | lam {a b} : Conv W a b → Conv W (.lam a) (.lam b)
  | app {f g x y} : Conv W f g → Conv W x y → Conv W (.app f x) (.app g y)
  | sigma {a b c d} : Conv W a c → Conv W b d → Conv W (.sigma a b) (.sigma c d)
  | pair {a b c d} : Conv W a c → Conv W b d → Conv W (.pair a b) (.pair c d)
  | fst {x y} : Conv W x y → Conv W (.fst x) (.fst y)
  | snd {x y} : Conv W x y → Conv W (.snd x) (.snd y)
  | path {a b x y u v} : Conv W a b → Conv W x u → Conv W y v →
      Conv W (.path a x y) (.path b u v)
  | line {a b} : Conv W a b → Conv W (.line a) (.line b)
  | atp {p q r x y u v} : Conv W p q → Conv W x u → Conv W y v →
      Conv W (.atp p r x y) (.atp q r u v)
  | coe {a b r x y} : Conv W a b → Conv W x y → Conv W (.coe a r x) (.coe b r y)
  | hfill {a b w t x y r} : Conv W a b → SameSystem W w t → Conv W x y →
      Conv W (.hfill a w x r) (.hfill b t y r)
  | glue {a b w t} : Conv W a b → SameSystem W w t → Conv W (.glue a w) (.glue b t)
  | pack {a b w t x y} : Conv W a b → SameSystem W w.refine t.refine → Conv W x y →
      Conv W (.pack a w x) (.pack b t y)
  | unglue {a b x y} : Conv W a b → Conv W x y → Conv W (.unglue a x) (.unglue b y)
  | elim {i a b w t x y} : Conv W a b → Conv W w t → Conv W x y →
      Conv W (.elim i a w x) (.elim i b t y)
  | cons {r x y w t} : Conv W x y → Conv W w t → Conv W (.cons r x w) (.cons r y t)
  | pairEtaL {a b t} : Conv W a (.fst t) → Conv W b (.snd t) → Conv W (.pair a b) t
  | pairEtaR {t a b} : Conv W (.fst t) a → Conv W (.snd t) b → Conv W t (.pair a b)
  | funEtaL {b t} : Conv W b (.app t.wk (.var 0)) → Conv W (.lam b) t
  | funEtaR {t b} : Conv W (.app t.wk (.var 0)) b → Conv W t (.lam b)
  | pathEtaL {b p t x y} : Contract W b (.atp p (Dim.var 0) x y) → Conv W p t.dwk → Conv W (.line b) t
  | pathEtaR {b p t x y} : Contract W b (.atp p (Dim.var 0) x y) → Conv W t.dwk p → Conv W t (.line b)

/-- To recognize path eta under other eta expansions, expose a
neutral application already present in the body. Keep its endpoints
and require exact weakening under every binder that is removed. -/
inductive Contract (W : World) : Term → Term → Prop where
  | head {b t} : Red W b t → Contract W b t
  | pair {b a c t} : Red W b (.pair a c) → Contract W a (.fst t) →
      Conv W c (.snd t) → Contract W b t
  | lam {b a t} : Red W b (.lam a) → Contract W a (.app t.wk (.var 0)) → Contract W b t
  | line {b a p x y} : Red W b (.line a) → Contract W a (.atp p.dwk (Dim.var 0) x y) →
      Contract W b p

/-- Compare sections on the whole of each intersection, including
any dimension bound by a wall. -/
inductive Agrees (W : World) : Dim → Term → Term → Prop where
  | nil {r u} : Agrees W r u .nil
  | cons {r : Dim} {u : Term} {s v t} : (∀ f ∈ (r.meet s).faces,
      Conv W (u.dsub (Face.subst f)) (v.dsub (Face.subst f))) →
      Agrees W r u t → Agrees W r u (.cons s v t)

/-- Every left arm agrees with every right arm on their intersection. -/
inductive Overlaps (W : World) : Term → Term → Prop where
  | nil {t} : Overlaps W .nil t
  | cons {r x w t} : Agrees W r x t → Overlaps W w t → Overlaps W (.cons r x w) t

/-- Systems must have the same interval extent. The presentation of
their partial elements may differ by refinement or permutation. -/
inductive SameSystem (W : World) : Term → Term → Prop where
  | refl {w} : SameSystem W w w
  | faces {w t : Term} : w.extent = t.extent → Overlaps W w t → SameSystem W w t
end

end Jihoo.Higher
