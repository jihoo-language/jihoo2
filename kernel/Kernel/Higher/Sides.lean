import Kernel.Higher.Compare
import Kernel.Higher.Rules

/-! Discharge the obligations on systems and eliminators. Arguments
are raw terms, results contain checked terms with their derivations.
No system is reduced to its active branch while being checked. -/
namespace Jihoo.Higher

def context {α : Type} (label : String) (x : Result α) : Result α :=
  x.mapError fun s => label ++ " / " ++ s

private def allOf {α : Type} {P : α → Prop}
    (test : (x : α) → Result (Evidence (P x))) :
    (xs : List α) → Result (Evidence (∀ x ∈ xs, P x))
  | [] => .ok ⟨(), by simp⟩
  | x :: xs => do
    let a ← test x
    let b ← allOf test xs
    return ⟨(), by
      intro t h
      rcases List.mem_cons.mp h with e | mem
      · exact e ▸ a.property
      · exact b.property t mem⟩

def coordinate (Γ : Ctx) (r : Dim) : Result (Evidence (r.width ≤ Γ.dims)) :=
  if h : r.width ≤ Γ.dims then .ok ⟨(),h⟩ else .error "unbound dimension"

def constant {W : World} (go : Compare W) (a : Term) (r : Dim) :
    Result (Evidence (ConstantOn W a r)) :=
  context "transport must be constant on its extent" <|
    allOf (fun f => go (a.dsub (Dim.up (Face.subst f)))
      ((a.dinst Dim.zero).dsub (Face.subst f)).dwk) r.faces

private def agree {W : World} (go : Compare W) (r : Dim) (x : Term) :
    (w : Term) → Result (Evidence (Agrees W r x w))
  | .nil => .ok ⟨(),.nil⟩
  | .cons s y w => do
    let a ← context "incompatible walls" <| allOf (P := fun f =>
        Conv W (x.dsub (Face.subst f)) (y.dsub (Face.subst f)))
      (fun f => go (x.dsub (Face.subst f)) (y.dsub (Face.subst f))) (r.meet s).faces
    return ⟨(), .cons a.property (← agree go r x w).property⟩
  | _ => throw "expected a system"

private def guardOf (f : Face) :=
  f.foldr (fun k r => (Dim.atom k).meet r) Dim.one

/-- Split disjunctions before checking their sections. If specializing
an enclosing face makes an arm impossible, the arm disappears. -/
def splitWalls (Γ : Ctx) : Term → Result Term
  | .nil => .ok .nil
  | .cons r x w => do
    let _ ← coordinate Γ r
    let tail ← splitWalls Γ w
    return r.faces.foldr (fun f t => .cons (guardOf f) x t) tail
  | _ => throw "expected a list of walls"

abbrev Check (W : World) :=
  (Γ : Ctx) → Term → (a : Term) → Result { t // Checks W Γ t a }

def checkTube {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (a x : Term) :
    Term → Result { w // Tube W Γ a x w }
  | .nil => .ok ⟨.nil,.nil⟩
  | .cons r (.line b) tail => do
    let hr ← coordinate Γ r
    match e : r.faces with
    | [f] =>
      let σ := Face.subst f
      let ⟨v, hv⟩ ← context "wall" <|
        check (Γ.restrict f).dim (b.dsub (Dim.up σ)) (a.dsub σ).dwk
      let bottom ← context "wall at zero disagrees with cap" <| go (v.dinst Dim.zero) (x.dsub σ)
      let ⟨w, hw⟩ ← checkTube check go Γ a x tail
      let h ← agree go r (.line v) w
      return ⟨_,.cons hr.property e hv bottom.property h.property hw⟩
    | _ => throw "expected one face per wall"
  | _ => throw "expected an interval binder on each wall"

def checkPatches {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (l : Level) (a : Term) :
    Term → Result { w // Patches W Γ l a w }
  | .nil => .ok ⟨.nil,.nil⟩
  | .cons r t tail => do
    let hr ← coordinate Γ r
    match e : r.faces with
    | [f] =>
      let σ := Face.subst f
      let ⟨.pair b v, hv⟩ ← context "Glue equivalence" <|
        check (Γ.restrict f) (t.dsub σ) (Term.patch l (a.dsub σ))
        | throw "expected a type and its equivalence"
      let ⟨w, hw⟩ ← checkPatches check go Γ l a tail
      let h ← agree go r (.pair b v) w
      return ⟨_,.cons hr.property e hv h.property hw⟩
    | _ => throw "expected one face per patch"
  | _ => throw "expected a Glue system"

def checkParts {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (x : Term) :
    (w : Term) → Term → Result { u // Parts W Γ x w u }
  | .nil, .nil => .ok ⟨.nil, .nil⟩
  | .cons r (.pair a e) tail, .cons s y rest => do
    unless r = s do throw "glue faces must match their patches in order"
    match h : r.faces with
    | [f] =>
      let σ := Face.subst f
      let ⟨v, hv⟩ ← check (Γ.restrict f) (y.dsub σ) (a.dsub σ)
      let eq ← context "glued value disagrees with base" <|
        go (.app (.fst (e.dsub σ)) v) (x.dsub σ)
      let ⟨t, ht⟩ ← checkParts check go Γ x tail rest
      let hvw ← agree go r v t
      return ⟨_,.cons h hv eq.property hvw.property ht⟩
    | _ => throw "expected one face per glue value"
  | _, _ => throw "glue needs one value per patch"

private def respects {W : World} (go : Compare W) (c : Cell) (prior b : Term) :
    Result (Evidence (Respects W c prior b)) :=
  let P := fun (w : Dim × Point) (f : Face) => ∃ t,
    (prior.raise 0 c.arity).method? (w.2.subst (Face.subst f)) = some t ∧
    Conv W (b.dsub (Face.subst f)) t
  allOf (P := fun w => ∀ f ∈ w.1.faces, P w f) (fun w => allOf (P := P w) (fun f => do
    let σ := Face.subst f
    match h : (prior.raise 0 c.arity).method? (w.2.subst σ) with
    | some t =>
      let e ← go (b.dsub σ) t
      return ⟨(), t,h,e.property⟩
    | none => throw "missing boundary method") w.1.faces) c.walls

def checkMethods {W : World} (check : Check W) (go : Compare W)
    (Γ : Ctx) (i : Nat) (a : Term) :
    (S : Shape) → (prior : Term) → (k : Nat) → Term → Result { w // Methods W Γ i a S prior k w }
  | [], prior, _, .nil => .ok ⟨prior,.nil⟩
  | c :: cs, prior, k, .cons _ t tail => do
    let some b := t.body? c.arity | throw s!"method {k} has too few dimension binders"
    let expected := (a.raise 0 c.arity).inst (.cell i (c.generic k))
    let ⟨v,hv⟩ ← context s!"method {k}" <| check (Γ.extend c.arity) b expected
    let eq ← context s!"boundary of method {k}" <| respects go c prior v
    let ⟨_,ht⟩ ← checkMethods check go Γ i a cs (prior.snoc (Term.bindDims c.arity v)) (k+1) tail
    return ⟨_, .cons hv eq.property ht⟩
  | _, _, _, _ => throw "expected one method per constructor"

end Jihoo.Higher
