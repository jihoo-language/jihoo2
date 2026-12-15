import Kernel.Higher.Compare
import Kernel.Higher.Rules

/-! Discharge the obligations on systems and eliminators. Arguments
are raw terms, results contain checked terms with their derivations.
No system is reduced to its active branch while being checked. -/
namespace Jihoo.Higher

def context {α : Type} (label : String) (x : Result α) : Result α :=
  x.mapError fun s => label ++ " / " ++ s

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

private def scopedGuards (Γ : Ctx) : Term → Result Unit
  | .nil => pure ()
  | .cons r _ w => do
    let _ ← coordinate Γ r
    scopedGuards Γ w
  | _ => throw "expected a list of walls"

def splitWalls (Γ : Ctx) (w : Term) (values := false) : Result Term := do
  scopedGuards Γ w
  return if values then w.refine else w.expand

abbrev Check (W : World) :=
  (Γ : Ctx) → Term → (a : Term) → Result { t // Checks W Γ t a }

def checkTube {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (a x : Term) :
    Term → Result { w // Tube W Γ a x w }
  | .nil => .ok ⟨.nil,.nil⟩
  | .cons r (.line b) tail => do
    let hr ← coordinate Γ r
    match e : r.faces with
    | [] =>
      let rest ← checkTube check go Γ a x tail
      return ⟨_,.empty hr.property e rest.property⟩
    | [f] =>
      let σ := Face.subst f
      let ⟨v, hv⟩ ← context "wall" <|
        check (Γ.restrict f).dim (b.dsub (Dim.up σ)) (a.dsub (Dim.up σ))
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
    | [] =>
      let rest ← checkPatches check go Γ l a tail
      return ⟨_,.empty hr.property e rest.property⟩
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
  | .cons r p tail, .cons s y rest => do
    unless r = s do throw "glue faces must match their patches in order"
    match h : r.faces with
    | [f] =>
      let σ := Face.subst f
      let ⟨v, hv⟩ ← check (Γ.restrict f) (y.dsub σ) (p.dsub σ).sideType
      let eq ← context "glued value disagrees with base" <|
        go ((p.dsub σ).toBase v) (x.dsub σ)
      let ⟨t, ht⟩ ← checkParts check go Γ x tail rest
      let hvw ← agree go r v t
      return ⟨_,.cons h hv eq.property hvw.property ht⟩
    | _ => throw "expected one face per glue value"
  | _, _ => throw "glue needs one value per patch"

def checkArguments {W : World} (check : Check W) (Γ : Ctx) :
    (vs as : List Term) → Term → Result { xs // Arguments W Γ vs as xs }
  | _, [], .nil => .ok ⟨.nil,.nil⟩
  | vs, a :: as, .cons _ x xs => do
    let v ← context s!"argument {vs.length}" (check Γ x (a.openSlots vs []))
    let rest ← checkArguments check Γ (vs ++ [v.val]) as xs
    return ⟨_, .cons v.property rest.property⟩
  | _,_,_ => throw "wrong number of arguments"

def checkCoords (Γ : Ctx) (n : Nat) (ds : List Dim) :
    Result (Evidence (ds.length = n ∧ ∀ r ∈ ds, r.width ≤ Γ.dims)) := do
  if h : ds.length = n then
    let ok ← allOf (P := fun r : Dim => r.width ≤ Γ.dims) (coordinate Γ) ds
    return ⟨(), h,ok.property⟩
  throw "wrong number of dimensions"

def checkBranches {W : World} (check : Check W) (Γ : Ctx) (d m : Term) :
    (cs : List Constructor) → (prior : Term) → (k : Nat) → Term →
    Result { w // Branches W Γ d m cs prior k w }
  | [],prior,_,.nil => .ok ⟨prior,.nil⟩
  | c :: cs,prior,k,.cons _ b rest => do
    match h : c.methodType? d m prior k with
    | none => throw "missing boundary method"
    | some a =>
      let v ← context s!"method {k}" (check Γ b a)
      match e : c.branchBody? v.val with
      | none => throw "expected explicit field and dimension binders"
      | some _ =>
        let next ← checkBranches check Γ d m cs (prior.snoc v.val) (k+1) rest
        return ⟨_, .cons h v.property e next.property⟩
  | _,_,_,_ => throw "expected one method per constructor"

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
