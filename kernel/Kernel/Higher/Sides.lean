import Kernel.Higher.Compare
import Kernel.Higher.Rules

/-! Discharge the obligations on systems and eliminators. Arguments
are raw terms, results contain checked terms with their derivations.
No system is reduced to its active branch while being checked. -/
namespace Jihoo.Higher

def coordinate (Γ : Ctx) (r : Dim) : Result (Evidence (r.width ≤ Γ.dims)) :=
  if h : r.width ≤ Γ.dims then .ok ⟨(),h⟩ else .error "unbound dimension"

def constant {W : World} (go : Compare W) (a : Term) (r : Dim) :
    Result (Evidence (ConstantOn W a r)) :=
  context "transport must be constant on its extent" <|
    allOf (fun f => go (a.dsub (Dim.up (Face.subst f)))
      ((a.dinst Dim.zero).dsub (Face.subst f)).dwk) r.faces

private def scopedGuards (Γ : Ctx) : Term → Result Unit
  | .nil => pure ()
  | .cons r _ w => do
    let _ ← coordinate Γ r
    scopedGuards Γ w
  | _ => throw "expected a list of walls"

def splitWalls (Γ : Ctx) (w : Term) : Result Term := do
  scopedGuards Γ w
  return w.expand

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

private def checkValues {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (x w : Term) :
    Term → Result { u // Parts W Γ x w u }
  | .nil => .ok ⟨.nil, .nil⟩
  | .cons r y rest => do
    let hr ← coordinate Γ r
    match h : r.faces with
    | [f] =>
      let σ := Face.subst f
      match e : (w.dsub σ).active? with
      | some p =>
        let ⟨v, hv⟩ ← check (Γ.restrict f) (y.dsub σ) p.sideType
        let eq ← context "glued value disagrees with base" <| go (p.toBase v) (x.dsub σ)
        let ⟨t, ht⟩ ← checkValues check go Γ x w rest
        let hvw ← agree go r v t
        return ⟨_,.cons hr.property h e hv eq.property hvw.property ht⟩
      | none => throw "glue faces extend beyond their patches"
    | _ => throw "expected one face per glue value"
  | _ => throw "expected a system of values"

def checkParts {W : World} (check : Check W) (go : Compare W) (Γ : Ctx) (x w raw : Term) :
    Result { u // w.refine.extent = u.extent ∧ Parts W Γ x w u } := do
  scopedGuards Γ raw
  let ⟨u,h⟩ ← checkValues check go Γ x w raw.refine
  if e : w.refine.extent = u.extent then return ⟨u,e,h⟩
  throw "glue faces do not cover their patches"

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
