import Kernel.Higher.Check

/-! Validate parameterized higher inductive declarations before
registering a type or making any of its methods available. -/
namespace Jihoo.Higher
namespace Pass
variable {W : World} (p : Pass W) (depth : Nat)

structure Fields (W : World) (Γ : Ctx) where
  domains : List Term
  level : Level
  proof : Telescope W Γ domains level

def fields : (Γ : Ctx) → List Term → Result (Fields W Γ)
  | _,[] => .ok ⟨_,_,.nil⟩
  | Γ,a :: as => do
    let t ← p.form depth Γ a
    let ts ← fields (Γ.bind t.term) as
    return ⟨_,_,.cons t.proof ts.proof⟩

private def boundary (Γ : Ctx) (ps : List Term) (n : Nat) (prior : List Constructor) :
    Boundary → Result { b // End W Γ ps n prior b }
  | .input j => do
    if h : j < n then return ⟨_,.input h⟩
    throw "unbound recursive input"
  | .node k xs js ds => do
    match h : prior[k]? with
    | none => throw "a boundary must use an earlier constructor"
    | some c =>
      let v ← checkArguments p.check Γ ps c.fields xs
      let dims ← checkCoords Γ c.arity ds
      if count : js.length = c.recursive then
        if ok : ∀ j ∈ js, j < n then
          return ⟨_,.node h v.property count ok dims.property.1 dims.property.2⟩
      throw "invalid recursive inputs in boundary"

private def ends (Γ : Ctx) (ps : List Term) (n : Nat) (prior : List Constructor) :
    (raw : List (Boundary × Boundary)) → Result { bs : List (Boundary × Boundary) //
      bs.length = raw.length ∧ (∀ pair ∈ bs, End W Γ ps n prior pair.1 ∧ End W Γ ps n prior pair.2) }
  | [] => .ok ⟨[],by simp⟩
  | (lo,hi) :: tail => do
    let l ← p.boundary Γ ps n prior lo
    let h ← p.boundary Γ ps n prior hi
    let bs ← ends Γ ps n prior tail
    return ⟨(l.val,h.val) :: bs.val,by simp [bs.property.1],by
      intro pair mem
      rcases List.mem_cons.mp mem with eq | later
      · subst pair
        exact ⟨l.property,h.property⟩
      · exact bs.property.2 pair later⟩

structure Cells (W : World) (Γ : Ctx) (prior : List Constructor) where
  data : List Constructor
  level : Level
  proof : Constructors W Γ prior data level

def constructors (Γ : Ctx) : (prior : List Constructor) → List Constructor →
    Result (Cells W Γ prior)
  | _,[] => .ok ⟨_,_,.nil⟩
  | prior,c :: cs => do
    let xs ← context s!"fields of constructor {prior.length}" (p.fields depth Γ c.fields)
    let localCtx := (Γ.bindAll xs.domains).extend c.arity
    let ps := Term.vars Γ.vars.length xs.domains.length
    let bs ← context s!"boundary of constructor {prior.length}" <|
      p.ends localCtx ps c.recursive prior c.faces
    let decl : Constructor := ⟨xs.domains,c.recursive,bs.val⟩
    let next ← constructors Γ (prior ++ [decl]) cs
    have len : bs.val.length = c.arity := bs.property.1
    return ⟨_,_,.cons (c := decl) xs.proof (by
      change ∀ pair ∈ bs.val, _
      simp only [decl,Constructor.arity, len]
      exact bs.property.2) next.proof⟩

end Pass

private def coherent (W : World) (s : Signature) (depth : Nat) :
    Result (Evidence (s.Coherent W)) :=
  let read := fun (c : Constructor) (b : Boundary) (f : Face) =>
    (c.value (s.generic W.signatures.size c.count) (.args (Term.vars c.count))
      (Term.coords c.arity) b).dsub (Face.subst f)
  let ok := fun c (a b : Dim × Boundary) f => Conv (W.extend s) (read c a.2 f) (read c b.2 f)
  let meet := fun c (a b : Dim × Boundary) => ∀ f ∈ (a.1.meet b.1).faces, ok c a b f
  let face := fun (c : Constructor) a => ∀ b ∈ c.walls, meet c a b
  allOf (P := fun c : Constructor => ∀ a ∈ c.walls, face c a) (fun c =>
    allOf (P := face c) (fun a =>
      allOf (P := meet c a) (fun b =>
        allOf (P := ok c a b) (fun f =>
          convert (W.extend s) depth (read c a.2 f) (read c b.2 f))
          (a.1.meet b.1).faces) c.walls) c.walls) s.constructors

def Theory.signature (T : Theory) (numLevels : Nat) (params : List Term)
    (cs : List Constructor) (budget : Budget := {}) : Result Theory := do
  let p := T.pass budget
  let ps ← context "parameters" (p.fields budget.depth {} params)
  let decls ← p.constructors budget.depth (({} : Ctx).bindAll ps.domains) [] cs
  let s : Signature := ⟨numLevels,ps.domains,decls.data,decls.level⟩
  let h ← context "incompatible constructor boundaries" (coherent T.val s budget.depth)
  return ⟨_,.signature T.property ps.proof decls.proof h.property⟩

end Jihoo.Higher
