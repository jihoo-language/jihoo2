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

private def domains (Γ : Ctx) :
    List Term → Result { v : List Term × Level // Domains W Γ v.1 v.2 }
  | [] => .ok ⟨([],0),.nil⟩
  | a :: as => do
    let t ← p.form depth Γ a
    let rest ← domains Γ as
    return ⟨(t.term :: rest.val.1,t.level.join rest.val.2),.cons t.proof rest.property⟩

private def fitBranches (c : Constructor) (vs : List Term) (offset : Nat)
    (bs : List Term) (js : List Nat) : Result (Evidence (BranchesFit W c vs offset bs js)) :=
  allOf (P := fun a : Term × Nat => ∃ k b, js[c.branchStart+a.2]? = some (offset+k) ∧
      bs[k]? = some b ∧ Conv W (a.1.openSlots vs []) b) (fun a => do
    match e : js[c.branchStart+a.2]? with
    | some j =>
      if h : offset ≤ j then
        match l : bs[j-offset]? with
        | some b =>
          let dom ← context "recursive function domain" (convert W depth (a.1.openSlots vs []) b)
          return ⟨(),j-offset,b,by rw [Nat.add_sub_of_le h, e],l,dom.property⟩
        | none => throw "unknown recursive function"
      throw "expected a recursive function"
    | none => throw "missing recursive function") c.branches.zipIdx

private def boundary (Γ : Ctx) (ps : List Term) (n : Nat) (links : List (Nat × Nat))
    (bs : List Term) (prior : List Constructor) :
    Boundary → Result { b // End W Γ ps bs prior n links b }
  | .input j => do
    if h : j < n then return ⟨_,.input h⟩
    throw "unbound recursive input"
  | .link j a b r => do
    if n ≤ j then
      if e : links[j-n]? = some (a,b) then
        let ok ← coordinate Γ r
        return ⟨_,.link e ok.property⟩
    throw "invalid recursive path"
  | .branch j x => do
    if n+links.length ≤ j then
      match h : bs[j-(n+links.length)]? with
      | some a =>
        let v ← context "recursive function argument" (p.check Γ x a)
        return ⟨_,.branch h v.property⟩
      | none => throw "unbound recursive function"
    throw "invalid recursive function"
  | .letPoint a b => do
    let x ← boundary Γ ps n links bs prior a
    let y ← boundary Γ ps (n+1) (Boundary.shiftLinks links) bs prior b
    return ⟨_,.letPoint x.property y.property⟩
  | .node k xs js ds => do
    match h : prior[k]? with
    | none => throw "a boundary must use an earlier constructor"
    | some c =>
      let v ← checkArguments p.check Γ ps c.fields xs
      let dims ← checkCoords Γ c.arity ds
      if ok : c.Fits n links js then
        let app ← fitBranches (W := W) depth c (ps ++ v.val.items) (n+links.length) bs js
        return ⟨_,.node h v.property ok app.property dims.property.1 dims.property.2⟩
      throw "invalid recursive inputs in boundary"

private def ends (Γ : Ctx) (ps : List Term) (n : Nat) (links : List (Nat × Nat))
    (bs : List Term) (prior : List Constructor) :
    (raw : List (Boundary × Boundary)) → Result { es : List (Boundary × Boundary) //
      es.length = raw.length ∧ (∀ pair ∈ es,
        End W Γ ps bs prior n links pair.1 ∧ End W Γ ps bs prior n links pair.2) }
  | [] => .ok ⟨[],by simp⟩
  | (lo,hi) :: tail => do
    let l ← p.boundary depth Γ ps n links bs prior lo
    let h ← p.boundary depth Γ ps n links bs prior hi
    let bs ← ends Γ ps n links bs prior tail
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
    let inputs ← context s!"recursive domains of constructor {prior.length}" <|
      p.domains depth (Γ.bindAll xs.domains) c.branches
    let localCtx := (Γ.bindAll xs.domains).extend c.arity
    let ps := Term.vars Γ.vars.length xs.domains.length
    let valid ← if h : c.ValidLinks then pure (⟨(),h⟩ : Evidence c.ValidLinks)
      else throw "recursive path endpoints must be earlier recursive points"
    let bs ← context s!"boundary of constructor {prior.length}" <|
      p.ends depth localCtx ps c.points c.links inputs.val.1 prior c.faces
    let decl : Constructor := ⟨xs.domains,c.points,c.links,inputs.val.1,bs.val⟩
    let next ← constructors Γ (prior ++ [decl]) cs
    have len : bs.val.length = c.arity := bs.property.1
    return ⟨_,_,.cons (c := decl) xs.proof valid.property inputs.property (by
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
