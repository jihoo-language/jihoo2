import Kernel.Higher.KanOps

/-! Cubical inductive signatures with dependent ordinary fields and
a strictly positive suffix of recursive inputs. The latter have no
type expression in which a negative occurrence could be hidden. -/
namespace Jihoo.Higher
namespace Term

def args (xs : List Term) := xs.foldr (cons Dim.one) .nil

def items : Term → List Term
  | .cons _ v w => v :: items w
  | _ => []

def vars (n : Nat) (offset := 0) : List Term :=
  (List.range n).reverse.map (fun k => var (k+offset))

def coords (n : Nat) := (List.range n).reverse.map Dim.var

/-- Simultaneously instantiate the innermost slots. Methods can also
refer to an outer context, which remains in scope. The lists are in
application order. Replacements are in the target context. -/
def openSlots (body : Term) (xs : List Term) (ds : List Dim) : Term :=
  let vs := xs.reverse
  let rs := ds.reverse
  visit id (fun n m i =>
    if i < n then var i else
    match vs[i-n]? with
    | some x => x.raise n m
    | none => var (i - vs.length))
    (fun m => if rs.isEmpty then id else Dim.subst fun i =>
      if i < m then Dim.var i else
      match rs[i-m]? with
      | some r => r.subst (fun k => Dim.var (k+m))
      | none => Dim.var (i - rs.length)) 0 0 body

def specialize (t : Term) (us : List Level) (xs : List Term) (ds : List Dim := []) :=
  (t.levels us).openSlots xs ds

def lambdas (n : Nat) (t : Term) := n.repeat Term.lam t

def strip? : Nat → Term → Option Term
  | 0,t => some t
  | n+1, .lam t => strip? n t
  | _,_ => none

def runMethod? (w : Term) (k : Nat) (vs : List Term) (ds : List Dim) : Option Term := do
  let f ← w.get? k
  let u ← f.strip? vs.length
  let t ← u.body? ds.length
  return t.openSlots vs ds

def params : Term → List Term
  | .family _ _ ps => ps.items
  | _ => []

def universes : Term → List Level
  | .family _ us _ => us
  | _ => []

/-- At the j-th binder from the inside, remove just that dimension.
The trailing coordinates become arguments of the boundary path. -/
def closeFace (t : Term) (j : Nat) (r : Dim) : Term :=
  bindDims j (t.dsub fun k =>
    if k < j then Dim.var k else if k == j then r else Dim.var (k-1))

def cube (body : Term) (ends : List (Term × Term)) : Term :=
  ends.reverse.zipIdx.foldl (fun a ((lo,hi),j) =>
    path a (lo.closeFace j .zero) (hi.closeFace j .one)) body

def telescope (domains : List Term) (body : Term) : Term := domains.foldr pi body

end Term

namespace Boundary

def select (xs : List Term) (js : List Nat) := js.map (fun k => xs.getD k .nil)

def payload (d : Term) (xs : List Term) (ds : List Dim) (fs : Term) :=
  (fs.specialize d.universes (d.params ++ xs) ds).items

private def along (rs : List Term) (ds : List Dim) (k a b : Nat) (r : Dim) : Term :=
  .atp (rs.getD k .nil) (r.subst (Point.env ⟨0,ds⟩)) (rs.getD a .nil) (rs.getD b .nil)

def value (d : Term) (xs recs : List Term) (ds : List Dim) : Boundary → Term
  | .input j => recs.getD j .nil
  | .link k a b r => along recs ds k a b r
  | .branch k u =>
    .app (recs.getD k .nil) (u.specialize d.universes (d.params ++ xs) ds)
  | .node tag fs js rs =>
    let p := Point.subst (Point.env ⟨0,ds⟩) ⟨tag,rs⟩
    .intro d tag (.args (payload d xs ds fs ++ select recs js)) p.args
  | .letPoint a b =>
    let v := value d xs recs ds a
    value d xs (v :: recs) ds b

/-- Compute a boundary in the motive. Recursive inputs become their
induction hypotheses. Earlier constructors invoke earlier methods. -/
def image? (d w : Term) (xs recs ih : List Term) (ds : List Dim) : Boundary → Option Term
  | .input j => ih[j]?
  | .link k a b r => some (along ih ds k a b r)
  | .branch k u => do
    return .app (← ih[k]?) (u.specialize d.universes (d.params ++ xs) ds)
  | .node tag fs js rs =>
    let p := Point.subst (Point.env ⟨0,ds⟩) ⟨tag,rs⟩
    w.runMethod? tag (payload d xs ds fs ++ select recs js ++ select ih js) p.args
  | .letPoint a b => do
    let v := value d xs recs ds a
    let h ← image? d w xs recs ih ds a
    image? d w xs (v :: recs) (h :: ih) ds b

/-- A fresh point is inserted before all the old recursive inputs. -/
def shiftLinks (links : List (Nat × Nat)) := links.map fun (x,y) => (x+1,y+1)

end Boundary

namespace Constructor

def arity (c : Constructor) := c.faces.length

def walls (c : Constructor) : List (Dim × Boundary) :=
  c.faces.zipIdx.flatMap fun ((lo,hi),k) =>
    let r := Dim.var (c.arity - 1 - k)
    [(r.rev,lo),(r,hi)]

def branchStart (c : Constructor) := c.points + c.links.length
def recursive (c : Constructor) := c.branchStart + c.branches.length
def count (c : Constructor) := c.fields.length + c.recursive

def ValidLinks (c : Constructor) :=
  ∀ edge ∈ c.links, edge.1 < c.points ∧ edge.2 < c.points

instance (c : Constructor) : Decidable c.ValidLinks := by unfold ValidLinks; infer_instance

/-- An earlier constructor can take recursive paths only between the
same selected inputs, in the same orientation. -/
def Fits (c : Constructor) (points : Nat) (links : List (Nat × Nat)) (js : List Nat) :=
  js.length = c.recursive ∧ (∀ j ∈ js.take c.points, j < points) ∧
    ∀ edge ∈ c.links.zipIdx,
      let k := js.getD (c.points + edge.2) 0
      points ≤ k ∧ links[k-points]? = some (js.getD edge.1.1 0, js.getD edge.1.2 0)

instance (c : Constructor) (n : Nat) (ls : List (Nat × Nat)) (js : List Nat) :
    Decidable (c.Fits n ls js) := by unfold Fits; infer_instance

/-- Branch domains can depend on parameters and all ordinary fields.
Skip recursive fields and earlier induction hypotheses in this context. -/
private def domainAt (c : Constructor) (d a : Term) (n : Nat) :=
  let fs := Term.vars c.fields.length (n-c.fields.length)
  a.specialize d.universes ((d.raise n 0).params ++ fs)

def domains (c : Constructor) (d : Term) : List Term :=
  let fs := c.fields.zipIdx.map fun (a,n) =>
    a.specialize d.universes ((d.raise n 0).params ++ Term.vars n)
  let recs := (List.range c.points).map (fun j => d.raise (c.fields.length+j) 0)
  let lines := c.links.zipIdx.map fun ((a,b),j) =>
    let n := c.points+j
    Term.eq (d.raise (c.fields.length+n) 0) (.var (n-1-a)) (.var (n-1-b))
  let children := c.branches.zipIdx.map fun (a,j) =>
    let n := c.fields.length+c.branchStart+j
    Term.arrow (c.domainAt d a n) (d.raise n 0)
  fs ++ recs ++ lines ++ children

private def applyMotive (m : Term) (n k : Nat) (x : Term) : Term :=
  match (Term.lam m).raise n k with
  | .lam body => body.inst x
  | t => .app t x

def methodDomains (c : Constructor) (d m : Term) : List Term :=
  let points := (List.range c.points).map fun j =>
    applyMotive m (c.count+j) 0 (.var (c.recursive-1))
  let lines := c.links.zipIdx.map fun ((a,b),j) =>
    let n := c.points+j
    let atI := Term.atp (.var (c.recursive-1)) (.var 0)
      (.var (c.recursive+n-1-a)) (.var (c.recursive+n-1-b))
    Term.path (applyMotive m (c.count+n) 1 atI) (.var (n-1-a)) (.var (n-1-b))
  let children := c.branches.zipIdx.map fun (a,j) =>
    let n := c.count+c.branchStart+j
    let value := Term.app (.var c.recursive) (.var 0)
    Term.pi (c.domainAt d a n) (applyMotive m (n+1) 0 value)
  c.domains d ++ points ++ lines ++ children

/-- The dependent method is a telescope followed by a cube. All
faces are the corresponding earlier methods, with recursive calls
on inputs replaced by the supplied hypotheses. -/
def methodType? (c : Constructor) (d m w : Term) (k : Nat) : Option Term := do
  let n := c.count + c.recursive
  let lift := fun t => Term.raise n c.arity t
  let inputs := Term.vars c.count c.recursive
  let ih := Term.vars c.recursive
  let ds := Term.coords c.arity
  let run := Boundary.image? (lift d) (lift w) (inputs.take c.fields.length)
    (inputs.drop c.fields.length) ih ds
  let ends ← c.faces.mapM fun (lo,hi) => do return (← run lo, ← run hi)
  let pt := Term.intro (lift d) k (.args inputs) ds
  let target := applyMotive m n c.arity pt
  return .telescope (c.methodDomains d m) (.cube target ends)

def value (c : Constructor) (d fs : Term) (rs : List Dim) (b : Boundary) :=
  b.value d (fs.items.take c.fields.length) (fs.items.drop c.fields.length) rs

def linkAt (c : Constructor) (xs : Term) (j a b : Nat) : Term :=
  let recs := xs.items.drop c.fields.length
  .atp (recs.getD (c.points+j) .nil).dwk (.var 0)
    (recs.getD a .nil).dwk (recs.getD b .nil).dwk

def branchAt (c : Constructor) (xs : Term) (j : Nat) : Term :=
  let recs := xs.items.drop c.fields.length
  .app (recs.getD (c.branchStart+j) .nil).wk (.var 0)

def atFace? (c : Constructor) (d fs : Term) (rs : List Dim) : Option Term := do
  let σ := Point.env ⟨0,rs⟩
  let (_,b) ← c.walls.find? (fun (r,_) => decide (r.subst σ = Dim.one))
  return c.value d fs rs b

end Constructor

namespace Term

def constructor? (W : World) (d : Term) (k : Nat) : Option Constructor := do
  let .family i _ _ := d | none
  let sig ← W.signatures[i]?
  sig.constructors[k]?

def boundary? (W : World) (d : Term) (k : Nat) (xs : Term) (rs : List Dim) : Option Term := do
  let c ← constructor? W d k
  c.atFace? d xs rs

def induction? (W : World) (d m w : Term) (k : Nat) (xs : Term) (ds : List Dim) :
    Option Term := do
  let c ← constructor? W d k
  let recs := xs.items.drop c.fields.length
  let points := (recs.take c.points).map (ind d m w)
  let edges := c.links.zipIdx.map fun ((a,b),j) =>
    line (.ind d.dwk m.dwk w.dwk (c.linkAt xs j a b))
  let children := (List.range c.branches.length).map fun j =>
    let motive := ((Term.lam m).wk.strip? 1).getD .nil
    lam (.ind d.wk motive w.wk (c.branchAt xs j))
  w.runMethod? k (xs.items ++ points ++ edges ++ children) ds

/-- Transport a field telescope from left to right. Later fields are
transported over the paths followed by all previous fields. -/
private def fieldPaths (c : Constructor) (d : Term) (φ : Dim) (xs : Term) : Term :=
  args (((c.domains d).zip xs.items).foldl (fun paths (a,x) =>
    paths ++ [toPoint (a.openSlots paths []) φ x]) [])

/-- A path constructor needs a correction on every boundary. At the
cap, the fields have completed their journey. The path on a side
runs back along their fillers and transports the corresponding
boundary over the remaining part of the family. -/
private def moveIntro (c : Constructor) (d : Term) (φ : Dim) (x : Term)
    (k : Nat) (xs : Term) (ds : List Dim) : Term :=
  let paths := fieldPaths c d φ xs
  let target := d.dinst .one
  let cap := intro target k (paths.dinst .one) ds
  if c.faces.isEmpty then cap else
    let σ := Point.env ⟨0,ds⟩
    let i := Dim.var 0
    let segmentD := segment d ((Dim.var 1).join i)
    let fixed := if φ = .zero then nil else cons φ (.line x.dwk) .nil
    let w := c.walls.foldr (fun (r,b) rest =>
      let face := c.value d paths (ds.map Dim.wk) b
      let move := coe segmentD (φ.wk.join i) face
      cons (r.subst σ) (.line (move.dsub (Dim.cons i.rev Dim.shift))) rest) fixed
    .hfill target w cap .one

def moveData? (W : World) (d : Term) (φ : Dim) (x : Term) : Option Term := do
  let .family h _ _ := d | none
  let s ← W.signatures[h]?
  match x with
  | .intro _ k xs ds =>
    let c ← s.constructors[k]?
    return moveIntro c d φ x k xs ds
  | .hfill _ w u r =>
    guard (r == Dim.one && s.constructors.any (fun c => c.arity > 0))
    let sides := w.mapWalls (fun t => coe (d.dsub (Dim.up Dim.shift)) φ.wk t)
    return .hfill (d.dinst .one) sides (.coe d φ u) .one
  | _ => none

/-- When every wall and the cap expose the same point constructor,
compose its field telescope. A later field lives over the *fillers*
of the preceding fields, not just over their endpoints. -/
def fillFields (c : Constructor) (d : Term) (k : Nat) (w xs : Term) (r : Dim) : Term := Id.run do
  let mut paths := []
  let mut result := []
  for (a,j) in (c.domains d).zipIdx do
    let family := a.dwk.openSlots paths []
    let ws := w.mapWalls (fun args => (args.get? j).getD .nil)
    let x := (xs.get? j).getD .nil
    let p := fill (family.dsub (Dim.up Dim.shift)) ws.dwk x.dwk (.var 0)
    paths := paths ++ [p]
    result := fill family ws x r :: result
  return .intro d k (.args result.reverse) []

def indFill (d m cases w x : Term) : Term :=
  let path := hfill d.dwk w.dwk x.dwk (.var 0)
  let side := w.mapWalls (fun u => .ind d.dwk m.dwk cases.dwk u)
  comp (m.dwk.inst path) side (.ind d m cases x)

end Term
def Constructor.branchBody? (c : Constructor) (t : Term) : Option Term := do
  let u ← t.strip? (c.count + c.recursive)
  u.body? c.arity

def Signature.generic (s : Signature) (i n : Nat) : Term :=
  .family i ((List.range s.numLevels).map Level.param) (.args (Term.vars s.params.length n))

def Ctx.bindAll (Γ : Ctx) (as : List Term) := as.foldl bind Γ

def World.extend (W : World) (s : Signature) : World :=
  {W with signatures := W.signatures.push s}

end Jihoo.Higher
