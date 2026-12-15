import Driver.Higher.Run

/-! Translate a successful session to one self-contained Cubical Agda
module. Derive identifiers from indices, never splice source text.
The replay uses only builtins and runs with --safe. -/
namespace Jihoo.Driver.Cubical.Agda
open Jihoo.Higher

private def header := r#"{-# OPTIONS --cubical --safe #-}
module Replay where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Sub using (inS)
open import Agda.Builtin.Cubical.HCompU using (module Helpers; prim^glueU; prim^unglueU)
open import Agda.Builtin.Cubical.Glue using
  (primGlue; prim^glue; prim^unglue; _≃_; equiv-proof)

asType : ∀ {l} → (A : Set l) → A → A
asType A x = x

-- Jihoo stores the contraction function directly. Agda wants a record.
asEquiv : ∀ {l} (A B : Set l) →
  Σ (A → B) (λ f → (y : B) → Helpers.isContr (Helpers.fiber f y)) → A ≃ B
fst (asEquiv A B e) = fst e
equiv-proof (snd (asEquiv A B e)) = snd e

-- Our patches and base have the same universe even on a partial face.
glueType : ∀ {l} (A : Set l) {φ : I} (T : Partial φ (Set l)) →
  PartialP φ (λ o → T o ≃ A) → Set l
glueType {l} A {φ} = primGlue {l} {l} A {φ}

project : ∀ {l} {A : Set l} {φ : I} {T : Partial φ (Set l)}
  {e : PartialP φ (λ o → T o ≃ A)} → glueType A T e → A
project {l} {A} {φ} {T} {e} = prim^unglue {l} {l} {A} {φ} {T} {e}
"#

private def call (f : String) (args : List String) : String :=
  if args.isEmpty then f else "(" ++ String.intercalate " " (f :: args) ++ ")"

private def lambda (x b : String) := "(λ " ++ x ++ " → " ++ b ++ ")"
private def arg (x a : String) := "(" ++ x ++ " : " ++ a ++ ")"
private def hidden (x a : String) := "{" ++ x ++ " = " ++ a ++ "}"
private def slot (base : String) (i : Nat) := base ++ toString i
private def ctor (i k : Nat) := slot "c" i ++ slot "x" k
private def introName (i k : Nat) := slot "d" i ++ slot "x" k
private def join (op unit : String) : List String → String
  | [] => unit
  | [x] => x
  | x :: xs => call op [x,join op unit xs]

private def liftLevel (a : String) (n : Nat) :=
  String.join (List.replicate n "(lsuc ") ++ a ++ String.join (List.replicate n ")")

private def lvl (l : Level) :=
  let xs := l.vars.map fun (i,k) => liftLevel (slot "u" i) k
  let terms := if l.floor == 0 then xs else liftLevel "lzero" l.floor :: xs
  if terms.isEmpty then "lzero" else "(" ++ String.intercalate " ⊔ " terms ++ ")"

private structure Binders where
  vars : Nat := 0
  dims : Nat := 0

private def Binders.var (b : Binders) := slot "x" b.vars
private def Binders.dim (b : Binders) := slot "r" b.dims
private def Binders.bind (b : Binders) : Binders := { b with vars := b.vars + 1 }
private def Binders.next (b : Binders) : Binders := { b with dims := b.dims + 1 }
private def Binders.coord (b : Binders) (i : Nat) := slot "r" (b.dims - 1 - i)

/-- Use all interval clauses, including those that cannot be one.
Discarding the latter would incorrectly reduce i ∧ ~i to zero. -/
private def dim (b : Binders) (r : Dim) :=
  join "primIMax" "i0" (r.clauses.map fun f =>
    join "primIMin" "i1" (f.map fun k =>
      let d := b.coord k.index
      if k.negative then call "primINeg" [d] else d))

private def point (b : Binders) (p : Point) (name : Nat → String) :=
  call (name p.tag) (p.args.map (dim b))

private def system : Term → Higher.Result (List (Dim × Term))
  | .nil => pure []
  | .cons r u w => return (r,u) :: (← system w)
  | _ => throw "expected a checked system"

private def domain (b : Binders) (w : List (Dim × Term)) :=
  join "primIMax" "i0" (w.map fun (r,_) => dim b r)

/-- A pattern lambda has exactly the extent of its inhabited cases.
Restore inconsistent clauses with an empty second partial element.
A glue value gets its full extent from its expected type. -/
private def arms (b : Binders) (w : List (Dim × Term)) (print : Term → Higher.Result String)
    (extra : Dim := .zero) :
    Higher.Result String := do
  let mut items := []
  for (r, u) in w do
    for f in r.faces do
      let v ← print u
      if f.isEmpty then return lambda "_" v
      let eqs := f.map fun k =>
        b.coord k.index ++ if k.negative then " = i0" else " = i1"
      items := ("(" ++ String.intercalate ") (" eqs ++ ") → " ++ v) :: items
  if items.isEmpty then return "(λ ())"
  let branches := "(λ { " ++ String.intercalate " ; " items.reverse ++ " })"
  let full := w.foldr (fun (r,_) s => r.join s) extra
  let dead := full.clauses.filter (fun f => !Face.consistent f)
  if dead.isEmpty then return branches
  let extent := fun fs : List Face => join "primIMax" "i0" (fs.map (fun f => dim b (Term.guardOf f)))
  return call "primPOr" [extent full.faces,extent dead,branches,"(λ ())"]

private abbrev Render := Binders → Term → Higher.Result String

private def patches (go : Render) (b : Binders) (a w : Term) :
    Higher.Result (String × String × String × String) := do
  let base ← go b a
  let ws ← system w
  let types ← arms b ws fun
    | .pair t _ => go b t
    | _ => throw "invalid patch"
  let maps ← arms b ws fun
    | .pair t e => do return call "asEquiv" [← go b t,base,← go b e]
    | _ => throw "invalid equivalence"
  return (base,domain b ws,types,maps)

private def boxArgs (go : Render) (b : Binders) : Term → Higher.Result (Bool × Dim × List String)
  | .glue a w => do
    let (base,r,ts,es) ← patches go b a w
    return (false, w.extent, [hidden "A" base, hidden "φ" r, hidden "T" ts, hidden "e" es])
  | .hfill (.univ l) w a r => do
    unless r = Dim.one do throw "expected a full universe composition"
    let ws ← system w
    let sides ← arms b ws fun
      | .line t => go b.next t
      | _ => throw "invalid universe wall"
    return (true, w.extent, [hidden "la" (lvl l), hidden "φ" (domain b ws),
      hidden "T" (lambda b.dim sides), hidden "A" (call "inS" [← go b a])])
  | _ => throw "expected a Glue type or universe composition"

private def node (go : Render) (b : Binders) : Term → Higher.Result String
  | .var i => pure (slot "x" (b.vars - 1 - i))
  | .ref i ls => pure (call (slot "f" i) (ls.map lvl))
  | .univ l => pure (call "Set" [lvl l])
  | .family i us ps => return call (slot "D" i) (us.map lvl ++ (← ps.items.mapM (go b)))
  | .intro (.family i us ps) k xs ds => do
    let ls := us.zipIdx.map fun (l,j) => hidden (slot "u" j) (lvl l)
    let params ← ps.items.zipIdx.mapM fun (p,j) => do return hidden (slot "x" j) (← go b p)
    return call (introName i k) (ls ++ params ++ (← xs.items.mapM (go b)) ++ ds.map (dim b))
  | .ind (.family i us ps) m w x => do
    let params ← ps.items.mapM (go b)
    let motive := lambda b.var (← go b.bind m)
    return call (slot "indD" i) (us.map lvl ++ params ++ [motive] ++
      (← w.items.mapM (go b)) ++ [← go b x])
  | .hit i => pure (slot "H" i)
  | .cell i p => pure (point b p (ctor i))
  | .pi a t => return "(" ++ arg b.var (← go b a) ++ " → " ++ (← go b.bind t) ++ ")"
  | .sigma a t => return call "Σ" [← go b a, lambda b.var (← go b.bind t)]
  | .lam t => return lambda b.var (← go b.bind t)
  | .app f x => return call (← go b f) [← go b x]
  | .pair x y => return "(" ++ (← go b x) ++ " , " ++ (← go b y) ++ ")"
  | .fst p => return call "fst" [← go b p]
  | .snd p => return call "snd" [← go b p]
  | .path a x y => return call "PathP" [lambda b.dim (← go b.next a),← go b x,← go b y]
  | .line t => return lambda b.dim (← go b.next t)
  | .atp p r _ _ => return call (← go b p) [dim b r]
  | .coe a r x => return call "primTransp" [lambda b.dim (← go b.next a),dim b r,← go b x]
  | .hfill a w x r => do
    let ws ← system w
    let sides ← arms b ws fun
      | .line t => go b.next t
      | _ => throw "invalid wall"
    return call "Helpers.hfill" [hidden "A" (← go b a), hidden "φ" (domain b ws),
      lambda b.dim sides, call "inS" [← go b x],dim b r]
  | .fill a w x r => do
    let ws ← system w
    let sides ← arms b ws fun
      | .line t => go b.next t
      | _ => throw "invalid wall"
    return call "Helpers.fill" [lambda b.dim (← go b.next a), hidden "φ" (domain b ws),
      lambda b.dim sides, call "inS" [← go b x],dim b r]
  | .glue a w => do
    let (base,r,ts,es) ← patches go b a w
    return call "glueType" [base,hidden "φ" r,ts,es]
  | .pack q w x => do
    let (isU,r,args) ← boxArgs go b q
    let parts ← arms b (← system w) (go b) r
    return call (if isU then "prim^glueU" else "prim^glue") (args ++ [parts,← go b x])
  | .unglue q x => do
    let (isU,_,args) ← boxArgs go b q
    return call (if isU then "prim^unglueU" else "project") (args ++ [← go b x])
  | .elim i a w x => do
    let cases ← (← system w).mapM fun (_,t) => go b t
    return call (slot "rec" i) ([lambda b.var (← go b.bind a)] ++ cases ++ [← go b x])
  | .ann a u => return call "asType" [← go b a,← go b u]
  | _ => throw "unexpected internal term"

private def term : Nat → Render
  | 0, _, _ => throw "Agda rendering depth exceeded"
  | n+1, b, t => node (term n) b t

private def render := term 1024 {}

/-- Build nested PathP types for both the cells and the methods.
The endpoint is itself a function of all remaining dimensions. -/
private def telescope (c : Cell) (name : Nat → String) (body : String) : String := Id.run do
  let mut ty := body
  let b : Binders := {dims := c.arity}
  for ((lo,hi),j) in c.boundary.zipIdx.reverse do
    let side := fun (p : Point) (r : Dim) =>
      let v := p.subst fun k => if k == c.arity - 1 - j then r else Dim.var k
      (List.range c.arity).drop (j+1) |>.foldr (fun n s => lambda (slot "r" n) s) (point b v name)
    ty := call "PathP" [lambda (slot "r" j) ty,side lo Dim.zero,side hi Dim.one]
  return ty

private def dataType (i : Nat) (S : Shape) : String := Id.run do
  let h := slot "H" i
  let recName := slot "rec" i
  let ns := (List.range S.length).map (slot "m")
  let mut lines := ["data " ++ h ++ " : Set where"]
  let mut params := []
  let mut eqs := []
  let left := String.intercalate " " ([recName,"P"] ++ ns)
  for c in S, k in [0:S.length] do
    let ds := (List.range c.arity).map (slot "r")
    let x := call (ctor i k) ds
    lines := lines ++ ["  " ++ ctor i k ++ " : " ++ telescope c (ctor i) h]
    let motive := call "P" [x]
    params := params ++ [arg (slot "m" k) (telescope c (slot "m") motive)]
    eqs := eqs ++ [left ++ " " ++ x ++ " = " ++ call (slot "m" k) ds]
  if S.isEmpty then eqs := [left ++ " ()"]
  let sig := recName ++ " : ∀ {l} (P : " ++ h ++ " → Set l) " ++ String.intercalate " " params ++
    " (z : " ++ h ++ ") → P z"
  return String.intercalate "\n" (lines ++ ["",sig] ++ eqs)

private def fieldBinders (ps : List Term) : Higher.Result (List String) :=
  ps.zipIdx.mapM fun (a,j) => do
    let b : Binders := {vars := j}
    return arg b.var (← term 1024 b a)

/-- Eta-expand the method variables so the same computation of
boundary types used by the checker can be reused for replay. Agda
infers the endpoints on every path application in this expansion. -/
private def etaMethod (c : Constructor) (k : Nat) : Term :=
  let n := c.count + c.recursive
  let f := (Term.vars n).foldl Term.app (.var (k+n))
  let b := (Term.coords c.arity).foldl (fun q r => .atp q r .nil .nil) f
  .lambdas n (.bindDims c.arity b)

private def signature (i : Nat) (s : Signature) : Higher.Result String := do
  let h := slot "D" i
  let indName := slot "indD" i
  let levels := (List.range s.numLevels).map (slot "u")
  let ps := s.params.length
  let b : Binders := {vars := ps}
  let args := levels.map (fun x => arg x "Level") ++ (← fieldBinders s.params)
  let family := s.generic i 0
  let ty ← term 1024 b family
  let mut dataLines := [String.intercalate " " (["data",h] ++ args ++ [":", "Set", lvl s.level, "where"])]
  let mut params := args ++ [arg b.var (ty ++ " → Set out")]
  let vars := (List.range (ps + 1 + s.constructors.length)).map (slot "x")
  let prefixArgs := levels ++ vars
  let lhs := String.intercalate " " (indName :: prefixArgs)
  let mut eqs := []
  for (c,k) in s.constructors.zipIdx do
    let name := introName i k
    let d := family.raise c.count c.arity
    let read := c.value d (.args (Term.vars c.count)) (Term.coords c.arity)
    let ends := c.faces.map fun (lo,hi) => (read lo,read hi)
    let a := Term.telescope (c.domains family) (.cube d ends)
    dataLines := dataLines ++ ["  " ++ name ++ " : " ++ (← term 1024 b a)]
    let scope : Binders := {vars := ps + 1 + k}
    let methods := ((s.constructors.take k).zipIdx.map fun (v,j) => etaMethod v (k-1-j))
    let motive := Term.app (.var (k+1)) (.var 0)
    let some mt := c.methodType? (family.raise (k+1) 0) motive (.args methods) k
      | throw "invalid induction signature"
    params := params ++ [arg scope.var (← term 1024 scope mt)]
    let xs := (List.range c.count).map (slot "y")
    let ds := (List.range c.arity).map (slot "r")
    let inputs := xs.drop c.fields.length
    let pointIH := (inputs.take c.points).map (fun x => call indName (prefixArgs ++ [x]))
    let pathIH := ((inputs.drop c.points).take c.links.length).map fun p =>
      lambda "j" (call indName (prefixArgs ++ [call p ["j"]]))
    let branchIH := (inputs.drop c.branchStart).map fun f =>
      lambda "a" (call indName (prefixArgs ++ [call f ["a"]]))
    let clause := lhs ++ " " ++ call name (xs ++ ds) ++ " = " ++
      call scope.var (xs ++ pointIH ++ pathIH ++ branchIH ++ ds)
    eqs := eqs ++ [clause]
  if eqs.isEmpty then eqs := [lhs ++ " ()"]
  let sig := indName ++ " : ∀ {out} " ++ String.intercalate " " params ++
    " (z : " ++ ty ++ ") → " ++ b.var ++ " z"
  return String.intercalate "\n" (dataLines ++ ["",sig] ++ eqs)

private def definition (name : String) (n : Nat) (a x : Term) : Higher.Result String := do
  let us := (List.range n).map (slot "u")
  let params := if us.isEmpty then "" else "(" ++ String.intercalate " " us ++ " : Level) → "
  return name ++ " : " ++ params ++ (← render a) ++ "\n" ++
    String.intercalate " " (name :: us) ++ " = " ++ (← render x)

def replay (s : Session) : Higher.Result String := do
  let mut chunks := #[header]
  for e in s.events, k in [0:s.events.size] do
    let proof ← match e with
      | .decl i => do
        let some d := s.theory.val.defs[i]? | throw "missing definition"
        let some l := s.names.defs[i]? | throw "missing level parameters"
        definition (slot "f" i) l.levels.length d.type d.value
      | .signature i => do
        let some d := s.theory.val.signatures[i]? | throw "missing signature"
        signature i d
      | .data i => do
        let some S := s.theory.val.shapes[i]? | throw "missing shape"
        pure (dataType i S)
      | .check a x => definition (slot "check" k) 0 a x
      | .eval a x y | .same a x y | .witness a x y =>
        definition (slot "equal" k) 0 (.eq a x y) (.line x.dwk)
    chunks := chunks.push proof
  return String.intercalate "\n\n" chunks.toList ++ "\n"

end Jihoo.Driver.Cubical.Agda
