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

private def system : Term → Result (List (Dim × Term))
  | .nil => pure []
  | .cons r u w => return (r,u) :: (← system w)
  | _ => throw "expected a checked system"

private def domain (b : Binders) (w : List (Dim × Term)) :=
  join "primIMax" "i0" (w.map fun (r,_) => dim b r)

private def arms (b : Binders) (w : List (Dim × Term)) (print : Term → Result String) :
    Result String := do
  let mut items := []
  for (r, u) in w do
    for f in r.faces do
      let v ← print u
      if f.isEmpty then return lambda "_" v
      let eqs := f.map fun k =>
        b.coord k.index ++ if k.negative then " = i0" else " = i1"
      items := ("(" ++ String.intercalate ") (" eqs ++ ") → " ++ v) :: items
  if items.isEmpty then return "(λ ())"
  return "(λ { " ++ String.intercalate " ; " items.reverse ++ " })"

private abbrev Render := Binders → Term → Result String

private def patches (go : Render) (b : Binders) (a w : Term) :
    Result (String × String × String × String) := do
  let base ← go b a
  let ws ← system w
  let types ← arms b ws fun
    | .pair t _ => go b t
    | _ => throw "invalid patch"
  let maps ← arms b ws fun
    | .pair t e => do return call "asEquiv" [← go b t,base,← go b e]
    | _ => throw "invalid equivalence"
  return (base,domain b ws,types,maps)

private def boxArgs (go : Render) (b : Binders) : Term → Result (Bool × List String)
  | .glue a w => do
    let (base,r,ts,es) ← patches go b a w
    return (false, [hidden "A" base, hidden "φ" r, hidden "T" ts, hidden "e" es])
  | .hfill (.univ l) w a r => do
    unless r = Dim.one do throw "expected a full universe composition"
    let ws ← system w
    let sides ← arms b ws fun
      | .line t => go b.next t
      | _ => throw "invalid universe wall"
    return (true, [hidden "la" (lvl l), hidden "φ" (domain b ws),
      hidden "T" (lambda b.dim sides), hidden "A" (call "inS" [← go b a])])
  | _ => throw "expected a Glue type or universe composition"

private def node (go : Render) (b : Binders) : Term → Result String
  | .var i => pure (slot "x" (b.vars - 1 - i))
  | .ref i ls => pure (call (slot "f" i) (ls.map lvl))
  | .univ l => pure (call "Set" [lvl l])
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
    let (isU,args) ← boxArgs go b q
    let parts ← arms b (← system w) (go b)
    return call (if isU then "prim^glueU" else "prim^glue") (args ++ [parts,← go b x])
  | .unglue q x => do
    let (isU,args) ← boxArgs go b q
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

private def definition (name : String) (n : Nat) (a x : Term) : Result String := do
  let us := (List.range n).map (slot "u")
  let params := if us.isEmpty then "" else "(" ++ String.intercalate " " us ++ " : Level) → "
  return name ++ " : " ++ params ++ (← render a) ++ "\n" ++
    String.intercalate " " (name :: us) ++ " = " ++ (← render x)

def replay (s : Session) : Result String := do
  let mut chunks := #[header]
  for e in s.events, k in [0:s.events.size] do
    let proof ← match e with
      | .decl i => do
        let some d := s.theory.val.defs[i]? | throw "missing definition"
        let some l := s.names.defs[i]? | throw "missing level parameters"
        definition (slot "f" i) l.levels.length d.type d.value
      | .data i => do
        let some S := s.theory.val.shapes[i]? | throw "missing shape"
        pure (dataType i S)
      | .check a x => definition (slot "check" k) 0 a x
      | .eval a x y | .same a x y =>
        definition (slot "equal" k) 0 (.eq a x y) (.line x.dwk)
    chunks := chunks.push proof
  return String.intercalate "\n\n" chunks.toList ++ "\n"

end Jihoo.Driver.Cubical.Agda
