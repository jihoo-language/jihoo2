import Driver.Higher.Names

/-! A named, first-order surface language. Application is by
juxtaposition inside parentheses. Only the checker can create a
well-typed declaration. -/
namespace Jihoo.Driver.Cubical
open Jihoo.Higher

private structure Local where
  name : String
  arity : Nat
  terms : Nat
  dims : Nat
  body : Term

structure Scope where
  names : Names
  levels : List String := []
  vars : List String := []
  dims : List String := []
  private locals : List Local := []

private def Scope.bind (s : Scope) (x : String) := { s with vars := x :: s.vars }
private def Scope.dim (s : Scope) (x : String) := { s with dims := x :: s.dims }
private def Scope.coord (s : Scope) := Cubical.dim s.dims

private def Scope.resolve (s : Scope) (name : String) (args : List Form) :
    Result (Option Term) := do
  if (s.vars.idxOf? name).isSome then return none
  if let some v := s.locals.find? (·.name == name) then
    arity name v.arity args.length
    let body := v.body.raise (s.vars.length - v.terms) (s.dims.length - v.dims)
    let some out := body.method? ⟨0,← args.mapM s.coord⟩ | throw "invalid local abbreviation"
    return some out
  if let some (.ctor i k n) := s.names.lookup name then
    arity name n args.length
    return some (.cell i ⟨k,← args.mapM s.coord⟩)
  return none

private def Scope.atom (s : Scope) (x : String) : Result Term := do
  if let some i := s.vars.idxOf? x then return .var i
  if let some v ← s.resolve x [] then return v
  match s.names.lookup x with
  | some (.type i) => return .hit i
  | some (.defn i 0) => return .ref i []
  | some (.defn _ n) => throw s!"'{x}' expects {n} universe arguments, use (@ {x} ...)"
  | _ => throw s!"unknown term '{x}'"

private abbrev Reader := Scope → Form → Result Term

private def application? (go : Reader) (s : Scope) (head : Form) (args : List Form) :
    Result (Option Term) := do
  let (name,ls) ← match head with
    | .atom x => do
      if s.vars.contains x || s.locals.any (·.name == x) then return none
      pure (x,[])
    | .group (.atom "@" :: .atom x :: ls) => pure (x,ls)
    | _ => return none
  let (i,tag) ← match s.names.lookup name with
    | some (.family i) => pure (i,none)
    | some (.intro i k) => pure (i,some k)
    | _ => return none
  let some d := s.names.families[i]? | throw "missing signature"
  arity name d.label.levels.length ls.length
  let us ← ls.mapM (level s.levels)
  let ps ← (args.take d.arity).mapM (go s)
  let t := Term.family i us (.args ps)
  match tag with
  | none =>
    arity name d.arity args.length
    return some t
  | some k =>
    let some (_,c) := d.constructors[k]? | throw "missing constructor"
    arity name (d.arity + c.count + c.arity) args.length
    let fields ← ((args.drop d.arity).take c.count).mapM (go s)
    let ds ← (args.drop (d.arity + c.count)).mapM s.coord
    return some (.intro t k (.args fields) ds)

private def bindAll (go : Reader) (s : Scope) (ds : List Form) (isDim : Bool) :
    Result Term := do
  let body :: names := ds.reverse | throw "missing abstraction body"
  let xs ← names.mapM identifier
  if xs.isEmpty then throw "missing binder"
  distinct xs
  if isDim then
    return .bindDims xs.length (← go { s with dims := xs ++ s.dims } body)
  return xs.length.repeat Term.lam (← go { s with vars := xs ++ s.vars } body)

private def telescope (go : Reader) (kind : Term → Term → Term) (s : Scope) :
    List Form → Result Term
  | [b] => go s b
  | .group [x,a] :: bs => do
    return kind (← go s a) (← telescope go kind (s.bind (← identifier x)) bs)
  | _ => throw "expected (name type) binders and a result type"

private def system (items : List Form) (read : Form → Result (Dim × Term)) : Result Term := do
  let arms ← items.mapM read
  return arms.foldr (fun (r,t) w => Term.cons r t w) .nil

private def emptyArm (s : Scope) (guard : Form) (v : Term) : Result (Dim × Term) := do
  let r ← s.coord guard
  unless r.faces.isEmpty do throw "missing value on inhabited face"
  return (r, v)

private def fill (dependent : Bool) (go : Reader) (s : Scope)
    (a d walls cap : Form) (r : Dim) : Result Term := do
  let k ← identifier d
  let .group arms := walls | throw "expected a wall list"
  let w ← system arms fun
    | .group [φ,u] => do return (← s.coord φ,Term.line (← go (s.dim k) u))
    | .group [φ] => emptyArm s φ (.line .nil)
    | _ => throw "expected (guard wall)"
  if dependent then return .fill (← go (s.dim k) a) w (← go s cap) r
  return .hfill (← go s a) w (← go s cap) r

private def methods (go : Reader) (s : Scope) (d : Data) (items : List Form) : Result Term := do
  arity d.name d.cells.length items.length
  let mut result := Term.nil
  for (name,n) in d.cells, item in items do
    let .group (.atom tag :: args) := item | throw s!"expected a method for '{name}'"
    unless tag == name do throw s!"expected method '{name}', got '{tag}'"
    arity tag (n+1) args.length
    let body :: ds := args.reverse | throw "missing method body"
    let dims ← ds.mapM identifier
    distinct dims
    let t ← go { s with dims := dims ++ s.dims } body
    result := result.snoc (.bindDims n t)
  return result

private def branches (go : Reader) (s : Scope) (d : Family) (items : List Form) : Result Term := do
  arity d.label.name d.constructors.length items.length
  let mut result := Term.nil
  for (name,c) in d.constructors, item in items do
    let .group (.atom tag :: args) := item | throw s!"expected a method for '{name}'"
    unless tag == name do throw s!"expected method '{name}', got '{tag}'"
    let n := c.count + c.recursive
    arity tag (n+c.arity+1) args.length
    let body :: bs := args.reverse | throw "missing method body"
    let ns ← bs.mapM identifier
    distinct ns
    let vars := ns.drop c.arity ++ s.vars
    let dims := ns.take c.arity ++ s.dims
    let t ← go { s with vars, dims } body
    result := result.snoc (.lambdas n (.bindDims c.arity t))
  return result

private def read (go : Reader) (s : Scope) : Form → Result Term
  | .atom x => do
    if let some t ← application? go s (.atom x) [] then return t
    s.atom x
  | .group [.atom "U",l] => return .univ (← level s.levels l)
  | .group (.atom "@" :: .atom name :: us) => do
    if let some t ← application? go s (.group (.atom "@" :: .atom name :: us)) [] then return t
    let some (.defn i n) := s.names.lookup name | throw s!"expected a definition, got '{name}'"
    arity name n us.length
    return .ref i (← us.mapM (level s.levels))
  | .group (.atom "pi" :: xs) => telescope go .pi s xs
  | .group (.atom "sigma" :: xs) => telescope go .sigma s xs
  | .group (.atom "->" :: a :: b :: xs) => do
    let ys ← (a :: b :: xs).mapM (go s)
    let z :: zs := ys.reverse | throw "empty function type"
    return zs.foldl (fun t x => Term.arrow x t) z
  | .group (.atom "lam" :: xs) => bindAll go s xs false
  | .group (.atom "line" :: xs) => bindAll go s xs true
  | .group [.atom "pair",x,y] => Term.pair <$> go s x <*> go s y
  | .group [.atom "fst",x] => Term.fst <$> go s x
  | .group [.atom "snd",x] => Term.snd <$> go s x
  | .group [.atom "Path",a,x,y] => Term.eq <$> go s a <*> go s x <*> go s y
  | .group [.atom "PathP",i,a,x,y] => do
    return .path (← go (s.dim (← identifier i)) a) (← go s x) (← go s y)
  | .group (.atom "at" :: p :: r :: rs) => do
    let ds ← (r :: rs).mapM s.coord
    return ds.foldl (fun t d => Term.atp t d .nil .nil) (← go s p)
  | .group [.atom "transp",i,a,r,x] => do
    return .coe (← go (s.dim (← identifier i)) a) (← s.coord r) (← go s x)
  | .group [.atom "transport",p,x] => do
    return .coe (.atp (← go s p).dwk (.var 0) .nil .nil) .zero (← go s x)
  | .group [.atom "hfill",a,d,w,x,r] => do fill false go s a d w x (← s.coord r)
  | .group [.atom "hcomp",a,d,w,x] => fill false go s a d w x .one
  | .group [.atom "fill",d,a,w,x,r] => do fill true go s a d w x (← s.coord r)
  | .group [.atom "comp",d,a,w,x] => fill true go s a d w x .one
  | .group [.atom "Contr",a] => Term.contractible <$> go s a
  | .group [.atom "Fiber",a,b,f,y] => Term.fiber <$> go s a <*> go s b <*> go s f <*> go s y
  | .group [.atom "IsEquiv",a,b,f] => Term.isEquiv <$> go s a <*> go s b <*> go s f
  | .group [.atom "Equiv",a,b] => Term.equiv <$> go s a <*> go s b
  | .group (.atom "Glue" :: b :: items) => do
    let arms ← system items fun
      | .group [φ,a,e] => do return (← s.coord φ,.pair (← go s a) (← go s e))
      | .group [φ] => emptyArm s φ (.pair .nil .nil)
      | _ => throw "expected (guard type equivalence)"
    return .glue (← go s b) arms
  | .group (.atom "glue" :: b :: items) => do
    let arms ← system items fun
      | .group [φ,t] => do return (← s.coord φ,← go s t)
      | _ => throw "expected (guard partial-value)"
    return .pack .nil arms (← go s b)
  | .group [.atom "unglue",a,x] => Term.unglue <$> go s a <*> go s x
  | .group (.atom "ind" :: ty :: .group [z,m] :: x :: items) => do
    let t ← go s ty
    let .family i _ _ := t | throw "ind expects an explicit family application"
    let some d := s.names.families[i]? | throw "missing signature"
    return .ind t (← go (s.bind (← identifier z)) m) (← branches go s d items) (← go s x)
  | .group (.atom "elim" :: .atom name :: .group [z,a] :: x :: items) => do
    let some (.type i) := s.names.lookup name | throw s!"expected a data type, got '{name}'"
    let some d := s.names.types[i]? | throw "missing data type"
    return .elim i (← go (s.bind (← identifier z)) a) (← methods go s d items) (← go s x)
  | .group [.atom "ann",a,t] => Term.ann <$> go s a <*> go s t
  | .group [.atom "with",.group (x :: args),t,u] => do
    let name ← identifier x
    if s.vars.contains name then throw s!"local abbreviation shadows a variable '{name}'"
    let ds ← args.mapM identifier
    distinct ds
    let v ← go { s with dims := ds.reverse ++ s.dims } t
    let b := Term.cons .one (.bindDims ds.length v) .nil
    let localDef := Local.mk name ds.length s.vars.length s.dims.length b
    go { s with locals := localDef :: s.locals } u
  | .group (f :: args) => do
    if let some t ← application? go s f args then return t
    if let .atom name := f then
      let localDef := s.locals.find? (·.name == name)
      let n := (localDef.map (·.arity)).getD args.length
      if let some v ← s.resolve name (args.take n) then
        return (← (args.drop n).mapM (go s)).foldl Term.app v
    if args.isEmpty then throw "empty application"
    return (← args.mapM (go s)).foldl Term.app (← go s f)
  | .group [] => throw "expected a term"

def term : Nat → Scope → Form → Result Term
  | 0, _, _ => throw "term nesting limit exceeded"
  | n+1, s, f => read (term n) s f

end Jihoo.Driver.Cubical
