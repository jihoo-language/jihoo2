import Kernel.Higher.Cell
import Kernel.Higher.Level

/-! Explicit syntax for the fibrant fragment. The ordinary core also
admits lines without transport. Keeping the two term types distinct
prevents an arbitrary such line from being used as a type path here. -/
namespace Jihoo.Higher

/-- Paths bind one dimension in the family. An application carries the
two endpoints inferred from its path type, so even a neutral path
computes at zero and one. Systems and lists of methods are internal
syntax. They cannot be inferred as ordinary terms. -/
inductive Term where
  | var (index : Nat)
  | ref (index : Nat) (levels : List Level)
  | univ (level : Level)
  | hit (index : Nat)
  | cell (index : Nat) (point : Point)
  | family (index : Nat) (levels : List Level) (params : Term)
  | intro (type : Term) (tag : Nat) (fields : Term) (dims : List Dim)
  | ind (type motive methods arg : Term)
  | pi (domain codomain : Term)
  | lam (body : Term)
  | app (fn arg : Term)
  | sigma (domain family : Term)
  | pair (fst snd : Term)
  | fst (pair : Term)
  | snd (pair : Term)
  | path (family left right : Term)
  | line (body : Term)
  | atp (path : Term) (coord : Dim) (left right : Term)
  | coe (family : Term) (extent : Dim) (src : Term)
  | fill (family walls cap : Term) (coord : Dim)
  | hfill (type walls cap : Term) (coord : Dim)
  | glue (base walls : Term)
  | pack (type parts base : Term)
  | unglue (type arg : Term)
  | elim (index : Nat) (motive methods arg : Term)
  | nil
  | cons (guard : Dim) (head tail : Term)
  | ann (type value : Term)
  deriving Repr, DecidableEq

namespace Term

/-- A single traversal records which slots bind terms and which bind
dimensions. Variable callbacks see both depths. In particular crossing
a dimension abstraction also weakens any replacement term. -/
def visit (l : Level → Level) (f : Nat → Nat → Nat → Term) (g : Nat → Dim → Dim) (n m : Nat) : Term → Term
  | .var i => f n m i
  | .ref i us => .ref i (us.map l)
  | .univ i => .univ (l i)
  | .hit i => .hit i
  | .cell i p => .cell i ⟨p.tag,p.args.map (g m)⟩
  | .family i us ps => .family i (us.map l) (visit l f g n m ps)
  | .intro a k xs ds => .intro (visit l f g n m a) k (visit l f g n m xs)
      (ds.map (g m))
  | .ind a b w x => .ind (visit l f g n m a) (visit l f g (n+1) m b)
      (visit l f g n m w) (visit l f g n m x)
  | .pi a b => .pi (visit l f g n m a) (visit l f g (n+1) m b)
  | .lam b => .lam (visit l f g (n+1) m b)
  | .app u v => .app (visit l f g n m u) (visit l f g n m v)
  | .sigma a b => .sigma (visit l f g n m a) (visit l f g (n+1) m b)
  | .pair u v => .pair (visit l f g n m u) (visit l f g n m v)
  | .fst u => .fst (visit l f g n m u)
  | .snd u => .snd (visit l f g n m u)
  | .path a x y => .path (visit l f g n (m+1) a) (visit l f g n m x) (visit l f g n m y)
  | .line u => .line (visit l f g n (m+1) u)
  | .atp p r x y => .atp (visit l f g n m p) (g m r) (visit l f g n m x) (visit l f g n m y)
  | .coe a r u => .coe (visit l f g n (m+1) a) (g m r) (visit l f g n m u)
  | .fill a w u r => .fill (visit l f g n (m+1) a) (visit l f g n m w) (visit l f g n m u) (g m r)
  | .hfill a w u r => .hfill (visit l f g n m a) (visit l f g n m w) (visit l f g n m u) (g m r)
  | .glue a w => .glue (visit l f g n m a) (visit l f g n m w)
  | .pack a w u => .pack (visit l f g n m a) (visit l f g n m w) (visit l f g n m u)
  | .unglue a u => .unglue (visit l f g n m a) (visit l f g n m u)
  | .elim i a w u => .elim i (visit l f g (n+1) m a) (visit l f g n m w) (visit l f g n m u)
  | .nil => .nil
  | .cons r u w => .cons (g m r) (visit l f g n m u) (visit l f g n m w)
  | .ann a u => .ann (visit l f g n m a) (visit l f g n m u)

/-- Ordinary term and level substitution can share each dimension
unchanged. This agrees with substituting every variable by itself. -/
theorem visit_fixed (l : Level → Level) (f : Nat → Nat → Nat → Term) :
    visit l f (fun _ => id) = visit l f (fun _ => Dim.subst Dim.var) := by
  have e : (id : Dim → Dim) = Dim.subst Dim.var := funext fun r => (Dim.subst_id r).symm
  rw [e]

/-- Specialize all the universe parameters simultaneously. -/
def levels (us : List Level) (u : Term) : Term :=
  visit (Level.inst us) (fun _ _ i => var i) (fun _ => id) 0 0 u

def raise (n m : Nat) (u : Term) :=
  if n == 0 && m == 0 then u
  else visit id (fun a _ i => var (if i < a then i else i+n))
    (fun b => if m == 0 then id else Dim.subst fun j => Dim.var (if j < b then j else j+m)) 0 0 u

abbrev wk := raise 1 0
abbrev dwk := raise 0 1

def inst (b x : Term) :=
  visit id (fun n m i =>
    if i < n then var i else if i == n then x.raise n m else var (i-1))
    (fun _ => id) 0 0 b

def dsub (σ : Nat → Dim) (u : Term) :=
  visit id (fun _ _ i => var i) (fun m => Dim.subst fun j =>
    if j < m then Dim.var j else if m == 0 then σ j
    else (σ (j-m)).subst fun k => Dim.var (k+m)) 0 0 u

def dinst (u : Term) (r : Dim) := u.dsub (Dim.single r)

def arrow (a b : Term) := pi a b.wk
def eq (a x y : Term) := path a.dwk x y

/-- A contraction consists of a center and a path to each point. -/
def contractible (a : Term) : Term :=
  .sigma a (.pi a.wk (eq (raise 2 0 a) (.var 1) (.var 0)))

def fiber (a b f y : Term) : Term :=
  .sigma a (eq b.wk (.app f.wk (.var 0)) y.wk)

/-- Being an equivalence is data, including a contraction in every
homotopy fiber, at the same level as the two types. -/
def isEquiv (a b f : Term) : Term :=
  .pi b (contractible (fiber a.wk b.wk f.wk (.var 0)))

def equiv (a b : Term) : Term :=
  .sigma (arrow a b) (isEquiv a.wk b.wk (.var 0))

def patch (l : Level) (b : Term) : Term := .sigma (.univ l) (equiv (.var 0) b.wk)

/-- Methods are bound over the dimension arguments of their cells.
The wrappers are removed simultaneously to avoid traversing a large
method once per argument. -/
def bindDims (n : Nat) (t : Term) : Term := n.repeat Term.line t

def body? : Nat → Term → Option Term
  | 0, b => some b
  | n+1, .line t => body? n t
  | _, _ => none

def get? : Term → Nat → Option Term
  | .cons _ t _, 0 => some t
  | .cons _ _ w, i+1 => w.get? i
  | _, _ => none

def method? (w : Term) (p : Point) : Option Term := do
  let t ← w.get? p.tag
  let b ← t.body? p.args.length
  return b.dsub (fun i => if i < p.args.length then p.env i else Dim.var (i - p.args.length))

end Term

structure Defn where
  type : Term
  value : Term

/-- A boundary can return a recursive input, a point on a recursive
path, a branch at an ordinary argument or an earlier constructor.
Its ordinary arguments can depend on parameters, ordinary fields and
coordinates. A nested application is bound as a fresh recursive point for the
rest of the boundary. It never enters the ordinary field context. -/
inductive Boundary where
  | input (index : Nat)
  | link (index left right : Nat) (coord : Dim)
  | branch (index : Nat) (argument : Term)
  | node (tag : Nat) (fields : Term) (inputs : List Nat) (dims : List Dim)
  | letPoint (value body : Boundary)
  deriving Repr, DecidableEq

structure Constructor where
  fields : List Term
  points : Nat
  links : List (Nat × Nat)
  branches : List Term
  faces : List (Boundary × Boundary)
  deriving Repr, DecidableEq

structure Signature where
  numLevels : Nat
  params : List Term
  constructors : List Constructor
  level : Level

/-- Definitions, shapes and signatures get stable indices. -/
structure World where
  shapes : Array Shape := #[]
  signatures : Array Signature := #[]
  defs : Array Defn := #[]

structure Ctx where
  vars : List Term := []
  dims : Nat := 0

namespace Ctx
def bind (Γ : Ctx) (a : Term) : Ctx := ⟨a :: Γ.vars, Γ.dims⟩
def extend (Γ : Ctx) (n : Nat) : Ctx := ⟨Γ.vars.map (Term.raise 0 n), Γ.dims+n⟩
abbrev dim (Γ : Ctx) := Γ.extend 1
def restrict (Γ : Ctx) (f : Face) : Ctx :=
  ⟨Γ.vars.map (Term.dsub (Face.subst f)), Γ.dims⟩
def lookup (Γ : Ctx) (i : Nat) : Option Term := Γ.vars[i]?.map (Term.raise (i+1) 0)
end Ctx
end Jihoo.Higher
