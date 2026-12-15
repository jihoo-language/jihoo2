import Kernel.Higher.Cell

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
  | ref (index : Nat)
  | univ (level : Nat)
  | hit (index : Nat)
  | cell (index : Nat) (point : Point)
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
  | hfill (type walls cap : Term) (coord : Dim)
  | glue (base walls : Term)
  | pack (parts base : Term)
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
def visit (f : Nat → Nat → Nat → Term) (g : Nat → Nat → Dim) (n m : Nat) : Term → Term
  | .var i => f n m i
  | .ref i => .ref i
  | .univ i => .univ i
  | .hit i => .hit i
  | .cell i p => .cell i (p.subst (g m))
  | .pi a b => .pi (visit f g n m a) (visit f g (n+1) m b)
  | .lam b => .lam (visit f g (n+1) m b)
  | .app u v => .app (visit f g n m u) (visit f g n m v)
  | .sigma a b => .sigma (visit f g n m a) (visit f g (n+1) m b)
  | .pair u v => .pair (visit f g n m u) (visit f g n m v)
  | .fst u => .fst (visit f g n m u)
  | .snd u => .snd (visit f g n m u)
  | .path a x y => .path (visit f g n (m+1) a) (visit f g n m x) (visit f g n m y)
  | .line u => .line (visit f g n (m+1) u)
  | .atp p r x y => .atp (visit f g n m p) (r.subst (g m)) (visit f g n m x) (visit f g n m y)
  | .coe a r u => .coe (visit f g n (m+1) a) (r.subst (g m)) (visit f g n m u)
  | .hfill a w u r => .hfill (visit f g n m a) (visit f g n m w) (visit f g n m u) (r.subst (g m))
  | .glue a w => .glue (visit f g n m a) (visit f g n m w)
  | .pack w u => .pack (visit f g n m w) (visit f g n m u)
  | .unglue a u => .unglue (visit f g n m a) (visit f g n m u)
  | .elim i a w u => .elim i (visit f g (n+1) m a) (visit f g n m w) (visit f g n m u)
  | .nil => .nil
  | .cons r u w => .cons (r.subst (g m)) (visit f g n m u) (visit f g n m w)
  | .ann a u => .ann (visit f g n m a) (visit f g n m u)

def raise (n m : Nat) (u : Term) :=
  if n == 0 && m == 0 then u
  else visit (fun a _ i => var (if i < a then i else i+n))
    (fun b j => Dim.var (if j < b then j else j+m)) 0 0 u

abbrev wk := raise 1 0
abbrev dwk := raise 0 1

def inst (b x : Term) :=
  visit (fun n m i =>
    if i < n then var i else if i == n then x.raise n m else var (i-1))
    (fun _ => Dim.var) 0 0 b

def dsub (σ : Nat → Dim) (u : Term) :=
  visit (fun _ _ i => var i) (fun m j =>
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

def patch (l : Nat) (b : Term) : Term := .sigma (.univ l) (equiv (.var 0) b.wk)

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

/-- Definitions and shapes get stable indices in order of declaration. -/
structure World where
  shapes : Array Shape := #[]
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
