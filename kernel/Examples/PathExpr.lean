import Examples.Reversible
import Word.PathTube

/-! These examples use only the untrusted path expression language. -/
namespace Jihoo.Examples.Paths
open Proof Word Tm

def negate : Expr := .ua .bit .bit flip flip
def sample (r : Dim) : Expr :=
  .ua (.lines .bit) .bit (lam (line bit) (dapp (var 0) r)) (lam bit (dlam (var 0)))

def sides : Walls :=
  [((Dim.var 0).rev, negate), (Dim.var 0, (sample Dim.zero).reverse)]

def three : Domain := .prod .bit (.prod .bit .bit)

def rotation : Expr := (.swap bit (sigma bit bit) : Expr).trans (.assoc bit bit bit)

def controls : Expr :=
  let group := Expr.assoc bit bit bit
  (group.reverse.trans (.toggle (sigma bit bit) bothSet)).trans group

def forward := rotation.trans controls
def backward := forward.reverse

def byTable : Expr :=
  (.ua three three rotate unrotate : Expr).trans (.ua three three controlled controlled)

-- This type reduces to the same Boolean as the start of the loop.
def alias := app (lam (univ 1) (var 0)) bit
def throughAlias : Expr := (.refl alias : Expr).trans negate

-- The final path in this list applies negation 2^n times.
def powers (n : Nat) : List Expr :=
  negate :: (List.range n).map fun j => .trans (.ref j) (.ref j)

end Jihoo.Examples.Paths
