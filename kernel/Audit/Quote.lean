import Lean
import Driver.Higher.Recheck

/-! Quote proof terms found by the executable. The result is plain
syntax. No verdict from the parser, elaborator or native evaluator
enters the certificate. -/
namespace Jihoo.Audit
open Higher Driver.Cubical

deriving instance Lean.ToExpr for Dim.Literal
deriving instance Lean.ToExpr for Level

private def fold (op unit : Lean.Name) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkConst unit
  | [e] => e
  | e :: es => Lean.mkApp2 (Lean.mkConst op) e (fold op unit es)

instance : Lean.ToExpr Dim where
  toTypeExpr := Lean.mkConst ``Dim
  toExpr r := fold ``Dim.join ``Dim.zero (r.clauses.map fun c =>
    fold ``Dim.meet ``Dim.one (c.map fun l =>
      Lean.mkApp (Lean.mkConst ``Dim.atom) (Lean.toExpr l)))

deriving instance Lean.ToExpr for Point
deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Defn

elab "univalenceProofTerms%" : term => do
  match univalenceTerms with
  | .error e => throwError e
  | .ok input => return Lean.toExpr input

end Jihoo.Audit
