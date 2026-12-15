import Word
import Std.Data.HashMap.Basic

/-! The standalone driver reads data, never Lean code. The syntax
    produced here still goes through the verified path checker. -/
namespace Jihoo.Driver
open Proof

inductive Form where
  | atom (value : String)
  | group (items : List Form)
  deriving Repr

namespace Form

private def tokens (text : String) : List String :=
  (text.splitOn "\n").flatMap fun line =>
    let beforeComment := (line.splitOn "--").headD ""
    let spaced := (beforeComment.replace "(" " ( ").replace ")" " ) "
    (spaced.splitToList Char.isWhitespace).filter (!·.isEmpty)

def parse (text : String) : Except String (List Form) := do
  let mut stack : List (List Form) := []
  let mut items := []
  for token in tokens text do
    match token with
    | "(" =>
      stack := items :: stack
      items := []
    | ")" =>
      let prev :: rest := stack | throw "unexpected ')'"
      items := group items.reverse :: prev
      stack := rest
    | s => items := atom s :: items
  unless stack.isEmpty do throw "missing ')'"
  return items.reverse

private def number (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"expected a natural number, got '{s}'"

def dim : Form → Except String Dim
  | .atom "0" => pure Dim.zero
  | .atom "1" => pure Dim.one
  | .group [.atom "i",.atom s] => Dim.var <$> number s
  | .group [.atom "rev",r] => Dim.rev <$> dim r
  | .group [.atom "meet",r,s] => Dim.meet <$> dim r <*> dim s
  | .group [.atom "join",r,s] => Dim.join <$> dim r <*> dim s
  | _ => throw "expected a dimension"

def domain : Form → Except String Domain
  | .atom "bit" => pure .bit
  | .group [.atom "prod",a,b] => Domain.prod <$> domain a <*> domain b
  | .group [.atom "block",.atom n,a] => Domain.block <$> domain a <*> number n
  | .group [.atom "line",a] => Domain.lines <$> domain a
  | _ => throw "expected a finite domain built from bit, prod, block and line"

def term : Form → Except String Tm
  | .atom "bit" => pure Word.bit
  | .atom "yes" => pure Word.yes
  | .atom "no" => pure Word.no
  | .atom "flip" => pure Word.flip
  | .group [.atom "var",.atom i] => Tm.var <$> number i
  | .group [.atom "univ",.atom i] => Tm.univ <$> number i
  | .group [.atom "pi",a,b] => Tm.pi <$> term a <*> term b
  | .group [.atom "lam",a,t] => Tm.lam <$> term a <*> term t
  | .group [.atom "app",t,u] => Tm.app <$> term t <*> term u
  | .group [.atom "sigma",a,b] => Tm.sigma <$> term a <*> term b
  | .group [.atom "prod",a,b] => do return .sigma (← term a) (← term b).wk
  | .group [.atom "block",.atom n,a] => do
    return (← number n).repeat (fun t => Tm.sigma t t.wk) (← term a)
  | .group [.atom "pair",x,y,b] => Tm.pair <$> term x <*> term y <*> term b
  | .group [.atom "fst",p] => Tm.fst <$> term p
  | .group [.atom "snd",p] => Tm.snd <$> term p
  | .group [.atom "line",a] => Tm.line <$> term a
  | .group [.atom "dlam",t] => Tm.dlam <$> term t
  | .group [.atom "dapp",p,r] => Tm.dapp <$> term p <*> dim r
  | .atom s => throw s!"unknown term '{s}'"
  | _ => throw "malformed core term"

abbrev Paths := Std.HashMap String Nat

def path (env : Paths) : Form → Except String Expr
  | .atom name =>
    match env[name]? with
    | some i => pure (.ref i)
    | none => throw s!"unknown path '{name}'"
  | .group [.atom "refl",a] => Expr.refl <$> term a
  | .group [.atom "ua",a,b,f,g] =>
    Expr.ua <$> domain a <*> domain b <*> term f <*> term g
  | .group [.atom "iso",a,b,f,g] =>
    Expr.iso <$> term a <*> term b <*> term f <*> term g
  | .group [.atom "toggle",a,f] => Expr.toggle <$> term a <*> term f
  | .group [.atom "swap",a,b] => Expr.swap <$> term a <*> term b
  | .group [.atom "assoc",a,b,c] => Expr.assoc <$> term a <*> term b <*> term c
  | .group [.atom "reverse",p] => Expr.reverse <$> path env p
  | .group [.atom "trans",p,q] => Expr.trans <$> path env p <*> path env q
  | .group [.atom "prod",p,q] => Expr.prod <$> path env p <*> path env q
  | .group [.atom "block",.atom n,p] => Expr.block <$> number n <*> path env p
  | _ => throw "malformed path expression"

def walls (env : Paths) (forms : List Form) : Except String Walls :=
  forms.mapM fun
    | .group [φ,p] => Prod.mk <$> dim φ <*> path env p
    | _ => throw "expected a (guard path) pair"

end Form
end Jihoo.Driver
