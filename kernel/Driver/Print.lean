import Driver.Read

namespace Jihoo.Driver
open Proof

private def chain (op unit : String) : List String → String
  | [] => unit
  | [x] => x
  | x :: xs => s!"({op} {x} {chain op unit xs})"

def renderFace (face : Face) : String :=
  chain "meet" "1" <| face.map fun k =>
    let x := s!"(i {k.index})"
    if k.negative then s!"(rev {x})" else x

def renderDim (d : Dim) := chain "join" "0" (d.clauses.map renderFace)

def render (t : Tm) : String :=
  if t == Word.bit then "bit"
  else if t == Word.yes then "yes"
  else if t == Word.no then "no"
  else if t == Word.flip then "flip"
  else match t with
    | .var i => s!"(var {i})"
    | .univ i => s!"(univ {i})"
    | .pi a b => s!"(pi {render a} {render b})"
    | .lam a b => s!"(lam {render a} {render b})"
    | .app f x => s!"(app {render f} {render x})"
    | .sigma a b => s!"(sigma {render a} {render b})"
    | .pair x y b => s!"(pair {render x} {render y} {render b})"
    | .fst p => s!"(fst {render p})"
    | .snd p => s!"(snd {render p})"
    | .line a => s!"(line {render a})"
    | .dlam p => s!"(dlam {render p})"
    | .dapp p r => s!"(dapp {render p} {renderDim r})"

private def failure : Failure → String
  | .unbound i => s!"unbound variable {i}"
  | .expectedType => "expected a type"
  | .expectedFunction => "expected a function"
  | .expectedPair => "expected a pair"
  | .expectedLine => "expected a line"
  | .mismatch => "type mismatch"

private def inverse : Kan.EquivError → String
  | .forward e => s!"forward function failed ({failure e})"
  | .backward e => s!"backward function failed ({failure e})"
  | .left x y => s!"backward after forward maps {render x} to {render y}"
  | .right x y => s!"forward after backward maps {render x} to {render y}"

private def position : Part → String
  | .left => "left"
  | .right => "right"
  | .body => "body"

def pathError : Proof.Error → String
  | .unknown i => s!"unknown path index {i}"
  | .type i e => s!"type argument {i + 1} failed ({failure e})"
  | .equivalence e => inverse e
  | .symbolic (.forward e) => s!"forward function failed ({failure e})"
  | .symbolic (.backward e) => s!"backward function failed ({failure e})"
  | .symbolic .left => "could not prove backward after forward by conversion"
  | .symbolic .right => "could not prove forward after backward by conversion"
  | .predicate e => s!"invalid toggle predicate ({failure e})"
  | .middle t s => s!"cannot compose paths at {render t} and {render s}"
  | .inside part e => s!"in {position part} operand, {pathError e}"

private def difference (d : Kan.Route.Difference) :=
  s!"paths disagree on {render d.input}, producing {render d.first} and {render d.second}"

def issue : Issue → String
  | .path e => pathError e
  | .source x y => s!"expected source {render x}, got {render y}"
  | .target x y => s!"expected target {render x}, got {render y}"
  | .input e | .endpoint (.input e) => s!"invalid input ({failure e})"
  | .endpoint (.output (.invalid e)) => s!"invalid output ({failure e})"
  | .endpoint (.output (.different x y)) => s!"expected output {render x}, got {render y}"
  | .action d => difference d
  | .inconclusive => "could not prove equality by conversion"

def wallError : WallError → String
  | .type e => s!"invalid source type ({failure e})"
  | .panel i e => s!"wall {i + 1} failed ({issue e})"
  | .overlap c =>
    let walls := s!"walls {c.first + 1} and {c.second + 1}"
    let face := renderFace c.witness
    match c.reason with
    | .target x y => s!"{walls} conflict on {face} (different targets {render x} and {render y})"
    | .action d => s!"{walls} conflict on {face} ({difference d})"
    | .inconclusive => s!"could not prove that {walls} agree on {face} by conversion"
  | .input e => s!"invalid input ({failure e})"

end Jihoo.Driver
