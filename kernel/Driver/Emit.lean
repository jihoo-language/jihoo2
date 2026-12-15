import Word.Circuit

/-! The printer is outside the proof boundary. Both the benchmark
    and the standalone driver use this renderer. -/
namespace Jihoo.Driver
open Word

private def expression : Gate → String
  | .x => "x"
  | .y => "y"
  | .z => "z"
  | .zero => "(0 as u64)"
  | .ones => "(!(0 as u64))"
  | .and a b => "(" ++ expression a ++ " & " ++ expression b ++ ")"
  | .or a b => "(" ++ expression a ++ " | " ++ expression b ++ ")"
  | .xor a b => "(" ++ expression a ++ " ^ " ++ expression b ++ ")"

private def emit (name args : String) (stores : List (String × Gate)) : String :=
  let assignments := stores.map fun (dst,g) =>
    "            *(" ++ dst ++ " + i) = " ++ expression g
  String.intercalate "\n" <|
    ["#[no_alloc]", "#[no_panic]",
     "export fn jihoo_" ++ name ++ "(" ++ args ++ "a: *u64, b: *u64, c: *u64, n: i64) {",
     "    for i in 0..n {", "        unsafe {",
     "            let x = *(a + i)",
     "            let y = *(b + i)",
     "            let z = *(c + i)"] ++ assignments ++ ["        }", "    }", "}", ""]

def emitLoop (name : String) (g : Gate) := emit name "dst: *u64, " [("dst",g)]

def emitInPlace (name : String) (g : Circuit) := emit name "" [("a",g.x),("b",g.y),("c",g.z)]

def emitCircuits (forward backward : Circuit) : String :=
  emitInPlace "forward" forward ++ "\n" ++ emitInPlace "backward" backward

def emitPair (p : Loop) : String :=
  emitCircuits (Circuit.compile p) (Circuit.compile p.reverse)

end Jihoo.Driver
