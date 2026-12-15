import Examples

/-! Print checked bitwise expressions as ordinary Jihoo code for the
    native test. The proofs end at the expression trees. -/

open Jihoo Jihoo.Word Jihoo.Examples

private def expression : Gate → String
  | .x => "x"
  | .y => "y"
  | .z => "z"
  | .zero => "(0 as u64)"
  | .ones => "(!(0 as u64))"
  | .and a b => "(" ++ expression a ++ " & " ++ expression b ++ ")"
  | .or a b => "(" ++ expression a ++ " | " ++ expression b ++ ")"
  | .xor a b => "(" ++ expression a ++ " ^ " ++ expression b ++ ")"

private def gate (t : Tm) : IO Gate := do
  match Word.compile t with
  | .ok g => return g
  | .error e => throw (IO.userError s!"rejected Boolean program: {repr e}")

private def emit (name args : String) (stores : List (String × Gate)) : IO Unit := do
  IO.println "#[no_alloc]\n#[no_panic]"
  IO.println ("export fn jihoo_" ++ name ++ "(" ++ args ++ "a: *u64, b: *u64, c: *u64, n: i64) {")
  IO.println "    for i in 0..n {"
  IO.println "        unsafe {"
  IO.println "            let x = *(a + i)"
  IO.println "            let y = *(b + i)"
  IO.println "            let z = *(c + i)"
  for (dst,g) in stores do
    IO.println ("            *(" ++ dst ++ " + i) = " ++ expression g)
  IO.println "        }\n    }\n}\n"

private def emitLoop (name : String) (g : Gate) : IO Unit :=
  emit name "dst: *u64, " [("dst",g)]

private def emitInPlace (name : String) (g : Circuit) : IO Unit :=
  emit name "" [("a",g.x),("b",g.y),("c",g.z)]

private def verified (e : Except Kan.EquivError Loop) : IO Loop :=
  match e with
  | .ok p => pure p
  | .error why => throw (IO.userError s!"rejected reversible program: {repr why}")

private def emitRoutes : IO Unit := do
  let p := rotationByPairs
  let .ok q := byControls | throw (IO.userError "rejected the control predicate")
  unless (p.compare (← verified rotation) triples).isOk &&
      (q.compare (← verified controlledFlip) triples).isOk do
    throw (IO.userError "compositional and enumerated paths disagree")
  let g := Circuit.compile q
  unless g.x == .x && g.y == .y do
    throw (IO.userError "controlled flip changed a control bit")
  emitLoop "controlled" g.z
  let r := p.trans q
  emitInPlace "forward" (Circuit.compile r)
  emitInPlace "backward" (Circuit.compile r.reverse)

private def emitTables : IO Unit := do
  for n in [:256] do
    emitLoop ("table_" ++ toString n) (← gate (fromTable n))
  IO.println "#[no_alloc]\n#[no_panic]"
  IO.println "export fn jihoo_table(k: i64, dst: *u64, a: *u64, b: *u64, c: *u64, n: i64) {"
  IO.println "    match k {"
  for n in [:256] do
    let id := toString n
    IO.println ("        " ++ id ++ " => jihoo_table_" ++ id ++ "(dst, a, b, c, n)")
  IO.println "        _ => {}\n    }\n}"

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--tables"] do
    throw (IO.userError "usage: lake env lean --run native/Emit.lean [--tables]")
  let x := selectAt Dim.zero
  let y := selectAt Dim.one
  unless (checkPath ternary.dwk x y (chooseUsing.ap sweep)).isOk do
    throw (IO.userError "the selection path failed to check")
  let g ← gate x
  unless g == (← gate y) do
    throw (IO.userError "different expressions for the two endpoints")
  emitLoop "select" g
  emitLoop "majority" (← gate majority)
  emitLoop "parity" (← gate parity)
  emitRoutes
  if !args.isEmpty then emitTables
