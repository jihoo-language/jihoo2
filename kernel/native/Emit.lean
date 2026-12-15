import Examples
import Driver.Command
import Driver.Higher.Run

/-! Print checked bitwise expressions as ordinary Jihoo code for the
    native test. The proofs end at the expression trees. -/

open Jihoo Jihoo.Word Jihoo.Examples

private def gate (t : Tm) : IO Gate := do
  match Word.compile t with
  | .ok g => return g
  | .error e => throw (IO.userError s!"rejected Boolean program: {repr e}")

private def emitLoop (name : String) (g : Gate) : IO Unit :=
  IO.println (Driver.emitLoop name g)

private def verified (e : Except Kan.EquivError Loop) : IO Loop :=
  match e with
  | .ok p => pure p
  | .error why => throw (IO.userError s!"rejected reversible program: {repr why}")

private def emitRoutes : IO Unit := do
  let .ok p := Paths.rotation.expect tripleCode tripleCode |
    throw (IO.userError "rejected the rotation")
  let .ok q := Paths.controls.expect tripleCode tripleCode |
    throw (IO.userError "rejected the control predicate")
  unless (p.compare (← verified rotation) triples).isOk &&
      (q.compare (← verified controlledFlip) triples).isOk do
    throw (IO.userError "compositional and enumerated paths disagree")
  let g := Circuit.compile q
  unless g.x == .x && g.y == .y do
    throw (IO.userError "controlled flip changed a control bit")
  emitLoop "controlled" g.z
  let .ok result := Driver.run (← IO.FS.readFile "samples/words.sexp") |
    throw (IO.userError "rejected the route input")
  let some program := result.code | throw (IO.userError "no generated program")
  unless program == Driver.emitPair (p.trans q) do
    throw (IO.userError "the path file and the embedded program disagree")
  let .ok higher := Driver.Cubical.run (← IO.FS.readFile "samples/specialize.sexp") |
    throw (IO.userError "rejected the circle classifier")
  let some loops := higher.code | throw (IO.userError "no specialized universe loop")
  unless loops == program do
    throw (IO.userError "transport in the higher fragment and the route disagree")
  IO.println loops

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
