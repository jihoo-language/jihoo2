import Examples

/-! Print checked bitwise expressions as ordinary Jihoo code for the
    native test. The proof in Word.lean ends at the expression tree. -/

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

private def emitLoop (name : String) (g : Gate) : IO Unit := do
  IO.println "#[no_alloc]\n#[no_panic]"
  IO.println ("export fn jihoo_" ++ name ++ "(dst: *u64, a: *u64, b: *u64, c: *u64, n: i64) {")
  IO.println "    for i in 0..n {"
  IO.println "        unsafe {"
  IO.println "            let x = *(a + i)"
  IO.println "            let y = *(b + i)"
  IO.println "            let z = *(c + i)"
  IO.println ("            *(dst + i) = " ++ expression g)
  IO.println "        }\n    }\n}\n"

private def emitTables : IO Unit := do
  IO.println "#[no_alloc]\n#[no_panic]"
  IO.println "export fn jihoo_tables(dst: *u64, x: u64, y: u64, z: u64) {"
  IO.println "    unsafe {"
  for n in [:256] do
    let g ← gate (fromTable n)
    IO.println ("        *(dst + " ++ toString n ++ ") = " ++ expression g)
  IO.println "    }\n}"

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
  if !args.isEmpty then emitTables
