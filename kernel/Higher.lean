import Driver.Higher.Agda
import Driver.Higher.Print

open Jihoo.Driver.Cubical

private def usage :=
  "usage: higher [--agda] [FILE|- ...]\n" ++
  "Check definitions and higher paths in order. With no files, read standard input.\n" ++
  "With (emit Bit path) write Jihoo code. Use --agda for replay as Replay.agda."

def main (args : List String) : IO UInt32 := do
  try
    if args == ["--help"] || args == ["-h"] then IO.println usage; return 0
    let exportAgda := args.head? == some "--agda"
    let paths := if exportAgda then args.drop 1 else args
    if paths.any (fun s => s != "-" && s.startsWith "-") then IO.eprintln usage; return 2
    let mut s : Session := {}
    for path in if paths.isEmpty then ["-"] else paths do
      let text ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
      match run text s with
      | .ok t => s := t
      | .error issue => IO.eprintln s!"{path} / {issue}"; return 1
    if exportAgda then IO.print (← IO.ofExcept (Agda.replay s))
    else if let some code := s.code then
      (messages s).forM IO.eprintln
      IO.print code
    else (messages s).forM IO.println
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
