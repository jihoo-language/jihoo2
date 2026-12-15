import Driver.Command

private def usage := "usage: route [FILE|-]\nCheck path commands from a file or standard input."

def main (args : List String) : IO UInt32 := do
  try
    let text ← match args with
      | [] | ["-"] => (← IO.getStdin).readToEnd
      | ["--help"] | ["-h"] => IO.println usage; return 0
      | [path] => IO.FS.readFile path
      | _ => IO.eprintln usage; return 2
    match Jihoo.Driver.run text with
    | .error e => IO.eprintln e; return 1
    | .ok result =>
      match result.code with
      | none => result.messages.forM IO.println
      | some program =>
        result.messages.forM IO.eprintln
        IO.print program
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
