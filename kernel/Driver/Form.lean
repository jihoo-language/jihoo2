/-! Balanced S-expressions shared by the standalone kernel drivers. -/
namespace Jihoo.Driver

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

end Form
end Jihoo.Driver
