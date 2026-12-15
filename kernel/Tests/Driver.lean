import Driver.Command
import Examples.PathExpr

namespace Jihoo.Tests
open Driver

private def messages (s : String) := (Driver.run s).toOption.map Output.messages

private def rejects (s part : String) :=
  match Driver.run s with
  | .error why => why.contains part
  | .ok _ => false

private def roundTrip (t : Tm) :=
  match Form.parse (render t) with
  | .ok [f] => f.term.toOption == some t
  | _ => false

#guard messages (include_str "../samples/wide.sexp") == some #["ok","ok"]
#guard messages (include_str "../samples/transport.sexp") == some #[
  "(line bit) -> bit", "ok", "yes : bit", "ok", "no : bit", "(dlam yes) : (line bit)"]
#guard ((Driver.run (include_str "../samples/words.sexp")).toOption.bind Output.code) ==
    ((Examples.Paths.forward.expect Word.tripleCode Word.tripleCode).toOption.map emitPair)

#guard messages "(path id (refl bit)) -- comment\n(check id yes yes)(run id no)" ==
  some #["ok", "no : bit"]
#guard messages "(run (swap bit bit) (pair yes no bit))" ==
  some #["(pair no yes bit) : (sigma bit bit)"]
#guard messages "(fill bit (((i 0) (ua bit bit flip flip))) () yes)" == some #["yes : bit"]
#guard messages "(infer (refl (block 1 (univ 0))))" ==
  some #["(sigma (univ 0) (univ 0)) -> (sigma (univ 0) (univ 0))"]
#guard messages "(run (block 1 (ua bit bit flip flip)) (pair no yes bit))" ==
  some #["(pair yes no bit) : (sigma bit bit)"]
#guard messages "(run (refl (univ 2)) (univ 1))" == some #["(univ 1) : (univ 2)"]

#guard messages "(path id (refl (univ 2))) (run (reverse id) (univ 1))" ==
  some #["(univ 1) : (univ 2)"]
#guard rejects "(path id (refl (univ 2))) (run (reverse id) (univ 0))" "type mismatch"
#guard messages "(path swap2 (swap bit bit)) (path twice (trans swap2 swap2))
  (square (prod bit bit) (prod bit bit) twice (refl (prod bit bit)))" == some #["ok"]

#guard roundTrip Word.flip
#guard roundTrip Examples.bothSet
#guard roundTrip (Tm.pair (.fst (.var 0)) (.snd (.var 0)) (.sigma Word.bit Word.bit))
#guard roundTrip (Tm.dlam (.dapp (.var 0)
  (((Dim.var 0).rev.meet (Dim.var 2)).join (Dim.var 1))))

#guard rejects "" "no commands"
#guard rejects "(infer p" "missing ')'"
#guard rejects "(infer p))" "unexpected ')'"
#guard rejects "(infer (block -1 (refl bit)))" "natural number"
#guard rejects "(path p (trans p p))" "unknown path 'p'"
#guard rejects "(path p missing)" "unknown path"
#guard rejects "(path p (refl bit)) (path p (refl bit))" "form 2 failed (duplicate path"
#guard rejects "(path p (refl (var 4)))" "unbound variable 4"
#guard rejects "(path p (ua bit bit flip (lam bit (var 0))))" "maps no to yes"
#guard rejects "(check (ua bit bit flip flip) yes yes)" "expected output yes, got no"
#guard rejects "(infer (trans (refl bit) (refl (line bit))))" "cannot compose"
#guard rejects "(square bit bit (refl bit) (ua bit bit flip flip))" "disagree on no"
#guard rejects "(fill bit (((i 0) (refl bit)) ((i 1) (ua bit bit flip flip))) (0 0) yes)"
  "walls 1 and 2 conflict on (meet (i 0) (i 1))"
#guard rejects "(fill bit ((0 (refl (line bit)))) () no)" "wall 1 failed"
#guard rejects "(emit (refl bit))" "expected source"
#guard rejects "(emit (refl (prod bit (prod bit bit)))) (run missing no)" "form 2 failed"

end Jihoo.Tests
