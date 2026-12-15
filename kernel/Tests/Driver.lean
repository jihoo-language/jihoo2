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

#guard messages (include_str "../samples/universe.sexp") == some #[
  "ok", "ok", "(pair yes (univ 1) (univ 2)) : (sigma bit (univ 2))",
  "(pair (univ 1) no bit) : (sigma (univ 2) bit)", "ok", "(dlam (univ 1)) : (line (univ 2))",
  "(pair (univ 1) (univ 0) (var 0)) : (sigma (univ 2) (var 0))",
  "(lam (univ 2) (lam (var 0) (var 0))) : (pi (univ 2) (pi (var 0) (var 1)))",
  "(pair yes (univ 1) (univ 2)) : (sigma bit (univ 2))",
  "(pair (univ 1) (univ 0) (var 0)) : (sigma (univ 2) (var 0))"]
#guard messages "(same (iso bit bit flip flip) (ua bit bit flip flip))" == some #["ok"]

#guard messages (include_str "../samples/wide.sexp") == some #["ok","ok","ok","ok"]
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
#guard rejects "(infer (iso bit bit no flip))" "forward function failed"
#guard rejects "(infer (iso bit bit flip (var 0)))" "backward function failed"
#guard rejects "(infer (iso bit bit flip (lam bit (var 0))))" "backward after forward"
#guard rejects "(infer (iso bit (prod bit bit)
  (lam bit (pair (var 0) (var 0) bit)) (lam (prod bit bit) (fst (var 0)))))" "forward after backward"
#guard rejects "(same (refl (line bit)) (refl bit))" "expected source"
#guard messages "(path e (toggle bit (lam bit (var 0))))
  (same (trans e e) (refl (prod bit bit)))" == some #["ok"]
#guard rejects "(path e (toggle bit (lam bit (var 0))))
  (path f (toggle bit (lam bit (app (lam bit (var 0)) (var 0)))))
  (same (trans e f) (refl (prod bit bit)))" "could not prove equality by conversion"
#guard messages "(path e (toggle bit (lam bit (var 0))))
  (path f (toggle bit (lam bit (app (lam bit (var 0)) (var 0)))))
  (square (prod bit bit) (prod bit bit) (trans e f) (refl (prod bit bit)))" == some #["ok"]
#guard rejects "(square bit bit (refl bit) (ua bit bit flip flip))" "disagree on no"
#guard rejects "(fill bit (((i 0) (refl bit)) ((i 1) (ua bit bit flip flip))) (0 0) yes)"
  "walls 1 and 2 conflict on (meet (i 0) (i 1))"
#guard rejects "(fill bit ((0 (refl (line bit)))) () no)" "wall 1 failed"
#guard rejects "(fill yes () () no)" "invalid source type"
#guard rejects "(fill (univ 2) () () yes)" "invalid input"
#guard rejects "(fill (prod (univ 2) bit)
    (((i 0) (toggle (univ 2) (lam (univ 2) yes))) ((i 1) (refl (prod (univ 2) bit))))
    (0 0) (pair (univ 1) yes bit))" "could not prove that walls 1 and 2 agree"
#guard rejects "(fill (prod (univ 2) bit)
    (((i 0) (swap (univ 2) bit)) ((i 1) (refl (prod (univ 2) bit))))
    (0 0) (pair (univ 1) yes bit))" "different targets"
#guard messages "(fill (prod (univ 2) bit)
    (((i 0) (swap (univ 2) bit)) ((rev (i 0)) (refl (prod (univ 2) bit))))
    (0) (pair (univ 1) yes bit))" == some #["(pair (univ 1) yes bit) : (sigma (univ 2) bit)"]
#guard rejects "(emit (refl bit))" "expected source"
#guard rejects "(emit (refl (prod bit (prod bit bit)))) (run missing no)" "form 2 failed"

end Jihoo.Tests
