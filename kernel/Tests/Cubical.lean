import Driver.Higher.Agda
import Driver.Higher.Print
import Driver.Higher.Recheck
import Kernel.Higher.Univalence

namespace Jihoo.Tests.Cubical
open Driver.Cubical

private def output (s : String) := (run s).toOption.map messages

private def rejects (s part : String) :=
  match run s with
  | .error e => e.contains part
  | .ok _ => false

private def circle := include_str "../samples/circle.sexp"
private def equivalences := include_str "../samples/equivalences.sexp"
private def winding := include_str "../samples/winding.sexp"
private def surfaces := include_str "../samples/surfaces.sexp"
private def glue := include_str "../samples/glue.sexp"
private def families := include_str "../samples/families.sexp"
private def pushout := include_str "../samples/pushout.sexp"
private def truncation := include_str "../samples/truncation.sexp"
private def hubs := include_str "../samples/hubs.sexp"
private def branches := include_str "../samples/branches.sexp"
private def fields := include_str "../samples/fields.sexp"
private def quotient := include_str "../samples/quotient.sexp"
private def histogram := include_str "../samples/histogram.sexp"
private def specialization := include_str "../samples/specialize.sexp"

#guard output circle == some (["on","off","off"] ++ List.replicate 11 "ok")
#guard output equivalences == some (List.replicate 6 "ok")
#guard output winding == some (List.replicate 12 "ok")
#guard output surfaces == some ["ok","ok","ok","ok"]
#guard output glue == some ["ok"]
#guard output families == some ["ok","ok","off","ok","on","on","Circle","ok",
  "ok","ok","ok","ok","ok","on","ok","ok","off","on","on","off",
  "ok","ok","ok","ok","ok","ok","ok","ok","ok","ok","ok","ok","ok","ok",
  "ok","ok","ok","ok","ok",
  "(line $i0 (Glue Bit ((meet $i0 (rev $i0)))))",
  "(line $i0 (hfill Circle $i1 (((meet $i0 (rev $i0)))) base 1))"]
#guard output pushout == some ["ok","ok","base","ok","ok","ok","base"]
#guard output truncation == some ["ok","ok","((@ inc 0) Bit off)","ok","ok","ok","ok","ok","ok","ok"]
#guard output hubs == some ["ok","ok","ok","ok"]
#guard output branches == some ["on","off","ok","ok","ok"]
#guard output fields == some (["ok","ok","base"] ++ List.replicate 10 "ok")
#guard output quotient == some ["on","on","off","ok","ok","ok","ok","ok","on","ok"]
#guard output histogram == some (List.replicate 12 "ok")
#guard [circle,equivalences,winding,surfaces,glue,families,pushout,truncation,
    branches,hubs,fields,quotient,histogram,specialization].all fun src =>
  match run src with
  | .ok s => s.recheck.isOk && (Agda.replay s).toOption.any (fun text =>
      text.contains "--cubical --safe" && !text.contains "postulate")
  | .error _ => false

-- Rechecking starts with an empty world. Swapping the declarations
-- or falsifying an observed result must invalidate the transcript.
#guard match run "(data A (p) (q)) (def a A p) (eval A a)" with
  | .ok s =>
    let early := { s with events := #[.decl 0,.data 0] }
    let bad := { s with events := #[.data 0,.decl 0,
      .eval (.hit 0) (.ref 0 []) (.cell 0 ⟨1,[]⟩)] }
    s.recheck.isOk && !early.recheck.isOk && !bad.recheck.isOk
  | .error _ => false

#guard output "(use univalence) (use univalence)
  (check (Equiv (Path (U 4) (U 3) (U 3)) (Equiv (U 3) (U 3)))
    ((@ univalence 4) (U 3) (U 3)))" == some ["ok"]

-- Check the type and the forward action separately. The variant that
-- wraps the proof in a constant transport still type checks, but the
-- restricted uniform reduction cannot expose its action.
private def certificates : Higher.Result Bool := do
  let (ds,k) ← univalenceTerms
  let some d := ds[k]? | return false
  let _ ← Higher.Univalence.certify ds k
  let bad := ds.set k { d with value := .univ 0 }
  if (Higher.Univalence.certify bad k).isOk then return false
  if (Higher.Univalence.certify ds 0).isOk then return false
  let opaqueProof := ds.set k { d with value := .coe d.type.dwk .zero d.value }
  match Higher.Univalence.certify opaqueProof k with
  | .error "could not expose the forward map" => return true
  | _ => return false

#guard certificates.toOption == some true

#guard rejects "" "no commands"
#guard rejects "(def f (U 1) f)" "unknown term"
#guard rejects "(def (f u) (U u) (U u))" "universe levels differ"
#guard rejects "(use univalence) (check (U 1) (@ ua 0 0))" "expects 1"
#guard rejects "(use univalence) (check (U 1) (@ ua u))" "unknown universe level"
#guard rejects "(data X (p) (bad (i p bad)))" "earlier constructor"
#guard rejects "(data X (p) (p))" "duplicate constructor"
#guard rejects "(data X (p) (q)) (data X)" "duplicate declaration"
#guard rejects "(data X (p) (q) (bad (i p p) (j q p)))" "invalid cell boundary"
#guard rejects "(data X (p) (c (i p p))) (eval X (c i))" "unknown dimension"
#guard rejects "(data X (p) (c (i p p))) (eval X c)" "expects 1"
#guard rejects "(data X (p) (q) (c (i p q)))
  (def f (-> X X) (lam x (elim X (z X) x (p p) (q q) (c i p))))" "boundary of method"
#guard rejects "(data X (p) (c (i p p)))
  (def f (-> X X) (lam x (elim X (z X) x (p p))))" "expects 2"

-- Recognize path eta through dependent functions, paths and pairs.
-- The second projection must still agree, and no binder may escape.
private def nestedEta := "
(data C (pt) (loop (i pt pt)))
(def A (U 0) (sigma (x C) C))
(def z A (pair pt pt))
(def T (U 0) (-> C (Path A z z)))
(def start T (lam x (line i z)))
(def R (U 0) (Path T start start))
(def expand (-> R R)
  (lam p (line i (lam x (line j (pair
    (fst (at ((at p i) x) j))
    (snd (at ((at p i) x) j))))))))
(same (-> R R) expand (lam p p))
(same (-> R R) (lam p p) expand)"
#guard output nestedEta == some ["ok","ok"]
#guard rejects (nestedEta.replace "(snd (at ((at p i) x) j))"
  "(snd (at ((at p (rev i)) x) j))") "different path coordinates"
#guard rejects (nestedEta.replace "(snd (at ((at p i) x) j))"
  "(snd (at ((at p i) x) (rev j)))") "different path coordinates"
#guard rejects (nestedEta.replace "(snd (at ((at p i) x) j))"
  "(snd (at ((at p i) pt) j))") "cannot convert"
#guard rejects "
(data C (pt) (loop (i pt pt)))
(def T (U 0) (-> C C))
(def z T (lam x pt))
(def R (U 0) (Path T z z))
(same (-> (-> C R) R)
  (lam p (line i (lam x ((at (p x) i) x))))
  (lam p (p pt)))" "function eta would capture a variable"
#guard rejects "
(data C (pt) (loop (i pt pt)))
(def T (U 0) (Path C pt pt))
(def z T (line x pt))
(def R (U 0) (Path T z z))
(same (pi (x R) (p (Path R x x)) R)
  (lam x p (line i j (at p j i j)))
  (lam x p x))" "path eta would capture a dimension"

-- The path's endpoints and all four edges of the square coincide.
-- The free coordinate and the square's interior still have to agree.
#guard rejects (circle ++ "(same (Path Circle base base) (line i base) (line i (loop i)))")
  "cannot convert"
#guard rejects (equivalences.replace "(line i (loop (rev i)))" "(line i (loop i))")
  "cannot convert"
#guard rejects (equivalences ++ "(same auto turn (line i Circle))") "cannot convert"
#guard rejects (winding ++ "(same Int (winding (append ccw ccw)) (pos (suc zero)))")
  "different constructors"
#guard rejects (winding ++ "(same Int (winding cw) (pos (suc zero)))") "different constructors"
#guard rejects (winding.replace "(pos n (iterate next a n))" "(pos n (iterate prev a n))")
  "walkPower"
#guard rejects (winding ++ "(check (Path Omega ccw cw) (line i ccw))") "path at one"
#guard rejects (surfaces ++ "(same squareType generator (line i j pole))") "cannot convert"
#guard rejects (surfaces ++ "(same squareType generator (line i j (surf j i)))") "cannot convert"
#guard rejects (circle ++ "(eval Bit (transp k (cover (loop k)) 1 off))") "must be constant"
#guard rejects (circle ++ "(check (Path Circle base base)
  (line i (hcomp Circle k ((i (loop k)) (i base)) base)))") "incompatible walls"
#guard rejects (circle ++ "(check (Path (U 0) Bit Bit)
  (line i (Glue Bit (i Bit swap) (i Bit ((@ idEquiv 0) Bit)))))") "incompatible walls"
#guard rejects (circle ++ "(check (Path (U 0) Bit Bit)
  (line i (Glue Bit (i Bit flip))))") "Glue equivalence"
#guard rejects (circle ++ "(check (PathP i (at turn i) off off)
  (line i (glue off ((rev i) off) (i off))))") "glued value disagrees"

-- Both a and b map definitionally to u. This alone does not let
-- two partial values disagree in Edge on their common face.
private def overlapping := "
(use univalence)
(data Edge (a) (b) (seg (i a b)))
(data One (u))
(def collapse (-> Edge One) (lam x u))
(def center (-> One Edge) (lam x a))
(def eta (pi (x Edge) (Path Edge a x))
  (lam x (elim Edge (z (Path Edge a z)) x
    (a (line i a)) (b (line i (seg i)))
    (seg j (line i (seg (meet i j)))))))
(def eps (pi (y One) (Path One u y))
  (lam y (elim One (z (Path One u z)) y (u (line i u)))))
(def e (Equiv Edge One) ((@ isoToEquiv 0 0) Edge One collapse center eta eps))
(check (PathP i (Glue One ((rev i) One ((@ idEquiv 0) One)) (i Edge e) (i Edge e)) u a)
  (line i (glue u ((rev i) u) (i a) (i b))))"
#guard rejects overlapping "incompatible walls"
#guard output (overlapping.replace "(i b)" "(i a)") == some ["ok"]

#guard rejects (circle ++ "(eval Bit (comp i (at turn i) ((1 on)) off))") "wall"
#guard rejects (circle ++ "(eval Bit (comp i (at turn i)
  ((1 (transp j (at turn (meet i j)) (rev i) on))) off))") "disagrees with cap"
#guard rejects (circle ++ "(same Circle (hcomp Circle i () base) base)") "cannot convert"
#guard output "(data X (a) (b)) (eval X (hcomp X i () a))" == some ["a"]

-- Erasing the loop in the family of equivalences destroys the
-- transport used to detect the nonconstant surface.
#guard rejects (circle.replace "(at (rotate x) j)" "x") "cannot convert"
#guard rejects (circle ++ "(same squares flat generator)") "cannot convert"
#guard rejects (circle ++ "(same AP stable drift)") "cannot convert"
#guard rejects (circle.replace "(pair self (pair (line i (loop i)) (lam a x (line i base))))"
  "(pair self (pair (line i (loop i)) (lam a x (line i (loop i)))))") "cannot convert"
#guard output "(use structures) (use equivalences) (use fibers) (use structures)
  (check (U 4) ((@ Algebra 2 3) (U 1)))" == some ["ok"]
#guard rejects (circle ++ "(same (Path auto trivialAuto trivialAuto) (line j trivialAuto) uaSpin)")
  "cannot convert"

#guard rejects (families ++ "(same Bit (transport turns off) on)") "cannot convert"
#guard rejects (families ++ "(check (Path Bit off off)
  (line j (unglue (hcomp (U 0) k ((j (at turn k))) Bit)
    (glue off (j off)))))") "glued value disagrees"
#guard rejects (families ++ "(check (PathP i (at sector (join i (rev i))) off off)
  (line i (glue off (i off))))") "glue faces"
#guard rejects (families ++ "(eval Bit (unglue (hfill (U 0) k () Bit 0) off))")
  "full universe composition"

-- The only faces on which a guard is active need not determine
-- the interval expression itself. In particular, i ∧ ~i ≠ 0.
#guard rejects (families ++ "(same (Path (U 0) (Glue Bit) (Glue Bit))
  (line i (at wedge i (rev i))) (line i (Glue Bit)))") "different system extents"
#guard rejects (families ++ "(same (Path Circle (hcomp Circle k () base) (hcomp Circle k () base))
  (line i (hcomp Circle k () base))
  (line i (hcomp Circle k (((meet i (rev i)))) base)))") "different system extents"
#guard rejects "(data X (a)) (eval (U 0) (Glue X (1)))" "missing value on inhabited face"
#guard rejects "(data X (a)) (eval X (hcomp X i ((1)) a))" "missing value on inhabited face"

#guard rejects (families ++ "(check (PathP i (at sector i) (glue off) off)
  (line i (glue off (i off) ((rev i) off))))") "extend beyond"
#guard rejects (families ++ "(same loops ((@ compose 0) Circle base base base p p)
  (line i (hcomp Circle k ((i base) ((rev i) base)) (loop i))))") "incompatible walls"
#guard rejects (families ++ "(same (Path (U 0) Bit Bit) turn
  (line i (Glue Bit (i Bit unitBit) ((rev i) Bit unitBit))))") "incompatible walls"

-- The checker cannot install a type before all ordinary fields and
-- lower-dimensional boundaries have passed their respective checks.
#guard rejects "(hit Bad () (intro ((f (-> Bad (U 0))))))" "unknown term"
#guard rejects "(hit Bad () (intro ((f (-> self (U 0))))))" "unknown term"
#guard rejects "(hit Bad ((A self)) (intro ()))" "parameters cannot be recursive"
#guard rejects "(hit Bad () (intro ((x self) (f (U 0)))))" "must precede"
#guard rejects "(hit Bad () (loop () (i loop loop)))" "earlier constructor"
#guard rejects "(hit Bad () (p ()) (q ()) (c () (i p p) (j p q)))" "incompatible constructor"
#guard rejects "(hit Bad () (p ()) (q ((x self) (y self)) (i x x) (j y y)))"
  "incompatible constructor"
#guard rejects "(hit Bad () (p ()) (f ((x self))) (c ((x self)) (i x (f (f (c x 1))))))"
  "earlier constructor"
#guard rejects "(hit Bad () (p ()) (f ((x self))) (c ((x self)) (i x (f (f z)))))"
  "earlier constructor"
#guard rejects "(hit Bad () (p ()) (f ((x self) (q (Path self x x))))
  (c ((x self) (q (Path self x x))) (i x (f p q))))" "invalid recursive inputs"
#guard rejects (fields.replace "(node (at p i) (f on))" "(node (at p i) (f off))")
  "incompatible constructor boundaries"
#guard rejects (fields.replace "(node a b))" "(node b a))") "path at zero"
#guard rejects (fields.replace "(node (at p i) (f on))" "(node (at p i) (f base))")
  "recursive function argument"
#guard rejects "(data One (u)) (hit Bad () (f ((x One))) (c () (i (f One) (f u))))"
  "boundary of constructor"
#guard rejects "(use hits) (data Bit (off) (on)) (def leak (-> ((@ Trunc 0) Bit) Bit)
  (lam t (ind ((@ Trunc 0) Bit) (w Bit) t
    (inc x x) (squash x y u v i u))))" "path at one"
#guard rejects (fields.replace "(sheet a b i j (loop j))" "(sheet a b i j (loop i))") "path at"
#guard rejects (fields ++ "(same C (hcomp C i () start) start)") "cannot convert"
#guard rejects (fields ++ "(same Nat (add two two) two)") "different constructors"
#guard rejects (truncation ++ "(same ((@ Trunc 0) Bit) u v)") "cannot convert"
#guard rejects (pushout ++ "(same (Path susp north south) (meridian on) (meridian off))")
  "cannot convert"
#guard output "(use hits) (use hits)
  (def (sym u v) (pi (A (U (max u v)))
    (-> ((@ Trunc (max u v)) A) ((@ Trunc (max v u)) A)))
    (lam A x x))" == some []
#guard rejects "(use hit)" "unknown library"

#guard rejects "(hit Bad ((f (-> (U 0) self))) (kid ()))" "parameters cannot be recursive"
#guard rejects "(hit Bad () (node ((f (-> (-> self (U 0)) self)))))" "unknown term"
#guard rejects "(hit Bad () (node ((f (-> (U 0) self)) (x self))))" "points must precede"
#guard rejects "(hit Bad () (node ((f (-> (U 0) self))))) (check (U 0) Bad)" "universe levels differ"
#guard rejects "(hit Bad () (edge ((f (-> (U 0) self))) (i (f (U 0)) (f (U 0)))))" "recursive function argument"
#guard rejects "(data A (a)) (data B (b)) (hit Bad ()
  (node ((f (-> A self)))) (edge ((g (-> B self))) (i (node g) (node g))))" "recursive function domain"
#guard rejects "(data A (a)) (hit Bad () (node ((f (-> A self))))
  (edge ((x self)) (i x (node x))))" "expected a recursive function"

#guard rejects (hubs ++ "(same ((@ SetTrunc 0) Bit)
  (transport change ((@ point 0) Bit on)) ((@ embed 0) Bit off))") "cannot convert"
#guard rejects (hubs ++ "(same (Path S dot dot) image plain)") "cannot convert"
#guard rejects (hubs.replace "(loop j) ((@ point 0) Circle) i" "base ((@ point 0) Circle) i")
  "path at one"

private def chain := "(hit Chain ()
  (pt ())
  (bridge ((x self) (y self) (p (Path self x y))) (i x y))
  (square ((x self) (y self) (p (Path self x y)))
    (i (bridge x y p j) (at p j)) (j x y)))"
#guard output chain == some []
#guard rejects (chain.replace "(bridge x y p j)" "(bridge y x p j)") "invalid recursive inputs"
#guard rejects (chain.replace "(at p j)" "(at p (rev j))") "incompatible constructor boundaries"
#guard rejects (chain.replace "(at p j)" "(at x j)") "must be a recursive path"
#guard rejects (chain.replace "(Path self x y)" "(Path self x w)") "must be a recursive point"
#guard rejects "(hit X () (c ((x self) (p (Path self x x)) (y self))))" "points must precede"
#guard rejects (quotient ++ "(same (Path S star star) arc plain)") "cannot convert"
#guard rejects (quotient ++ "(same Bit (read (pick on)) off)") "cannot convert"
#guard rejects (quotient ++ "(check ((@ SetTrunc 0) Bit)
  ((@ unique 0) Bit ((@ embed 0) Bit off) ((@ embed 0) Bit on)
    (line i ((@ embed 0) Bit off)) (line i ((@ embed 0) Bit off)) 0 1))") "path at one"
#guard rejects (quotient ++ "(check Q
  ((@ rel 0 0) Pair byFirst (pair off on) (pair on off) (line i off) 0))") "path at one"
#guard rejects (quotient ++ "(check (Path (Path S star star) arc plain) (line i arc))")
  "path at one"

-- Counting forgets permutations, preserves duplicates and returns the
-- canonical expansion. Different orders are related by the swap path.
#guard rejects (histogram.replace "(line i (bump a (histogram x)))"
  "(line i (bump on (histogram x)))") "implementation"
#guard rejects (histogram.replace "(step on (step off (step on seed)))"
  "(step off (step on (step on seed)))") "cannot convert"
#guard rejects (histogram ++ "(same B sample sorted)") "cannot convert"
#guard rejects (histogram ++ "(same Counts (transport representation sample) (pair two one))")
  "different constructors"
#guard rejects (histogram ++ "(same B (transp i (at representation (rev i)) 0 result) sample)")
  "cannot convert"
#guard rejects (histogram.replace "(suc (fst x))" "(suc (snd x))") "commute"
#guard rejects (histogram.replace "(line i ((@ swapB 0) Bit off on"
  "(line i ((@ swapB 0) Bit on off") "slide"
#guard rejects (histogram.replace "(prepend on (snd c) empty)"
  "(prepend off (snd c) empty)") "expandBump"
#guard output "(use bags) (use naturals) (use universal) (use bags)
  (check ((@ IsSet 0) Nat) natSet)
  (check (U 2) ((@ Bag 2) (U 1)))" == some ["ok","ok"]

#guard match run specialization with
  | .ok s => (s.events.filter (fun e => e matches .witness ..)).size == 16 &&
    s.code.any (fun code => code.contains "jihoo_forward" && code.contains "jihoo_backward" &&
      code.contains "(x ^ (y & z))" && code.contains "(z ^ (x & y))")
  | .error _ => false
#guard rejects "(data Unit (pt)) (emit Unit (line i Unit))" "exactly two points"
#guard rejects "(data Bit (off) (on)) (emit Bit (line i Bit))" "path at zero"
#guard rejects (specialization ++ "(emit Bit journey)") "duplicate emit"
#guard rejects (specialization ++ "(eval Bit base)") "cannot convert"

end Jihoo.Tests.Cubical
