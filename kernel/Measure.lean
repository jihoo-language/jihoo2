import Examples
import Driver.Higher.Recheck
import Kernel.Higher.Univalence

/-! Time native calls on terms built in advance. The optional higher
mode also measures checking from source strings. File IO, Lake and
Lean elaboration are outside both timed regions. -/

open Jihoo Jihoo.Tm Jihoo.Examples

private inductive Query where
  | certificate (defs : List Higher.Defn) (index : Nat)
  | cubical (s : Driver.Cubical.Session)
  | source (text : String)
  | proof (a t : Tm)
  | path (a x y p : Tm)
  | cube (a t : Tm) (sides : List Side)
  | composition (a x y z p q : Tm)
  | word (t : Tm)
  | execute (t : Tm)
  | equivalence (values : Kan.Enumeration Word.tripleCode) (f g : Tm)
  | sections (values : Kan.Enumeration Word.bitCode) (f g : Tm)
  | circuit (p : Word.Loop)
  | square (p q : Word.Loop)
  | endpoints (p : Word.Loop) (x y : Tm)
  | predicate (f : Tm)
  | involution (d : Proof.Domain) (f : Tm)
  | constant (d : Proof.Domain) (f : Tm)
  | wideSquare (d : Proof.Domain) (p q : Proof.Expr)
  | different (d : Proof.Domain) (p q : Proof.Expr)
  | shared (defs : List Proof.Expr) (goal : Proof.Expr)
  | cancel (defs : List Proof.Expr) (goal : Proof.Expr)

@[noinline] private def run : Query → Bool
  | .certificate defs k => (Higher.Univalence.certify defs k).isOk
  | .cubical s => s.recheck.isOk
  | .source text => (Driver.Cubical.run text).isOk
  | .proof a t => (check a t).isOk
  | .path a x y p => (checkPath a x y p).isOk
  | .cube a t sides => (checkCube a t sides).isOk
  | .composition a x y z p q => (composePaths a x y z p q).isOk
  | .word t => (Word.compile t).isOk
  | .execute t => (Jihoo.execute bit t).toOption == some yes.erase
  | .equivalence xs f g => (Kan.checkEquiv xs xs f g).isOk
  | .sections xs f g => (Kan.checkEquiv xs.lines xs f g).isOk
  | .circuit p => (Word.Circuit.compile p).z.mask == 0x78#8
  | .square p q => (p.compare q Word.triples).isOk
  | .endpoints p x y => (p.check x y).isOk
  | .predicate f => (Word.checkToggle (Word.bitCode.prod Word.bitCode) f).isOk
  | .involution d f => (Proof.Expr.ua d d f f).infer.isOk
  | .constant d f =>
    match (Proof.Expr.ua d d f f).infer with
    | .error (.equivalence (.left _ _)) => true
    | _ => false
  | .wideSquare d p q => (p.square q d d).isOk
  | .different d p q =>
    match p.square q d d with
    | .error (.action _) => true
    | _ => false
  | .shared defs goal =>
    match Proof.Scope.load defs with
    | .error _ => false
    | .ok env => (goal.check yes yes env).isOk
  | .cancel defs goal =>
    match Proof.Scope.load defs with
    | .error _ => false
    | .ok env => (goal.same (.refl Word.tripleCode.ty) env).isOk

private def elapsed (q : Query) (n : Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  for _ in [:n] do
    unless run q do throw (IO.userError "unexpected rejection during timing")
  return (← IO.monoNanosNow) - start

private def reportTime (name : String) (q : Query) : IO Unit := do
  let mut n := 1
  for _ in [:20] do
    if (← elapsed q n) ≥ 10000000 then break
    n := n * 2
  let mut times : Array Nat := #[]
  for _ in [:7] do times := times.push (← elapsed q n)
  let median := (times.qsort (· < ·))[3]!
  IO.println s!"{name}: {median / n} ns/query (median of 7 × {n})"

-- Reflexivity checks only after computing the chain in the goal.
private def flips (n : Nat) : Tm := n.repeat (fun x => app flip x) yes

-- Doubling an unknown function n times takes a small term to a
-- normal form with 2^n calls. Both examples discard that value.
private def arrow := pi bit bit
private def higher := pi arrow arrow
private def twice := lam arrow (lam bit (app (var 1) (app (var 1) (var 0))))
private def tower (n : Nat) := lam arrow (n.repeat (app twice) (var 0))

private def timeHigher (label src : String) : IO Unit := do
  let s ← match Driver.Cubical.run src with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"{label} / {e}")
  if let .error e := s.recheck then throw (IO.userError s!"{label} / {e}")
  IO.println s!"{label} ({s.events.size} events)"
  reportTime "  checked from terms" (.cubical s)
  reportTime "  checked from source" (.source src)

private def higherTimes (paths : List String) : IO Unit := do
  if paths.isEmpty then
    let (defs,k) ← IO.ofExcept Driver.Cubical.univalenceTerms
    reportTime s!"univalence certificate ({defs.length} terms)" (.certificate defs k)
    timeHigher "univalence" "(use univalence)"
    timeHigher "equivalence induction" "(use equivalences)"
    timeHigher "universal properties" "(use universal)"
    let lines := (List.range 1000).map fun i => s!"(def d{i} Bit on)\n"
    timeHigher "1000 point definitions" ("(data Bit (off) (on))\n" ++ String.join lines)
  let inputs := if paths.isEmpty then
      ["samples/circle.sexp","samples/winding.sexp","samples/histogram.sexp"]
    else paths
  for path in inputs do timeHigher path (← IO.FS.readFile path)

def main (args : List String) : IO Unit := do
  if let "higher" :: paths := args then return ← higherTimes paths
  unless args.isEmpty do throw (IO.userError "usage: measure [higher [FILE ...]]")
  reportTime "transitivity" (.proof transitivity compose)
  reportTime "path" (.path sampleType (sample Dim.zero) (sample Dim.one) sweep)
  reportTime "square" (.cube sampleType tile edges)
  reportTime "composition" (.composition observeType (observe Dim.zero Dim.zero)
    (observe Dim.one Dim.zero) (observe Dim.one Dim.one) across upward)
  reportTime "word compilation" (.word (selectAt Dim.zero))
  let read := sample Dim.zero
  let extend := lam bit (dlam (var 0))
  reportTime "sample verification" (.sections Word.bits read extend)
  reportTime "sample with full normalization"
    (.sections { Word.bits with decoder := none, table := .direct } read extend)
  reportTime "controlled flip verification" (.equivalence Word.triples controlled controlled)
  reportTime "controlled flip from its predicate" (.predicate bothSet)
  reportTime "controlled flip without a table"
    (.equivalence { Word.triples with table := .direct } controlled controlled)
  reportTime "controlled flip with full normalization"
    (.equivalence { Word.triples with decoder := none, table := .direct } controlled controlled)
  let d := Proof.Domain.bit.block 6
  let (ones,t) := (6 : Nat).repeat (fun (x,a) => (pair x x a, sigma a a)) (yes,bit)
  reportTime "64-bit identity verification" (.involution d (lam t (var 0)))
  let half := (Proof.Domain.bit.block 5).code.ty
  let swap := lam t (pair (snd (var 0)) (fst (var 0)) half)
  reportTime "64-bit half swap verification" (.involution d swap)
  let neg := Paths.negate.block 6
  reportTime "64-bit double negation square" (.wideSquare d (neg.trans neg) (.refl t))
  let pairs := (Proof.Domain.prod .bit .bit).block 5
  let ctrl := Proof.Expr.block 5 (.toggle bit (lam bit (var 0)))
  reportTime "64-bit double toggle square"
    (.wideSquare pairs (ctrl.trans ctrl) (.refl pairs.code.ty))
  for n in [5,6,7,8] do
    let inputs := (Proof.Domain.prod .bit .bit).block n
    let first := Proof.Expr.block n (.toggle bit (lam bit (var 0)))
    let other := Proof.Expr.block n (.toggle bit (lam bit (app (lam bit (var 0)) (var 0))))
    reportTime s!"{2^(n+1)}-bit square by cases"
      (.wideSquare inputs (first.trans other) (.refl inputs.code.ty))
  let front := (Proof.Domain.prod .bit .bit).prod d
  let action := Proof.Expr.prod (.toggle bit (lam bit (var 0))) (.refl d.code.ty)
  reportTime "66-bit late counterexample" (.different front action (.refl front.code.ty))
  reportTime "64-bit first counterexample" (.constant d (lam t ones))
  for n in [16,64,512] do
    reportTime s!"check and run 2^{n} shared negations" (.shared (Paths.powers n) (.ref n))
    reportTime s!"cancel 2^{n} rotations" (.cancel (Paths.rotations n) (Paths.cancelRotations n))
  let .ok p := reversible | throw (IO.userError "reversible example failed to verify")
  reportTime "compile three outputs" (.circuit p)
  let x := Word.Triple.encode ⟨false,true,true⟩
  let y := Word.Triple.encode ⟨true,true,true⟩
  reportTime "endpoints" (.endpoints p x.val y.val)
  reportTime "endpoints with full normalization"
    (.endpoints (.ua (.ofProof p.code.certified)) x.val y.val)
  reportTime "inverse square after cancellation" (.square (p.trans p.reverse) (.refl _))
  let r := Kan.Route.ua (p.code.trans p.reverse.code)
  reportTime "inverse square by enumeration" (.square r (.refl _))
  reportTime "inverse square with full normalization"
    (.square (.ua (.ofProof r.code.certified)) (.refl _))
  for n in [8, 32, 128, 512] do
    let t := flips n
    reportTime s!"proof with {n} negations" (.proof (equal t yes) (reflexivity yes))
    reportTime s!"execute {n} negations" (.execute t)

  let large := tower 10
  for (name, t) in [("field", fst (pair yes large higher)), ("argument", app (lam higher yes) large)] do
    reportTime s!"proof discarding {name}" (.proof (equal t yes) (reflexivity yes))
    reportTime s!"execute discarding {name}" (.execute t)
