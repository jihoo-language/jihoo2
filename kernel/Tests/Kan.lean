import Examples

namespace Jihoo.Tests
open Tm

private def i := Dim.var 0
private def j := Dim.var 1
private def k := Dim.var 1000000

section
open Jihoo.Kan Jihoo.Examples

-- Transport through the universe may compute on a Boolean.
#guard !(Family.elements.transport notPath true : Bool)
#guard (Family.elements.transport notPath false : Bool)
#guard (Family.elements.transport (notPath.trans notPath) true : Bool)
#guard Option.isSome (Family.elements.transport optionPath true)
#guard Option.isNone (Family.elements.transport changeType true)
#guard Option.isSome (Family.elements.transport changeType false)
#guard (Family.elements.transport changeType.reverse none : Bool)
#guard !(Family.elements.transport changeType.reverse (some ()) : Bool)
#guard !(liftedTrue.sectionAlong.val Dim.one : Bool)

-- Test constancy throughout the restricted line. A condition can
-- contain a disjunction, a contradictory pair, or a free coordinate.
#guard Guard.fixed i i.rev
#guard Guard.fixed (i.join j) (i.rev.meet j.rev)
#guard !(Guard.fixed (i.join j) i.rev)
#guard Guard.fixed (i.meet i.rev) Dim.one
#guard !(Guard.fixed Dim.one (i.meet i.rev))
#guard Guard.fixed Dim.zero k
#guard !(Guard.fixed i (k.meet k.rev))

example : twoWalls.hfill.reindex (fun x => (x,Dim.zero)) = base := twoWalls.bottom
example : (twoWalls.reindex (restrict (Dim.single j))).hcomp =
    twoWalls.hcomp.reindex (restrict (Dim.single j)) := twoWalls.hcomp_reindex _
example : Path.Homotopic (changeType.trans changeType.reverse) (Path.refl Space.sets Bool) :=
  changeType.cancel
end

section
open Jihoo.Kan Jihoo.Examples Jihoo.Word

private def bitId := lam bit (var 0)
private def slowBits : Enumeration bitCode := { bits with decoder := none, table := .direct }

#guard (Code.ofType Examples.Paths.alias).toOption == some bitCode
#guard !(Code.ofType no).isOk
#guard !(execute bit (app flipRoute.lower.term (var 0))).isOk
#guard (Route.verify bits bits flip flip).isOk
#guard (Route.verify bits bits bitId bitId).isOk
#guard (flipRoute.run (app flip no)).toOption == some (boolVal false)
#guard !(flipRoute.run (var 0)).isOk
#guard (Route.verify slowBits slowBits flip flip).isOk
#guard (checkEquiv bits bits flip bitId).problem == some (.left no yes)
#guard (checkEquiv slowBits bits flip bitId).problem == some (.left no yes)
#guard (checkEquiv bits bits (lam bit no) (lam bit no)).problem == some (.left yes no)
#guard (checkEquiv bits bits (var 0) bitId).problem == some (.forward (.unbound 0))
#guard (checkEquiv bits bits bitId no).problem == some (.backward .mismatch)

-- Duplicating a bit and projecting the first copy works in only one
-- direction. The witness for the other direction has unequal fields.
private def diag := lam bit (pair (var 0) (var 0) bit)
private def firstBit := lam (sigma bit bit) (fst (var 0))
#guard (checkEquiv bits (bits.prod bits) diag firstBit).problem ==
    some (.right (pair no yes bit) (pair no no bit))

#guard (flipRoute.check no yes).isOk
#guard (flipRoute.check (app flip no) (app flip yes)).isOk
#guard (flipRoute.check yes yes).problem == some (.output (.different yes no))
#guard (flipRoute.check (var 0) no).problem == some (.input (.unbound 0))
#guard (flipRoute.check yes (app (lam bit no) (univ 0))).problem ==
    some (.output (.invalid .mismatch))
#guard (flipRoute.compare (.refl _) bits).problem == some ⟨no,yes,no⟩
#guard ((flipRoute.trans flipRoute).compare (.refl _) bits).isOk
#guard (Route.verify bits.lines bits (sample i) (lam bit (dlam (var 0)))).isOk
#guard (Route.verify slowBits.lines bits (sample j) (lam bit (dlam (var 0)))).isOk
#guard ((sampleRoute i).compare (sampleRoute j) bits.lines).isOk
#guard ((sampleRoute i).check (dlam (app flip yes)) no).isOk
#guard ((sampleRoute i).reverse.check no (dlam no)).isOk
#guard (((sampleRoute i).trans flipRoute).check (dlam yes) no).isOk
#guard (execute bit (app ((sampleRoute i).trans flipRoute).lower.term (dlam no))).toOption ==
    some yes.erase

end

section
open Jihoo.Kan Jihoo.Examples Jihoo.Word

-- Project below both kinds of binders. Only the selected field
-- needs to be shifted, and its free indices must remain distinct.
private def wideInput :=
  pair no (pair (dapp (var 1) i) yes bit) (sigma bit bit)

example : Field.substitute (single wideInput)
    (lam bit (dlam (fst (snd (var 1))))) =
    lam bit (dlam (dapp (var 2) j)) := by
  change lam bit (dlam (dapp (var 2) ((Dim.var 0).subst Dim.shift))) = _
  rw [Dim.subst_var]
  rfl

example : Field.substitute (single wideInput)
    (lam bit (pair (var 0) (snd (snd (var 1))) bit)) =
    lam bit (pair (var 0) yes bit) := by rfl

-- A neutral projection must survive when the tuple is still unknown.
example : Field.substitute (single (var 3))
    (lam bit (fst (snd (var 1)))) =
    lam bit (fst (snd (var 4))) := by rfl

#guard triples.values.length == 8
#guard !(Route.verify triples triples rotate rotate).isOk
#guard (rotation.map Circuit.compile).toOption == some ⟨.y,.z,.x⟩
#guard (controlledFlip.map Circuit.compile).toOption == some ⟨.x,.y,.xor .z (.and .x .y)⟩

-- Eta expansion of the symbolic bit exposes both alternatives.
#guard !(Probe.input bitCode |>.test flipRoute.lower flipRoute.lower).decide
#guard (bitProbe.test flipRoute.lower flipRoute.lower).decide
#guard (bitProbe.compare (flipRoute.lower.trans flipRoute.lower) (.identity _)).decide

-- The optimization is computable by kernel reduction alone. Sampling
-- at different dimensions shares only the constant-line direction.
example : (flipRoute.trans flipRoute).lower.term = (Program.identity bitCode).term := by rfl
example : ((sampleRoute .zero).reverse.trans (sampleRoute .one)).lower.term =
    (Program.identity bitCode).term := by rfl
example : ((sampleRoute .zero).trans (sampleRoute .one).reverse).lower.term =
    (Program.identity bitCode.lines).term := by rfl

private def checkReversible (p : Loop) : Bool :=
  let g := Circuit.compile p
  let h := Circuit.compile p.reverse
  let input : Triple (BitVec 8) := ⟨0xf0#8,0xcc#8,0xaa#8⟩
  let output := Circuit.words g input
  let slow : Loop := .ua (.ofProof p.code.certified)
  output == ⟨0xcc#8,0xaa#8,0x78#8⟩ && Circuit.words h output == input &&
    Circuit.compile (p.trans p.reverse) == ⟨.x,.y,.z⟩ &&
    ((p.trans p.reverse).compare (.refl _) triples).isOk &&
    (p.compare slow triples).isOk &&
    triples.values.all fun x =>
      let t := app (lam tripleCode.ty (var 0)) x.val
      let y := slow.lower.run x
      (p.run t).toOption == some y && (p.check t y.val).isOk &&
        (p.reverse.run y.val).toOption == some x

#guard (reversible.map checkReversible).toOption == some true

-- The compositional proofs and the enumeration checks independently
-- certify programs with the same action. Recheck the lowered functions.
#guard match byControls, controlledFlip, rotation with
  | .ok p, .ok q, .ok r =>
    (p.compare q triples).isOk && (rotationByPairs.compare r triples).isOk &&
    Circuit.compile p == Circuit.compile q &&
    (check (tripleCode.arr tripleCode) p.lower.term).isOk &&
    (check (tripleCode.arr tripleCode) p.reverse.lower.term).isOk &&
    (check (tripleCode.arr tripleCode) rotationByPairs.lower.term).isOk
  | _, _, _ => false
-- The fingerprints of the two samples ignore their dimension.
-- Syntactic equality still checks every dimension argument.
#guard !((sampleRoute .zero).lower.sameTerm (sampleRoute .one).lower).decide
#guard ((sampleRoute .zero).lower.sameTerm (sampleRoute .zero).lower).decide

#guard !(checkToggle bitCode (var 0)).isOk
#guard !(checkToggle (bitCode.prod bitCode) (lam bit yes)).isOk
#guard (retainType.check (pair (pair yes (univ 0) (univ 1)) no bit)
    (pair (pair yes (univ 0) (univ 1)) yes bit)).isOk

private def blockTest (n : Nat) (v : Triple (BitVec (2^n))) (p : Loop) : Bool :=
  let input := Circuit.block n v
  let output := (p.block n).lower.run input
  Circuit.unpack n output == Circuit.words (Circuit.compile p) v &&
    (p.block n).reverse.lower.run output == input

#guard (reversible.map (blockTest 0 ⟨1#1,0#1,1#1⟩)).toOption == some true
#guard (reversible.map (blockTest 6
    ⟨0xd0208010a0800041#64,0x33cccc3300004411#64,0x99eea88abbcc695a#64⟩)).toOption == some true

-- At width zero the inverse still holds, without a positivity premise.
example (p : Loop) (v : Triple (BitVec 0)) :
    Circuit.words (Circuit.compile p.reverse) (Circuit.words (Circuit.compile p) v) = v :=
  Circuit.left p v

end

section
open Jihoo.Kan Jihoo.Examples Jihoo.Word

-- Overlaps require both the same target and the same transport.
-- Disjoint guards can give the top face different types.
#guard (Tube.assemble bits bitPanels).isOk
#guard (Tube.assemble bits bitPanels.reverse).isOk
#guard (Tube.check bits []).isOk
#guard (Tube.check bits [.onFace i flipRoute, .onFace (i.meet i.rev) (.refl _)]).isOk
#guard (Tube.check bits [.onFace Dim.one (flipRoute.trans flipRoute),
    .onFace (i.join j) (.refl _)]).isOk
#guard (Tube.check bits.lines [.onFace Dim.one (sampleRoute Dim.zero),
    .onFace (i.join j) (sampleRoute Dim.one)]).isOk
#guard (Tube.check bits [.onFace i flipRoute, .onFace j (.refl _)]).problem ==
    some ⟨0,1,[⟨0,false⟩,⟨1,false⟩],.action ⟨no,yes,no⟩⟩
#guard (Tube.check bits [.onFace Dim.zero (.refl _), .onFace i flipRoute,
    .onFace i.rev flipRoute, .onFace i (sampleRoute k).reverse]).problem ==
    some ⟨1,3,[⟨0,false⟩],.target bit (line bit)⟩

private def top (t : Tube bitCode) (θ : Stage) (v : Tm) :=
  (t.run θ v).toOption.map fun r => (r.1.ty,r.2.val)

#guard top bitTube Dim.var yes == some (bit,yes)
#guard top bitTube (Dim.single Dim.zero) yes == some (bit,no)
#guard top bitTube (Dim.single Dim.one) (app flip yes) == some (line bit,dlam no)
#guard top (bitTube.restrictTo (Dim.single j.rev)) (fun _ => Dim.one) yes == some (bit,no)
#guard top bitTube (Dim.single Dim.one) (var 0) == none
#guard top bitTube (Dim.single (k.meet k.rev)) yes == some (bit,yes)

end

section
open Jihoo.Proof Jihoo.Word Jihoo.Examples.Paths

private def issue {α ε : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

#guard issue (Expr.ref 0).infer == some (.unknown 0)
#guard issue (Scope.define #[] (Expr.reverse (.ref 8))) == some (.inside .body (.unknown 8))
#guard (Expr.trans (.ref 1) (.ref 0)).expand #[negate,sample i] == (sample i).trans negate

-- Running the expanded term would call negation 2^64 times.
#guard match Scope.load (powers 64) with
  | .error _ => false
  | .ok env =>
    ((Expr.ref 64).check yes yes env).isOk &&
      ((Expr.ref 64).reverse.run no env).toOption == some (bit,no) &&
      ((Expr.ref 64).square (.refl bit) .bit .bit env).isOk &&
      issue ((Expr.ref 65).infer env) == some (.unknown 65)

-- Two independently built trees share their structure after comparison.
-- Rotation has order three, so the forward powers keep acting nontrivially.
#guard match Scope.load (rotations 64) with
  | .error _ => false
  | .ok env =>
    let id := Expr.refl tripleCode.ty
    let p := Expr.ref 128
    let r := cancelRotations 64
    (r.same id env).isOk && (p.same p env).isOk &&
    ((p.trans r).trans (.ref 129) |>.same id env).isOk &&
    ((r.trans p).trans (.ref 129) |>.same id env).isOk &&
    !(p.square id three three env).isOk

-- A complete product has far more rows than a test can allocate.
-- Identity needs none and a constant function fails on the first.
private def wide := Domain.bit.block 6
private def wideVal (b : Tm) :=
  ((6 : Nat).repeat (fun (x,t) => (pair x x t, sigma t t)) (b,bit)).1
private def wideId := lam wide.code.ty (var 0)
private def wideConst := lam wide.code.ty (wideVal yes)

#guard (Expr.ua wide wide wideId wideId).infer.isOk
#guard issue (Expr.ua wide wide wideConst wideConst).infer ==
  some (.equivalence (.left (wideVal no) (wideVal yes)))
#guard issue ((negate.block 6).square (.refl wide.code.ty) wide wide) ==
  some (.action ⟨wideVal no,wideVal yes,wideVal no⟩)

-- The first row is fixed by both programs, but a later row refutes
-- equality. An inconclusive symbolic comparison must fall back.
private def half := Domain.bit.block 3
private def word16 := half.prod half
private def exchange := Expr.swap half.code.ty half.code.ty
#guard match issue (exchange.square (.refl word16.code.ty) word16 word16) with
  | some (.action d) => d.first != d.second
  | _ => false
#guard (exchange.trans exchange).square (.refl word16.code.ty) word16 word16 |>.isOk

-- A conditional can be extensionally trivial on every concrete input
-- even though its open normal form still contains both branches.
private def seven := three.prod (Domain.bit.block 2)
private def nine := (Domain.prod .bit .bit).prod seven
private def ctrl := Expr.prod (.toggle bit (lam bit (var 0))) (.refl seven.code.ty)
private def ctrlAlt := Expr.prod (.toggle bit (lam bit (app bitId (var 0)))) (.refl seven.code.ty)
#guard match (ctrl.trans ctrlAlt).expect nine.code nine.code with
  | .error _ => false
  | .ok p =>
    !(nine.enumerate.probe.compare p.lower (.identity _)).decide &&
    (p.compare (.refl _) nine.enumerate).isOk

-- Reuse the inverse proof before trying conversion or enumeration.
-- These two conditional toggles have exactly the same program.
private def toggles := Expr.block 5 (.toggle bit (lam bit (var 0)))
private def pairs64 := (Domain.prod .bit .bit).block 5
#guard match (toggles.trans toggles).expect pairs64.code pairs64.code with
  | .error _ => false
  | .ok p =>
    p.lower.term == (Kan.Program.identity pairs64.code).term &&
    (p.compare (.refl _) pairs64.enumerate).isOk

-- Two implementations of the control are syntactically different.
-- Global open conversion gets stuck. Splitting the control in each
-- output field suffices without enumerating all 2^64 inputs.
private def others := Expr.block 5 (.toggle bit (lam bit (app bitId (var 0))))

#guard match (toggles.trans others).expect pairs64.code pairs64.code with
  | .error _ => false
  | .ok p =>
    let xs := pairs64.enumerate
    match xs.probe.compareFinite xs.splitter p.lower (.identity _) with
    | .proved _ => true
    | .pending _ => false

-- Splitting the bound body of a line preserves dimension scope.
private def lineControl (r : Dim) :=
  Expr.toggle (line bit) (lam (line bit) (dapp (var 0) r))
private def linePair := (Domain.lines .bit).prod .bit

#guard match ((lineControl i).trans (lineControl j)).expect linePair.code linePair.code with
  | .error _ => false
  | .ok p =>
    let xs := linePair.enumerate
    match xs.probe.compareFinite xs.splitter p.lower (.identity _) with
    | .proved _ => true
    | .pending _ => false

-- The first disagreement would only be visited after 2^65 rows.
-- A proposed witness must be checked by actually running the programs.
private def atFront := Expr.prod (.toggle bit (lam bit (var 0))) (.refl wide.code.ty)
private def front := (Domain.prod .bit .bit).prod wide
private def witness (x : Tm) := pair (pair yes x bit) (wideVal no) wide.code.ty

#guard issue (atFront.square (.refl front.code.ty) front front) ==
  some (.action ⟨witness no, witness yes, witness no⟩)

#guard match atFront.expect front.code front.code with
  | .error _ => false
  | .ok p =>
    let f := p.lower.term
    let id := lam front.code.ty (var 0)
    (Expr.ua front front f f).infer.isOk &&
    issue (Expr.ua front front f id).infer == some (.equivalence (.left (witness no) (witness yes)))

private def repeatPath (p : Expr) (n : Nat) :=
  p :: (List.range n).map fun j => Expr.trans (.ref j) (.ref j)

-- Avoid expanding the branches of repeated conditionals that use
-- distinct programs. The concrete action on nine bits remains small.
#guard match Scope.load (repeatPath (ctrl.trans ctrlAlt) 6) with
  | .error _ => false
  | .ok env => ((Expr.ref 6).square (.refl nine.code.ty) nine nine env).isOk

#guard match Scope.load (repeatPath exchange 64) with
  | .error _ => false
  | .ok env => ((Expr.ref 64).square (.refl word16.code.ty) word16 word16 env).isOk

#guard (negate.run yes).toOption == some (bit,no)
#guard (throughAlias.check (app flip no) no).isOk
#guard ((negate.trans negate).square (.refl bit) .bit .bit).isOk
#guard issue (negate.square (.refl bit) .bit .bit) == some (.action ⟨no,yes,no⟩)
#guard ((negate.prod (sample i)).run (pair no (dlam yes) (line bit))).toOption ==
    some (sigma bit bit,pair yes yes bit)
#guard issue ((negate.trans (sample i)).infer) == some (.middle bit (line bit))
#guard issue ((negate.trans (.refl (var 1))).reverse.infer) ==
    some (.inside .body (.inside .right (.type 0 (.unbound 1))))
#guard issue ((Expr.ua .bit .bit flip bitId).infer) == some (.equivalence (.left no yes))
#guard issue ((Expr.toggle bit no).infer) == some (.predicate .mismatch)
#guard issue (negate.check no no) == some (.endpoint (.output (.different no yes)))
#guard issue (negate.run (var 0)) == some (.input (.unbound 0))
#guard issue (negate.compile) == some (.source tripleCode.ty bit)
#guard issue ((sample i).expect bitCode.lines tripleCode) == some (.target tripleCode.ty bit)
#guard (forward.square byTable three three).isOk
#guard ((forward.trans backward).square (.refl tripleCode.ty) three three).isOk
#guard (forward.block 6).infer.isOk
#guard forward.compile.toOption == some ⟨.y,.z,.xor .x (.and .y .z)⟩
#guard backward.compile.toOption == some ⟨.xor .z (.and .x .y),.x,.y⟩

#guard (Walls.run .bit sides (Dim.single Dim.zero) yes).toOption == some (bit,no)
#guard (Walls.run .bit sides (Dim.single Dim.one) yes).toOption == some (line bit,dlam yes)
#guard (Walls.run .bit sides Dim.var yes).toOption == some (bit,yes)
#guard issue (Walls.infer .bit [(i,negate),(j,sample i)]) ==
    some (.panel 1 (.source bit (line bit)))
#guard issue (Walls.infer .bit [(i,negate),(j,.refl bit)]) ==
    some (.overlap ⟨0,1,[⟨0,false⟩,⟨1,false⟩],.action ⟨no,yes,no⟩⟩)

end
end Jihoo.Tests
